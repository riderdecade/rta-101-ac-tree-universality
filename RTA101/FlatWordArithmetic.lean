import RTA101.FlatSchemeEval

/-!
One-coordinate arithmetic behind the fixed-word certificates.  `offsets w`
lists all prefix displacements, including the empty prefix.  This is the
finite linear-inequality form needed before eliminating the repetition
exponents by Presburger arithmetic.
-/

namespace RTA101

def wordOffsets : List Int → List Int
  | [] => [0]
  | a :: w => 0 :: (wordOffsets w).map (a + ·)

def PrefixSafe (m : Nat) (w : List Int) : Prop :=
  ∀ p ∈ wordOffsets w, 0 ≤ (m : Int) + p

inductive IntWordRun : List Int → Nat → Nat → Prop
  | nil (m : Nat) : IntWordRun [] m m
  | cons (a : Int) {w : List Int} {m mid n : Nat} :
      (m : Int) + a = mid →
      IntWordRun w mid n → IntWordRun (a :: w) m n

theorem wordOffsets_zero_mem (w : List Int) : 0 ∈ wordOffsets w := by
  cases w <;> simp [wordOffsets]

theorem intWordRun_iff_prefix_arithmetic (w : List Int)
    (m n : Nat) :
    IntWordRun w m n ↔
      PrefixSafe m w ∧ (n : Int) = (m : Int) + w.sum := by
  induction w generalizing m n with
  | nil =>
      constructor
      · intro h
        cases h
        constructor
        · intro p hp
          simp [wordOffsets] at hp
          subst p
          exact Int.natCast_nonneg _
        · simp
      · rintro ⟨_, hn⟩
        simp at hn
        have hmn : m = n := by omega
        subst n
        exact .nil m
  | cons a w ih =>
      constructor
      · intro h
        cases h with
        | cons _ hstep htail =>
            obtain ⟨hsafe, hend⟩ := (ih _ _).mp htail
            constructor
            · intro p hp
              simp only [wordOffsets, List.mem_cons, List.mem_map] at hp
              rcases hp with rfl | ⟨u, hu, rfl⟩
              · exact Int.natCast_nonneg _
              · have h := hsafe u hu
                omega
            · simp only [List.sum_cons]
              omega
      · rintro ⟨hsafe, hend⟩
        have ha : 0 ≤ (m : Int) + a := by
          apply hsafe a
          simp [wordOffsets, wordOffsets_zero_mem]
        let mid : Nat := ((m : Int) + a).toNat
        have hmid : (mid : Int) = (m : Int) + a := by
          exact Int.toNat_of_nonneg ha
        have htailSafe : PrefixSafe mid w := by
          intro u hu
          have hp : a + u ∈ wordOffsets (a :: w) := by
            simp [wordOffsets, hu]
          have h := hsafe (a + u) hp
          omega
        have htailEnd : (n : Int) = (mid : Int) + w.sum := by
          simp only [List.sum_cons] at hend
          omega
        exact .cons a hmid.symm ((ih mid n).mpr ⟨htailSafe, htailEnd⟩)

def splitActionDelta {d k : Nat} (rules : Fin k → PetriRule d)
    (a : SplitAction k) (z : VPlace d k) : Int :=
  ((splitActionRule rules a).output z : Int) -
    ((splitActionRule rules a).input z : Int)

def wordCoordinateDeltas {d k : Nat} (rules : Fin k → PetriRule d)
    (w : List (SplitAction k)) (z : VPlace d k) : List Int :=
  w.map (fun a => splitActionDelta rules a z)

theorem fixedWordRun_coordinate_arithmetic {d k : Nat}
    (rules : Fin k → PetriRule d)
    {w : List (SplitAction k)} {m n : VMarking d k}
    (h : FixedWordRun rules w m n) (z : VPlace d k) :
    PrefixSafe (m z) (wordCoordinateDeltas rules w z) ∧
      (n z : Int) = (m z : Int) +
        (wordCoordinateDeltas rules w z).sum := by
  apply (intWordRun_iff_prefix_arithmetic _ _ _).mp
  induction h with
  | nil m => exact .nil _
  | @cons a w x y final hstep htail ih =>
      have hz := hstep z
      have hcoord : (x z : Int) + splitActionDelta rules a z =
          (y z : Int) := by
        dsimp [splitActionDelta]
        omega
      exact IntWordRun.cons (m := x z) (mid := y z) (n := final z)
        (splitActionDelta rules a z) hcoord ih

theorem fixedWordRun_iff_coordinate_arithmetic {d k : Nat}
    (rules : Fin k → PetriRule d)
    (w : List (SplitAction k)) (m n : VMarking d k) :
    FixedWordRun rules w m n ↔
      ∀ z : VPlace d k,
        PrefixSafe (m z) (wordCoordinateDeltas rules w z) ∧
          (n z : Int) = (m z : Int) +
            (wordCoordinateDeltas rules w z).sum := by
  constructor
  · intro h z
    exact fixedWordRun_coordinate_arithmetic rules h z
  · intro h
    induction w generalizing m n with
    | nil =>
        have hmn : m = n := by
          funext z
          have hz := (h z).2
          simp [wordCoordinateDeltas] at hz
          omega
        subst n
        exact .nil _
    | cons a w ih =>
        have hcoord (z : VPlace d k) :
            ∃ mid : Nat,
              (m z : Int) + splitActionDelta rules a z = mid ∧
              IntWordRun (wordCoordinateDeltas rules w z) mid (n z) := by
          have hz : IntWordRun (wordCoordinateDeltas rules (a :: w) z)
              (m z) (n z) :=
            (intWordRun_iff_prefix_arithmetic _ _ _).mpr (h z)
          cases hz with
          | cons _ hfirst htail => exact ⟨_, hfirst, htail⟩
        let mid : VMarking d k := fun z => Classical.choose (hcoord z)
        have hfirst (z : VPlace d k) :
            (m z : Int) + splitActionDelta rules a z = (mid z : Int) :=
          (Classical.choose_spec (hcoord z)).1
        have hstep : DisplacementStep (splitActionRule rules a) m mid := by
          intro z
          have hz := hfirst z
          dsimp [splitActionDelta] at hz
          omega
        have htail : ∀ z : VPlace d k,
            PrefixSafe (mid z) (wordCoordinateDeltas rules w z) ∧
              (n z : Int) = (mid z : Int) +
                (wordCoordinateDeltas rules w z).sum := by
          intro z
          exact (intWordRun_iff_prefix_arithmetic _ _ _).mp
            (Classical.choose_spec (hcoord z)).2
        exact .cons a hstep (ih mid n htail)

#print axioms intWordRun_iff_prefix_arithmetic
#print axioms fixedWordRun_coordinate_arithmetic
#print axioms fixedWordRun_iff_coordinate_arithmetic

end RTA101
