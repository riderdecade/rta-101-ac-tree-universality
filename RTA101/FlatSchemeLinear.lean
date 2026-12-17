import RTA101.FlatWordRepeat

/-!
For a *fixed finite list of words*, a flat reachability scheme has an exact
formula with existential repetition counts and intermediate markings.  Each
block is expressed by finite-prefix linear integer inequalities and an affine
endpoint equation.  This proves the arithmetic form of a proposed flat
certificate, not the general existence of such a certificate.
-/

namespace RTA101

def LinearRepeatBlock {d k : Nat} (rules : Fin k → PetriRule d)
    (w : List (SplitAction k)) (count : Nat)
    (m n : VMarking d k) : Prop :=
  ∀ z : VPlace d k,
    (∀ j : Nat, j < count →
      ∀ p ∈ wordOffsets (wordCoordinateDeltas rules w z),
        0 ≤ (m z : Int) + (j : Int) *
          (wordCoordinateDeltas rules w z).sum + p) ∧
    (n z : Int) = (m z : Int) + (count : Int) *
      (wordCoordinateDeltas rules w z).sum

theorem repeatedWordRun_iff_linearRepeatBlock {d k : Nat}
    (rules : Fin k → PetriRule d) (w : List (SplitAction k))
    (count : Nat) (m n : VMarking d k) :
    RepeatedWordRun rules w count m n ↔
      LinearRepeatBlock rules w count m n := by
  exact repeatedWordRun_iff_coordinate_linear rules w count m n

def LinearScheme {d k : Nat} (rules : Fin k → PetriRule d) :
    List (List (SplitAction k)) → VMarking d k → VMarking d k → Prop
  | [], m, n => m = n
  | w :: ws, m, n =>
      ∃ count : Nat, ∃ mid : VMarking d k,
        LinearRepeatBlock rules w count m mid ∧
          LinearScheme rules ws mid n

theorem flatSchemeRun_iff_linearScheme {d k : Nat}
    (rules : Fin k → PetriRule d)
    (ws : List (List (SplitAction k)))
    (m n : VMarking d k) :
    FlatSchemeRun rules ws m n ↔ LinearScheme rules ws m n := by
  induction ws generalizing m n with
  | nil =>
      constructor
      · intro h
        cases h
        rfl
      · intro h
        change m = n at h
        subst n
        exact .nil m
  | cons w ws ih =>
      constructor
      · intro h
        cases h with
        | cons _ count hblock htail =>
            exact ⟨count, _,
              (repeatedWordRun_iff_linearRepeatBlock rules w count _ _).mp hblock,
              (ih _ _).mp htail⟩
      · rintro ⟨count, mid, hblock, htail⟩
        exact .cons w count
          ((repeatedWordRun_iff_linearRepeatBlock rules w count m mid).mpr hblock)
          ((ih mid n).mpr htail)

theorem linearScheme_ready_petriReach {d k : Nat}
    (rules : Fin k → PetriRule d)
    (ws : List (List (SplitAction k))) (m n : Marking d)
    (h : LinearScheme rules ws (readyVec m) (readyVec n)) :
    Reach (PetriStep rules) m n := by
  exact flatSchemeRun_ready_petriReach rules
    ((flatSchemeRun_iff_linearScheme rules ws _ _).mpr h)

#print axioms repeatedWordRun_iff_linearRepeatBlock
#print axioms flatSchemeRun_iff_linearScheme
#print axioms linearScheme_ready_petriReach

end RTA101
