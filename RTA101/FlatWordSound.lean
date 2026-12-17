import RTA101.LiteralVAS

/-!
The transition-word certificates of the positive semilinear-containment
test (Guttenberg 2024, Definition 28) for the literal controlled VAS.  This
module proves their soundness only.  The general theorem that a semilinear
subrelation of VAS reachability admits such a certificate is not assumed.
-/

namespace RTA101

variable {d k : Nat}

abbrev SplitAction (k : Nat) := Fin k ⊕ Fin k

def splitActionRule (rules : Fin k → PetriRule d) :
    SplitAction k → VRule d k
  | .inl i => startRule rules i
  | .inr i => finishRule rules i

theorem dStep_iff_splitAction (rules : Fin k → PetriRule d)
    (m n : VMarking d k) :
    DStep rules m n ↔
      ∃ a : SplitAction k, DisplacementStep (splitActionRule rules a) m n := by
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨.inl i, h⟩
    · exact ⟨.inr i, h⟩
  · rintro ⟨a, h⟩
    cases a with
    | inl i => exact ⟨i, Or.inl h⟩
    | inr i => exact ⟨i, Or.inr h⟩

inductive FixedWordRun (rules : Fin k → PetriRule d) :
    List (SplitAction k) → VMarking d k → VMarking d k → Prop
  | nil (m : VMarking d k) : FixedWordRun rules [] m m
  | cons (a : SplitAction k) {w : List (SplitAction k)}
      {m n z : VMarking d k} :
      DisplacementStep (splitActionRule rules a) m n →
      FixedWordRun rules w n z →
      FixedWordRun rules (a :: w) m z

theorem fixedWordRun_reach (rules : Fin k → PetriRule d)
    {w : List (SplitAction k)} {m n : VMarking d k}
    (h : FixedWordRun rules w m n) : Reach (DStep rules) m n := by
  induction h with
  | nil m => exact .refl _
  | cons a ha hw ih =>
      exact Reach.trans (Reach.single ((dStep_iff_splitAction rules _ _).mpr
        ⟨a, ha⟩)) ih

def RepeatedWordRun (rules : Fin k → PetriRule d)
    (w : List (SplitAction k)) (times : Nat)
    (m n : VMarking d k) : Prop :=
  FixedWordRun rules ((List.replicate times w).flatten) m n

inductive FlatSchemeRun (rules : Fin k → PetriRule d) :
    List (List (SplitAction k)) → VMarking d k → VMarking d k → Prop
  | nil (m : VMarking d k) : FlatSchemeRun rules [] m m
  | cons (w : List (SplitAction k)) (times : Nat)
      {ws : List (List (SplitAction k))}
      {m n z : VMarking d k} :
      RepeatedWordRun rules w times m n →
      FlatSchemeRun rules ws n z →
      FlatSchemeRun rules (w :: ws) m z

theorem flatSchemeRun_reach (rules : Fin k → PetriRule d)
    {ws : List (List (SplitAction k))}
    {m n : VMarking d k} (h : FlatSchemeRun rules ws m n) :
    Reach (DStep rules) m n := by
  induction h with
  | nil m => exact .refl _
  | cons w times hw hrest ih =>
      exact Reach.trans (fixedWordRun_reach rules hw) ih

theorem flatSchemeRun_ready_petriReach (rules : Fin k → PetriRule d)
    {ws : List (List (SplitAction k))} {m n : Marking d}
    (h : FlatSchemeRun rules ws (readyVec m) (readyVec n)) :
    Reach (PetriStep rules) m n := by
  have hv : Reach (DStep rules) (readyVec m) (readyVec n) :=
    flatSchemeRun_reach rules h
  exact (petriReach_iff_displacementVASReach rules m n).mpr hv

#print axioms dStep_iff_splitAction
#print axioms fixedWordRun_reach
#print axioms flatSchemeRun_reach
#print axioms flatSchemeRun_ready_petriReach

end RTA101
