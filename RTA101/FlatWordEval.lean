import RTA101.FlatWordSound

/-! Executable checking of one fixed transition-word certificate. -/

namespace RTA101

variable {d k : Nat}

def fireRule? (r : VRule d k) (m : VMarking d k) :
    Option (VMarking d k) :=
  if h : ∀ z, r.input z ≤ m z then
    some (fun z => m z - r.input z + r.output z)
  else none

theorem fireRule?_eq_some_iff (r : VRule d k)
    (m n : VMarking d k) :
    fireRule? r m = some n ↔ VFires r m n := by
  constructor
  · intro h
    by_cases hen : ∀ z, r.input z ≤ m z
    · simp only [fireRule?, dif_pos hen, Option.some.injEq] at h
      subst n
      let rest : VMarking d k := fun z => m z - r.input z
      refine ⟨rest, ?_, rfl⟩
      funext z
      exact (Nat.sub_add_cancel (hen z)).symm
    · simp [fireRule?] at h
      have hpos : ∀ z, r.input z ≤ m z := by
        intro z
        cases z with
        | inl a => exact h.1.1 a
        | inr b => exact h.1.2 b
      exact False.elim (hen hpos)
  · rintro ⟨rest, hm, hn⟩
    have hen : ∀ z, r.input z ≤ m z := by
      intro z
      have hz := congrArg (fun v : VMarking d k => v z) hm
      simp only [Pi.add_apply] at hz
      omega
    simp only [fireRule?, dif_pos hen, Option.some.injEq]
    funext z
    have hmz := congrArg (fun v : VMarking d k => v z) hm
    have hnz := congrArg (fun v : VMarking d k => v z) hn
    simp only [Pi.add_apply] at hmz hnz
    omega

theorem splitActionRule_disjoint (rules : Fin k → PetriRule d)
    (a : SplitAction k) (z : VPlace d k) :
    (splitActionRule rules a).input z = 0 ∨
      (splitActionRule rules a).output z = 0 := by
  cases a with
  | inl i =>
      cases z with
      | inl p => exact Or.inr (by simp [splitActionRule, startRule, busyVec])
      | inr o =>
          cases o with
          | none => exact Or.inr (by simp [splitActionRule, startRule, busyVec])
          | some j => exact Or.inl (by simp [splitActionRule, startRule, readyVec])
  | inr i =>
      cases z with
      | inl p => exact Or.inl (by simp [splitActionRule, finishRule, busyVec])
      | inr o =>
          cases o with
          | none => exact Or.inl (by simp [splitActionRule, finishRule, busyVec])
          | some j => exact Or.inr (by simp [splitActionRule, finishRule, readyVec])

theorem fireSplit?_eq_some_iff (rules : Fin k → PetriRule d)
    (a : SplitAction k) (m n : VMarking d k) :
    fireRule? (splitActionRule rules a) m = some n ↔
      DisplacementStep (splitActionRule rules a) m n := by
  rw [fireRule?_eq_some_iff]
  exact vFires_iff_displacement_of_disjoint _
    (splitActionRule_disjoint rules a) m n

def evalFixedWord? (rules : Fin k → PetriRule d) :
    List (SplitAction k) → VMarking d k → Option (VMarking d k)
  | [], m => some m
  | a :: w, m =>
      (fireRule? (splitActionRule rules a) m).bind (evalFixedWord? rules w)

theorem evalFixedWord?_eq_some_iff (rules : Fin k → PetriRule d)
    (w : List (SplitAction k)) (m n : VMarking d k) :
    evalFixedWord? rules w m = some n ↔ FixedWordRun rules w m n := by
  induction w generalizing m with
  | nil =>
      constructor
      · intro h
        have hmn : m = n := by simpa [evalFixedWord?] using h
        subst n
        exact .nil m
      · intro h
        cases h
        rfl
  | cons a w ih =>
      constructor
      · intro h
        cases hfire : fireRule? (splitActionRule rules a) m with
        | none => simp [evalFixedWord?, hfire] at h
        | some mid =>
            have htail : evalFixedWord? rules w mid = some n := by
              simpa [evalFixedWord?, hfire] using h
            exact .cons a ((fireSplit?_eq_some_iff rules a m mid).mp hfire)
              ((ih mid).mp htail)
      · intro h
        cases h with
        | cons _ hstep htail =>
            have hfire := (fireSplit?_eq_some_iff rules a m _).mpr hstep
            simpa [evalFixedWord?, hfire] using (ih _).mpr htail

#print axioms fireRule?_eq_some_iff
#print axioms fireSplit?_eq_some_iff
#print axioms evalFixedWord?_eq_some_iff

end RTA101
