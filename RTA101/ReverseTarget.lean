import RTA101.LiteralVAS

/-! Reversal and finite-target initialization for the AC-root reachability test. -/

namespace RTA101

def reverseRule {d : Nat} (r : PetriRule d) : PetriRule d :=
  ⟨r.output, r.input⟩

theorem fires_reverse_iff {d : Nat} (r : PetriRule d)
    (m n : Marking d) :
    Fires r m n ↔ Fires (reverseRule r) n m := by
  constructor
  · rintro ⟨residual, hm, hn⟩
    exact ⟨residual, hn, hm⟩
  · rintro ⟨residual, hn, hm⟩
    exact ⟨residual, hm, hn⟩

theorem petriStep_reverse_iff {d k : Nat}
    (rules : Fin k → PetriRule d) (m n : Marking d) :
    PetriStep rules m n ↔
      PetriStep (fun i => reverseRule (rules i)) n m := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (fires_reverse_iff (rules i) m n).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (fires_reverse_iff (rules i) m n).mpr hi⟩

private theorem reverseReach {d k : Nat}
    (rules : Fin k → PetriRule d) {a b : Marking d}
    (h : Reach (PetriStep rules) a b) :
    Reach (PetriStep (fun i => reverseRule (rules i))) b a := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      exact Reach.trans (Reach.single ((petriStep_reverse_iff rules _ _).mp hstep)) ih

theorem petriReach_reverse_iff {d k : Nat}
    (rules : Fin k → PetriRule d) (m n : Marking d) :
    Reach (PetriStep rules) m n ↔
      Reach (PetriStep (fun i => reverseRule (rules i))) n m := by
  constructor
  · exact reverseReach rules
  · intro h
    have hback := reverseReach (fun i => reverseRule (rules i)) h
    simpa [reverseRule] using hback

inductive Initialized (d : Nat)
  | start
  | selected (m : Marking d)

inductive InitStep {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d) :
    Initialized d → Initialized d → Prop
  | choose (j : Fin t) : InitStep rules targets .start (.selected (targets j))
  | run {m n : Marking d} :
      PetriStep rules m n →
      InitStep rules targets (.selected m) (.selected n)

theorem initialized_reach_iff {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d)
    (m : Marking d) :
    Reach (InitStep rules targets) .start (.selected m) ↔
      ∃ j : Fin t, Reach (PetriStep rules) (targets j) m := by
  constructor
  · intro h
    have lift {z : Initialized d}
        (hz : Reach (InitStep rules targets) .start z) :
        z = .start ∨ ∃ j : Fin t, ∃ n : Marking d,
          z = .selected n ∧ Reach (PetriStep rules) (targets j) n := by
      induction hz with
      | refl => exact Or.inl rfl
      | tail hprev hstep ih =>
          cases hstep with
          | choose j => exact Or.inr ⟨j, targets j, rfl, .refl _⟩
          | run hrun =>
              rcases ih with hs | ⟨j, n, hn, hreach⟩
              · cases hs
              · cases hn
                exact Or.inr ⟨j, _, rfl, .tail hreach hrun⟩
    rcases lift h with hs | ⟨j, n, hn, hreach⟩
    · cases hs
    · cases hn
      exact ⟨j, hreach⟩
  · rintro ⟨j, h⟩
    have hchosen : Reach (InitStep rules targets) .start
        (.selected (targets j)) := Reach.single (.choose j)
    induction h with
    | refl => exact hchosen
    | tail hprev hstep ih => exact .tail ih (.run hstep)

#print axioms petriReach_reverse_iff
#print axioms initialized_reach_iff

end RTA101
