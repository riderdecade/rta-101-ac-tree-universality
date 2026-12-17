import RTA101.FlatWordEval

/-! Executable checking for a finite list of fixed words and exponents. -/

namespace RTA101

variable {d k : Nat}

abbrev CountedScheme (k : Nat) := List (List (SplitAction k) × Nat)

def evalCountedScheme? (rules : Fin k → PetriRule d) :
    CountedScheme k → VMarking d k → Option (VMarking d k)
  | [], m => some m
  | (w, times) :: rest, m =>
      (evalFixedWord? rules ((List.replicate times w).flatten) m).bind
        (evalCountedScheme? rules rest)

inductive CountedSchemeRun (rules : Fin k → PetriRule d) :
    CountedScheme k → VMarking d k → VMarking d k → Prop
  | nil (m : VMarking d k) : CountedSchemeRun rules [] m m
  | cons (w : List (SplitAction k)) (times : Nat)
      {rest : CountedScheme k} {m mid n : VMarking d k} :
      RepeatedWordRun rules w times m mid →
      CountedSchemeRun rules rest mid n →
      CountedSchemeRun rules ((w, times) :: rest) m n

theorem evalCountedScheme?_eq_some_iff (rules : Fin k → PetriRule d)
    (scheme : CountedScheme k) (m n : VMarking d k) :
    evalCountedScheme? rules scheme m = some n ↔
      CountedSchemeRun rules scheme m n := by
  induction scheme generalizing m with
  | nil =>
      constructor
      · intro h
        have hmn : m = n := by simpa [evalCountedScheme?] using h
        subst n
        exact .nil m
      · intro h
        cases h
        rfl
  | cons head rest ih =>
      rcases head with ⟨w, times⟩
      constructor
      · intro h
        cases hword : evalFixedWord? rules
            ((List.replicate times w).flatten) m with
        | none => simp [evalCountedScheme?, hword] at h
        | some mid =>
            have htail : evalCountedScheme? rules rest mid = some n := by
              simpa [evalCountedScheme?, hword] using h
            exact .cons w times
              ((evalFixedWord?_eq_some_iff rules _ m mid).mp hword)
              ((ih mid).mp htail)
      · intro h
        cases h with
        | cons _ _ hword htail =>
            have heval := (evalFixedWord?_eq_some_iff rules _ m _).mpr hword
            simpa [evalCountedScheme?, heval] using (ih _).mpr htail

theorem countedSchemeRun_flatSchemeRun (rules : Fin k → PetriRule d)
    {scheme : CountedScheme k} {m n : VMarking d k}
    (h : CountedSchemeRun rules scheme m n) :
    FlatSchemeRun rules (scheme.map Prod.fst) m n := by
  induction h with
  | nil m => exact .nil m
  | cons w times hw htail ih => exact .cons w times hw ih

theorem evalCountedScheme?_ready_petriReach (rules : Fin k → PetriRule d)
    (scheme : CountedScheme k) (m n : Marking d)
    (h : evalCountedScheme? rules scheme (readyVec m) =
      some (readyVec n)) :
    Reach (PetriStep rules) m n := by
  have hrun := (evalCountedScheme?_eq_some_iff rules scheme _ _).mp h
  exact flatSchemeRun_ready_petriReach rules
    (countedSchemeRun_flatSchemeRun rules hrun)

#print axioms evalCountedScheme?_eq_some_iff
#print axioms countedSchemeRun_flatSchemeRun
#print axioms evalCountedScheme?_ready_petriReach

end RTA101
