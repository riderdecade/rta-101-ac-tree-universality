import RTA101.SourceACRuleCode

/-! Transport AC-root Petri markings along a bijection of atom-profile tags. -/

namespace RTA101

def acPlaceReindex {a b q : Nat} (e : Fin a ≃ Fin b) :
    Fin (a + q) ≃ Fin (b + q) :=
  (finSumFinEquiv : (Fin a ⊕ Fin q) ≃ Fin (a + q)).symm |>.trans
    ((Equiv.sumCongr e (Equiv.refl (Fin q))).trans finSumFinEquiv)

theorem acPlaceReindex_tag {a b q : Nat} (e : Fin a ≃ Fin b)
    (i : Fin a) :
    acPlaceReindex (q := q) e (tagPlace i) = tagPlace (e i) := by
  simp [acPlaceReindex, tagPlace, finSumFinEquiv]

theorem acPlaceReindex_state {a b q : Nat} (e : Fin a ≃ Fin b)
    (j : Fin q) :
    acPlaceReindex (a := a) (b := b) e (statePlace j) = statePlace j := by
  simp [acPlaceReindex, statePlace, finSumFinEquiv]

def acTransportMarking {a b q : Nat} (e : Fin a ≃ Fin b)
    (m : Marking (a + q)) : Marking (b + q) :=
  fun p => m ((acPlaceReindex (q := q) e).symm p)

theorem acTransportMarking_add {a b q : Nat} (e : Fin a ≃ Fin b)
    (m n : Marking (a + q)) :
    acTransportMarking (q := q) e (m + n) =
      acTransportMarking e m + acTransportMarking e n := by
  rfl

theorem acTransportMarking_unit {a b q : Nat} (e : Fin a ≃ Fin b)
    (p : Fin (a + q)) :
    acTransportMarking e (unitMarking p) =
      unitMarking (acPlaceReindex (q := q) e p) := by
  funext z
  simp [acTransportMarking, unitMarking, Equiv.symm_apply_eq]

theorem acTransportMarking_symm {a b q : Nat} (e : Fin a ≃ Fin b)
    (m : Marking (a + q)) :
    acTransportMarking (q := q) e.symm (acTransportMarking e m) = m := by
  funext p
  simp [acTransportMarking, acPlaceReindex]

theorem acTransportMarking_symm_apply {a b q : Nat} (e : Fin a ≃ Fin b)
    (m : Marking (b + q)) :
    acTransportMarking e (acTransportMarking e.symm m) = m := by
  simpa only [Equiv.symm_symm] using
    acTransportMarking_symm (q := q) e.symm m

def acTransportRule {a b q : Nat} (e : Fin a ≃ Fin b)
    (r : PetriRule (a + q)) : PetriRule (b + q) where
  input := acTransportMarking e r.input
  output := acTransportMarking e r.output

theorem acFires_transport {a b q : Nat} (e : Fin a ≃ Fin b)
    {r : PetriRule (a + q)} {m n : Marking (a + q)}
    (h : Fires r m n) :
    Fires (acTransportRule e r)
      (acTransportMarking e m) (acTransportMarking e n) := by
  obtain ⟨residual, hm, hn⟩ := h
  refine ⟨acTransportMarking e residual, ?_, ?_⟩
  · exact (congrArg (acTransportMarking e) hm).trans
      (acTransportMarking_add e residual r.input)
  · exact (congrArg (acTransportMarking e) hn).trans
      (acTransportMarking_add e residual r.output)

theorem acTransportRule_atom {a b q : Nat} (e : Fin a ≃ Fin b)
    (i : Fin a) (j : Fin q) :
    acTransportRule e (atomRule i j) = atomRule (e i) j := by
  simp [acTransportRule, atomRule, acTransportMarking_unit,
    acPlaceReindex_tag, acPlaceReindex_state]

theorem acTransportRule_epsilon {a b q : Nat} (e : Fin a ≃ Fin b)
    (i j : Fin q) :
    acTransportRule e (epsilonRule i j) = epsilonRule i j := by
  simp [acTransportRule, epsilonRule, acTransportMarking_unit,
    acPlaceReindex_state]

theorem acTransportRule_contract {a b q : Nat} (e : Fin a ≃ Fin b)
    (i j out : Fin q) :
    acTransportRule e (contractRule i j out) = contractRule i j out := by
  simp [acTransportRule, contractRule, acTransportMarking_add,
    acTransportMarking_unit, acPlaceReindex_state]

theorem acTransportRule_relabel {a b q : Nat} (e : Fin a ≃ Fin b)
    (i j out₁ out₂ : Fin q) :
    acTransportRule e (relabelRule i j out₁ out₂) =
      relabelRule i j out₁ out₂ := by
  simp [acTransportRule, relabelRule, acTransportMarking_add,
    acTransportMarking_unit, acPlaceReindex_state]

theorem acPetriStep_reindex_iff {a b q : Nat}
    (r : ACRules (Fin b) (Fin q)) (e : Fin a ≃ Fin b)
    (m n : Marking (a + q)) :
    ACPetriStep (r.reindexAtoms e) m n ↔
      ACPetriStep r (acTransportMarking e m) (acTransportMarking e n) := by
  constructor
  · intro h
    cases h with
    | atom i j hij hf =>
        exact .atom (e i) j hij
          (by simpa [acTransportRule_atom] using acFires_transport e hf)
    | epsilon i j hij hf =>
        exact ACPetriStep.epsilon (r := r) i j hij
          (by simpa [acTransportRule_epsilon] using acFires_transport e hf)
    | contract i j out hij hf =>
        exact ACPetriStep.contract (r := r) i j out hij
          (by simpa [acTransportRule_contract] using acFires_transport e hf)
    | relabel i j out₁ out₂ hij hf =>
        exact ACPetriStep.relabel (r := r) i j out₁ out₂ hij
          (by simpa [acTransportRule_relabel] using acFires_transport e hf)
  · intro h
    cases h with
    | atom i j hij hf =>
        have hf' := acFires_transport e.symm hf
        exact .atom (e.symm i) j (by simpa [ACRules.reindexAtoms] using hij)
          (by simpa [acTransportRule_atom, acTransportMarking_symm] using hf')
    | epsilon i j hij hf =>
        have hf' := acFires_transport e.symm hf
        exact ACPetriStep.epsilon (r := r.reindexAtoms e) i j
          (by simpa [ACRules.reindexAtoms] using hij)
          (by simpa [acTransportRule_epsilon, acTransportMarking_symm] using hf')
    | contract i j out hij hf =>
        have hf' := acFires_transport e.symm hf
        exact ACPetriStep.contract (r := r.reindexAtoms e) i j out
          (by simpa [ACRules.reindexAtoms] using hij)
          (by simpa [acTransportRule_contract, acTransportMarking_symm] using hf')
    | relabel i j out₁ out₂ hij hf =>
        have hf' := acFires_transport e.symm hf
        exact ACPetriStep.relabel (r := r.reindexAtoms e) i j out₁ out₂
          (by simpa [ACRules.reindexAtoms] using hij)
          (by simpa [acTransportRule_relabel, acTransportMarking_symm] using hf')

theorem acPetriReach_reindex_iff {a b q : Nat}
    (r : ACRules (Fin b) (Fin q)) (e : Fin a ≃ Fin b)
    (m n : Marking (a + q)) :
    Reach (ACPetriStep (r.reindexAtoms e)) m n ↔
      Reach (ACPetriStep r)
        (acTransportMarking e m) (acTransportMarking e n) := by
  constructor
  · intro h
    induction h with
    | refl => exact Reach.refl _
    | tail hprev hstep ih =>
        exact Reach.tail ih ((acPetriStep_reindex_iff r e _ _).mp hstep)
  · intro h
    have hback : ∀ {x y : Marking (b + q)},
        Reach (ACPetriStep r) x y →
          Reach (ACPetriStep (r.reindexAtoms e))
            (acTransportMarking e.symm x) (acTransportMarking e.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Reach.refl _
      | tail hprev hstep ih =>
          apply Reach.tail ih
          apply (acPetriStep_reindex_iff r e _ _).mpr
          simpa only [acTransportMarking_symm_apply] using hstep
    simpa [acTransportMarking_symm] using hback h

theorem acTransportMarking_state_unit {a b q : Nat} (e : Fin a ≃ Fin b)
    (j : Fin q) :
    acTransportMarking e (unitMarking (statePlace (a := a) j)) =
      unitMarking (statePlace (a := b) j) := by
  simp [acTransportMarking_unit, acPlaceReindex_state]

theorem SourceAutomaton.canonicalACPetriReach_iff_legacy (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (m n : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    Reach (ACPetriStep (A.canonicalACRuleBoolCode f hf).toRules) m n ↔
      Reach (ACPetriStep (finiteProfileRules A f hf))
        (acTransportMarking (canonicalToLegacyProfile A.stateCount) m)
        (acTransportMarking (canonicalToLegacyProfile A.stateCount) n) := by
  rw [A.canonicalACRuleBoolCode_eq_reindex f hf]
  exact acPetriReach_reindex_iff (finiteProfileRules A f hf)
    (canonicalToLegacyProfile A.stateCount) m n

theorem SourceAutomaton.canonicalACSingletonReach_iff_legacy (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount))
    (j : Fin A.stateCount) :
    Reach (ACPetriStep (A.canonicalACRuleBoolCode f hf).toRules) m
      (unitMarking (statePlace (a := CanonicalProfileCount A.stateCount) j)) ↔
      Reach (ACPetriStep (finiteProfileRules A f hf))
        (acTransportMarking (canonicalToLegacyProfile A.stateCount) m)
        (unitMarking (statePlace (a := ProfileCount A.stateCount) j)) := by
  simpa [acTransportMarking_state_unit] using
    A.canonicalACPetriReach_iff_legacy f hf m
      (unitMarking (statePlace (a := CanonicalProfileCount A.stateCount) j))

theorem SourceAutomaton.canonicalACSingletonReachBool_iff_legacy
    (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount))
    (j : Fin A.stateCount) :
    (A.canonicalACRuleBoolCode f hf).reachBool m
      (unitMarking (statePlace (a := CanonicalProfileCount A.stateCount) j)) = true ↔
      Reach (ACPetriStep (finiteProfileRules A f hf))
        (acTransportMarking (canonicalToLegacyProfile A.stateCount) m)
        (unitMarking (statePlace (a := ProfileCount A.stateCount) j)) := by
  exact ((A.canonicalACRuleBoolCode f hf).reachBool_correct m _).trans
    (A.canonicalACSingletonReach_iff_legacy f hf m j)

#print axioms SourceAutomaton.canonicalACSingletonReach_iff_legacy
#print axioms SourceAutomaton.canonicalACSingletonReachBool_iff_legacy

end RTA101
