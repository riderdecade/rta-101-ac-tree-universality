import RTA101.ACBoundedReach

/-! Executable enumeration of the four finite AC-root Petri rule families. -/

namespace RTA101

structure ACRuleBoolCode (a q : Nat) where
  atomOut : Fin a → Fin q → Bool
  epsilon : Fin q → Fin q → Bool
  contract : Fin q → Fin q → Fin q → Bool
  relabel : Fin q → Fin q → Fin q → Fin q → Bool

def ACRuleBoolCode.toRules {a q : Nat} (c : ACRuleBoolCode a q) :
    ACRules (Fin a) (Fin q) where
  atomOut i j := c.atomOut i j = true
  epsilon i j := c.epsilon i j = true
  contract i j out := c.contract i j out = true
  relabel i j out₁ out₂ := c.relabel i j out₁ out₂ = true

inductive ACRuleKind (a q : Nat)
  | atom (i : Fin a) (j : Fin q)
  | epsilon (i j : Fin q)
  | contract (i j out : Fin q)
  | relabel (i j out₁ out₂ : Fin q)
  deriving DecidableEq

def ACRuleKind.asPetri {a q : Nat} : ACRuleKind a q → PetriRule (a + q)
  | .atom i j => atomRule i j
  | .epsilon i j => epsilonRule i j
  | .contract i j out => contractRule i j out
  | .relabel i j out₁ out₂ => relabelRule i j out₁ out₂

def ACRuleBoolCode.enabled {a q : Nat} (c : ACRuleBoolCode a q) :
    ACRuleKind a q → Bool
  | .atom i j => c.atomOut i j
  | .epsilon i j => c.epsilon i j
  | .contract i j out => c.contract i j out
  | .relabel i j out₁ out₂ => c.relabel i j out₁ out₂

def allACRuleKinds (a q : Nat) : List (ACRuleKind a q) :=
  ((List.finRange a).flatMap fun i =>
    (List.finRange q).map fun j => .atom i j) ++
  ((List.finRange q).flatMap fun i =>
    (List.finRange q).map fun j => .epsilon i j) ++
  ((List.finRange q).flatMap fun i =>
    (List.finRange q).flatMap fun j =>
      (List.finRange q).map fun out => .contract i j out) ++
  ((List.finRange q).flatMap fun i =>
    (List.finRange q).flatMap fun j =>
      (List.finRange q).flatMap fun out₁ =>
        (List.finRange q).map fun out₂ => .relabel i j out₁ out₂)

theorem mem_allACRuleKinds {a q : Nat} (kind : ACRuleKind a q) :
    kind ∈ allACRuleKinds a q := by
  cases kind <;> simp [allACRuleKinds]

theorem acPetriStep_iff_exists_kind {a q : Nat}
    (c : ACRuleBoolCode a q) (m n : Marking (a + q)) :
    ACPetriStep c.toRules m n ↔
      ∃ kind : ACRuleKind a q,
        c.enabled kind = true ∧ Fires kind.asPetri m n := by
  constructor
  · intro h
    cases h with
    | atom i j hij hf => exact ⟨.atom i j, hij, hf⟩
    | epsilon i j hij hf => exact ⟨.epsilon i j, hij, hf⟩
    | contract i j out hij hf => exact ⟨.contract i j out, hij, hf⟩
    | relabel i j out₁ out₂ hij hf => exact ⟨.relabel i j out₁ out₂, hij, hf⟩
  · rintro ⟨kind, hallowed, hf⟩
    cases kind with
    | atom i j => exact .atom i j hallowed hf
    | epsilon i j => exact .epsilon i j hallowed hf
    | contract i j out => exact .contract i j out hallowed hf
    | relabel i j out₁ out₂ => exact .relabel i j out₁ out₂ hallowed hf

def ACRuleBoolCode.ruleList {a q : Nat} (c : ACRuleBoolCode a q) :
    List (PetriRule (a + q)) :=
  ((allACRuleKinds a q).filter fun k => c.enabled k = true).map ACRuleKind.asPetri

theorem ACRuleBoolCode.mem_ruleList_iff_exists_kind {a q : Nat}
    (c : ACRuleBoolCode a q) (rule : PetriRule (a + q)) :
    rule ∈ c.ruleList ↔
      ∃ kind : ACRuleKind a q,
        c.enabled kind = true ∧ kind.asPetri = rule := by
  simp [ruleList, List.mem_map, List.mem_filter, mem_allACRuleKinds]

def ACRuleBoolCode.ruleAt {a q : Nat} (c : ACRuleBoolCode a q) :
    Fin c.ruleList.length → PetriRule (a + q) :=
  fun i => c.ruleList.get i

theorem ACRuleBoolCode.petriStep_iff_acPetriStep {a q : Nat}
    (c : ACRuleBoolCode a q) (m n : Marking (a + q)) :
    PetriStep c.ruleAt m n ↔ ACPetriStep c.toRules m n := by
  rw [acPetriStep_iff_exists_kind]
  constructor
  · rintro ⟨i, hf⟩
    have hmem : c.ruleAt i ∈ c.ruleList :=
      List.mem_iff_get.mpr ⟨i, rfl⟩
    obtain ⟨kind, hallowed, heq⟩ := (c.mem_ruleList_iff_exists_kind _).mp hmem
    exact ⟨kind, hallowed, by simpa [heq, ruleAt] using hf⟩
  · rintro ⟨kind, hallowed, hf⟩
    have hmem : kind.asPetri ∈ c.ruleList :=
      (c.mem_ruleList_iff_exists_kind _).mpr ⟨kind, hallowed, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    refine ⟨i, ?_⟩
    change Fires (c.ruleList.get i) m n
    simpa only [hi] using hf

def ACRuleBoolCode.reachBool {a q : Nat} (c : ACRuleBoolCode a q)
    (start target : Marking (a + q)) : Bool :=
  boundedReachBool c.ruleAt start target

theorem ACRuleKind.totalMass_output_le_input {a q : Nat}
    (kind : ACRuleKind a q) :
    totalMass kind.asPetri.output ≤ totalMass kind.asPetri.input := by
  cases kind with
  | atom i j => simp [asPetri, atomRule, totalMass_unit]
  | epsilon i j => simp [asPetri, epsilonRule, totalMass_unit]
  | contract i j out =>
      simp [asPetri, contractRule, totalMass_add, totalMass_unit]
  | relabel i j out₁ out₂ =>
      simp [asPetri, relabelRule, totalMass_add, totalMass_unit]

theorem ACRuleBoolCode.ruleAt_totalMass_le {a q : Nat}
    (c : ACRuleBoolCode a q) (i : Fin c.ruleList.length) :
    totalMass (c.ruleAt i).output ≤ totalMass (c.ruleAt i).input := by
  have hmem : c.ruleAt i ∈ c.ruleList := List.mem_iff_get.mpr ⟨i, rfl⟩
  obtain ⟨kind, _, heq⟩ := (c.mem_ruleList_iff_exists_kind _).mp hmem
  rw [← heq]
  exact kind.totalMass_output_le_input

theorem ACRuleBoolCode.petriReach_iff_acPetriReach {a q : Nat}
    (c : ACRuleBoolCode a q) (m n : Marking (a + q)) :
    Reach (PetriStep c.ruleAt) m n ↔ Reach (ACPetriStep c.toRules) m n := by
  constructor
  · intro h
    induction h with
    | refl => exact Reach.refl _
    | tail hprev hstep ih =>
        exact Reach.tail ih ((c.petriStep_iff_acPetriStep _ _).mp hstep)
  · intro h
    induction h with
    | refl => exact Reach.refl _
    | tail hprev hstep ih =>
        exact Reach.tail ih ((c.petriStep_iff_acPetriStep _ _).mpr hstep)

theorem ACRuleBoolCode.reachBool_correct {a q : Nat}
    (c : ACRuleBoolCode a q) (start target : Marking (a + q)) :
    c.reachBool start target = true ↔
      Reach (ACPetriStep c.toRules) start target := by
  rw [reachBool]
  exact (boundedReachBool_correct c.ruleAt start target c.ruleAt_totalMass_le).trans
    (c.petriReach_iff_acPetriReach start target)

#print axioms ACRuleBoolCode.petriStep_iff_acPetriStep
#print axioms ACRuleBoolCode.reachBool_correct
#print axioms ACRuleBoolCode.reachBool
#print axioms ACRuleBoolCode.ruleAt

end RTA101
