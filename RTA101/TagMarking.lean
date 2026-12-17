import RTA101.ACRootComplete
import RTA101.ReverseTarget

/-! Counting finite atom tags and states as Petri places, with multiplicity. -/

namespace RTA101

def tagPlace {a q : Nat} (i : Fin a) : Fin (a + q) := Fin.castAdd q i
def statePlace {a q : Nat} (j : Fin q) : Fin (a + q) := Fin.natAdd a j

def tokenPlace {a q : Nat} : (Fin a ⊕ Fin q) → Fin (a + q)
  | .inl i => tagPlace i
  | .inr j => statePlace j

theorem tokenPlace_injective {a q : Nat} :
    Function.Injective (tokenPlace (a := a) (q := q)) := by
  have h : tokenPlace (a := a) (q := q) = finSumFinEquiv := by
    funext x
    cases x <;> rfl
  rw [h]
  exact finSumFinEquiv.injective

def countMarking {a q : Nat} (m : Multiset (Fin a ⊕ Fin q)) :
    Marking (a + q) := fun p => (m.map tokenPlace).count p

def unitMarking {d : Nat} (p : Fin d) : Marking d :=
  fun z => if z = p then 1 else 0

theorem countMarking_add {a q : Nat} (m n : Multiset (Fin a ⊕ Fin q)) :
    countMarking (m + n) = countMarking m + countMarking n := by
  funext p
  simp [countMarking, Multiset.map_add, Multiset.count_add, Pi.add_apply]

theorem countMarking_singleton {a q : Nat} (x : Fin a ⊕ Fin q) :
    countMarking ({x} : Multiset (Fin a ⊕ Fin q)) =
      unitMarking (tokenPlace x) := by
  funext p
  simp [countMarking, unitMarking, Multiset.count_singleton]

theorem countMarking_count {a q : Nat}
    (m : Multiset (Fin a ⊕ Fin q)) (x : Fin a ⊕ Fin q) :
    countMarking m (tokenPlace x) = m.count x := by
  exact Multiset.count_map_eq_count' tokenPlace m tokenPlace_injective x

theorem countMarking_injective {a q : Nat} :
    Function.Injective (countMarking (a := a) (q := q)) := by
  intro m n h
  apply Multiset.ext.mpr
  intro x
  have hx := congrFun h (tokenPlace x)
  simpa [countMarking_count] using hx

def atomRule {a q : Nat} (i : Fin a) (j : Fin q) : PetriRule (a + q) :=
  ⟨unitMarking (tagPlace i), unitMarking (statePlace j)⟩

def epsilonRule {a q : Nat} (i j : Fin q) : PetriRule (a + q) :=
  ⟨unitMarking (statePlace i), unitMarking (statePlace j)⟩

def contractRule {a q : Nat} (i j out : Fin q) : PetriRule (a + q) :=
  ⟨unitMarking (statePlace i) + unitMarking (statePlace j),
    unitMarking (statePlace out)⟩

def relabelRule {a q : Nat} (i j out₁ out₂ : Fin q) : PetriRule (a + q) :=
  ⟨unitMarking (statePlace i) + unitMarking (statePlace j),
    unitMarking (statePlace out₁) + unitMarking (statePlace out₂)⟩

inductive ACPetriStep {a q : Nat} (r : ACRules (Fin a) (Fin q)) :
    Marking (a + q) → Marking (a + q) → Prop
  | atom (i : Fin a) (j : Fin q) (h : r.atomOut i j)
      {m n : Marking (a + q)} :
      Fires (atomRule i j) m n → ACPetriStep r m n
  | epsilon (i j : Fin q) (h : r.epsilon i j)
      {m n : Marking (a + q)} :
      Fires (epsilonRule i j) m n → ACPetriStep r m n
  | contract (i j out : Fin q) (h : r.contract i j out)
      {m n : Marking (a + q)} :
      Fires (contractRule i j out) m n → ACPetriStep r m n
  | relabel (i j out₁ out₂ : Fin q) (h : r.relabel i j out₁ out₂)
      {m n : Marking (a + q)} :
      Fires (relabelRule i j out₁ out₂) m n → ACPetriStep r m n

private theorem Fires.add {d : Nat} (rule : PetriRule d)
    {m n : Marking d} (h : Fires rule m n) (extra : Marking d) :
    Fires rule (m + extra) (n + extra) := by
  obtain ⟨residual, hm, hn⟩ := h
  refine ⟨residual + extra, ?_, ?_⟩
  · rw [hm]
    ac_rfl
  · rw [hn]
    ac_rfl

theorem countMarking_pair {a q : Nat}
    (x y : Fin a ⊕ Fin q) :
    countMarking ({x} + {y} : Multiset (Fin a ⊕ Fin q)) =
      unitMarking (tokenPlace x) + unitMarking (tokenPlace y) := by
  rw [countMarking_add, countMarking_singleton, countMarking_singleton]

theorem lift_petri_fire {a q : Nat}
    (rule : PetriRule (a + q))
    (inputM outputM m : Multiset (Fin a ⊕ Fin q))
    (hin : countMarking inputM = rule.input)
    (hout : countMarking outputM = rule.output)
    (n : Marking (a + q))
    (hf : Fires rule (countMarking m) n) :
    ∃ rest : Multiset (Fin a ⊕ Fin q),
      m = inputM + rest ∧ n = countMarking (outputM + rest) := by
  obtain ⟨residual, hm, hn⟩ := hf
  have hle : inputM ≤ m := by
    apply Multiset.le_iff_count.mpr
    intro x
    have hx := congrFun hm (tokenPlace x)
    simp only [Pi.add_apply] at hx
    rw [← hin] at hx
    rw [countMarking_count] at hx
    rw [countMarking_count] at hx
    omega
  let rest := m - inputM
  have hsrc : m = inputM + rest := by
    dsimp [rest]
    rw [add_comm]
    exact (Multiset.add_sub_cancel hle).symm
  have hmark : countMarking rest = residual := by
    have hs := hm
    rw [hsrc, countMarking_add, hin] at hs
    apply add_right_cancel (b := rule.input)
    exact (add_comm (countMarking rest) rule.input).trans hs
  refine ⟨rest, hsrc, ?_⟩
  rw [countMarking_add, hout, hmark]
  exact hn.trans (add_comm residual rule.output)

theorem ACMultisetStep.countMarking_sound {a q : Nat}
    {r : ACRules (Fin a) (Fin q)}
    {m n : Multiset (Fin a ⊕ Fin q)}
    (h : ACMultisetStep r m n) :
    ACPetriStep r (countMarking m) (countMarking n) := by
  induction h with
  | atom i j hij =>
      apply ACPetriStep.atom i j hij
      rw [countMarking_singleton, countMarking_singleton]
      exact ⟨0, by simp [atomRule, tokenPlace, tagPlace],
        by simp [atomRule, tokenPlace, statePlace]⟩
  | epsilon i j hij =>
      apply ACPetriStep.epsilon i j hij
      rw [countMarking_singleton, countMarking_singleton]
      exact ⟨0, by simp [epsilonRule, tokenPlace, statePlace],
        by simp [epsilonRule, tokenPlace, statePlace]⟩
  | contract i j out hij =>
      apply ACPetriStep.contract i j out hij
      rw [countMarking_pair, countMarking_singleton]
      exact ⟨0, by simp [contractRule, tokenPlace, statePlace],
        by simp [contractRule, tokenPlace, statePlace]⟩
  | relabel i j out₁ out₂ hij =>
      apply ACPetriStep.relabel i j out₁ out₂ hij
      rw [countMarking_pair, countMarking_pair]
      exact ⟨0, by simp [relabelRule, tokenPlace, statePlace],
        by simp [relabelRule, tokenPlace, statePlace]⟩
  | add rest h ih =>
      rw [countMarking_add, countMarking_add]
      cases ih with
      | atom i j hij hf => exact .atom i j hij (Fires.add (atomRule i j) hf (countMarking rest))
      | epsilon i j hij hf => exact .epsilon i j hij (Fires.add (epsilonRule i j) hf (countMarking rest))
      | contract i j out hij hf => exact .contract i j out hij (Fires.add (contractRule i j out) hf (countMarking rest))
      | relabel i j out₁ out₂ hij hf =>
          exact ACPetriStep.relabel i j out₁ out₂ hij
            (Fires.add (relabelRule i j out₁ out₂) hf (countMarking rest))

theorem ACPetriStep.lift_from_countMarking {a q : Nat}
    {r : ACRules (Fin a) (Fin q)}
    (m : Multiset (Fin a ⊕ Fin q)) (n : Marking (a + q))
    (h : ACPetriStep r (countMarking m) n) :
    ∃ m' : Multiset (Fin a ⊕ Fin q),
      ACMultisetStep r m m' ∧ countMarking m' = n := by
  cases h with
  | atom i j hij hf =>
      obtain ⟨rest, hsrc, hdst⟩ := lift_petri_fire (atomRule i j)
        ({Sum.inl i} : Multiset (Fin a ⊕ Fin q)) {Sum.inr j} m
        (by simpa [atomRule, tokenPlace, tagPlace] using
          countMarking_singleton (Sum.inl i : Fin a ⊕ Fin q))
        (by simpa [atomRule, tokenPlace, statePlace] using
          countMarking_singleton (Sum.inr j : Fin a ⊕ Fin q)) n hf
      refine ⟨{Sum.inr j} + rest, ?_, hdst.symm⟩
      rw [hsrc]
      exact .add rest (.atom i j hij)
  | epsilon i j hij hf =>
      obtain ⟨rest, hsrc, hdst⟩ := lift_petri_fire (epsilonRule i j)
        ({Sum.inr i} : Multiset (Fin a ⊕ Fin q)) {Sum.inr j} m
        (by simpa [epsilonRule, tokenPlace, statePlace] using
          countMarking_singleton (Sum.inr i : Fin a ⊕ Fin q))
        (by simpa [epsilonRule, tokenPlace, statePlace] using
          countMarking_singleton (Sum.inr j : Fin a ⊕ Fin q)) n hf
      refine ⟨{Sum.inr j} + rest, ?_, hdst.symm⟩
      rw [hsrc]
      exact .add rest (.epsilon i j hij)
  | contract i j out hij hf =>
      obtain ⟨rest, hsrc, hdst⟩ := lift_petri_fire (contractRule i j out)
        ({Sum.inr i} + {Sum.inr j} : Multiset (Fin a ⊕ Fin q))
        {Sum.inr out} m
        (by simpa [contractRule, tokenPlace, statePlace] using
          countMarking_pair (Sum.inr i : Fin a ⊕ Fin q) (Sum.inr j))
        (by simpa [contractRule, tokenPlace, statePlace] using
          countMarking_singleton (Sum.inr out : Fin a ⊕ Fin q)) n hf
      refine ⟨{Sum.inr out} + rest, ?_, hdst.symm⟩
      rw [hsrc]
      exact .add rest (.contract i j out hij)
  | relabel i j out₁ out₂ hij hf =>
      obtain ⟨rest, hsrc, hdst⟩ := lift_petri_fire
        (relabelRule i j out₁ out₂)
        ({Sum.inr i} + {Sum.inr j} : Multiset (Fin a ⊕ Fin q))
        ({Sum.inr out₁} + {Sum.inr out₂}) m
        (by simpa [relabelRule, tokenPlace, statePlace] using
          countMarking_pair (Sum.inr i : Fin a ⊕ Fin q) (Sum.inr j))
        (by simpa [relabelRule, tokenPlace, statePlace] using
          countMarking_pair (Sum.inr out₁ : Fin a ⊕ Fin q) (Sum.inr out₂)) n hf
      refine ⟨({Sum.inr out₁} + {Sum.inr out₂}) + rest, ?_, hdst.symm⟩
      rw [hsrc]
      exact .add rest (.relabel i j out₁ out₂ hij)

theorem multisetReach_to_petriReach {a q : Nat}
    (r : ACRules (Fin a) (Fin q))
    {m n : Multiset (Fin a ⊕ Fin q)}
    (h : Reach (ACMultisetStep r) m n) :
    Reach (ACPetriStep r) (countMarking m) (countMarking n) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      exact .tail ih hstep.countMarking_sound

theorem petriReach_lift_from_countMarking {a q : Nat}
    (r : ACRules (Fin a) (Fin q))
    (m : Multiset (Fin a ⊕ Fin q)) (n : Marking (a + q))
    (h : Reach (ACPetriStep r) (countMarking m) n) :
    ∃ nM : Multiset (Fin a ⊕ Fin q),
      Reach (ACMultisetStep r) m nM ∧ countMarking nM = n := by
  induction h with
  | refl => exact ⟨m, .refl _, rfl⟩
  | tail hprev hstep ih =>
      obtain ⟨b, hb, hmark⟩ := ih
      rw [← hmark] at hstep
      obtain ⟨c, hbc, hcmark⟩ :=
        ACPetriStep.lift_from_countMarking b _ hstep
      exact ⟨c, .tail hb hbc, hcmark⟩

theorem multisetReach_iff_petriReach {a q : Nat}
    (r : ACRules (Fin a) (Fin q))
    (m n : Multiset (Fin a ⊕ Fin q)) :
    Reach (ACMultisetStep r) m n ↔
      Reach (ACPetriStep r) (countMarking m) (countMarking n) := by
  constructor
  · exact multisetReach_to_petriReach r
  · intro h
    obtain ⟨nM, hnM, heq⟩ :=
      petriReach_lift_from_countMarking r m (countMarking n) h
    have hnm : nM = n := countMarking_injective heq
    subst nM
    exact hnM

def ACRootEvent {a q : Nat} (r : ACRules (Fin a) (Fin q))
    (x y : ACRootTree (Fin a) (Fin q)) : Prop :=
  ACEquiv x y ∨ ModuloACRootStep r x y

theorem multisetReach_lift_to_root {a q : Nat}
    (r : ACRules (Fin a) (Fin q))
    {m n : Multiset (Fin a ⊕ Fin q)}
    (h : Reach (ACMultisetStep r) m n)
    (x : ACRootTree (Fin a) (Fin q)) (hx : x.flatten = m) :
    ∃ y : ACRootTree (Fin a) (Fin q),
      Reach (ACRootEvent r) x y ∧ y.flatten = n := by
  induction h generalizing x with
  | refl => exact ⟨x, .refl _, hx⟩
  | tail hprev hstep ih =>
      obtain ⟨y, hxy, hy⟩ := ih x hx
      obtain ⟨z, hyz, hz⟩ := hstep.lift_to_tree y hy
      exact ⟨z, .tail hxy (Or.inr hyz), hz⟩

theorem rootReach_iff_petriReach {a q : Nat}
    (r : ACRules (Fin a) (Fin q))
    (x y : ACRootTree (Fin a) (Fin q)) :
    Reach (ACRootEvent r) x y ↔
      Reach (ACPetriStep r) (countMarking x.flatten)
        (countMarking y.flatten) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail hprev hstep ih =>
        rcases hstep with hac | hroot
        · have hm : countMarking (a := a) (q := q) _ =
              countMarking _ := congrArg countMarking hac.flatten_eq
          rw [hm] at ih
          exact ih
        · exact .tail ih
            (moduloACRootStep_flatten_sound hroot).countMarking_sound
  · intro h
    obtain ⟨targetM, hmulti, hcount⟩ :=
      petriReach_lift_from_countMarking r x.flatten
        (countMarking y.flatten) h
    obtain ⟨z, hxz, hz⟩ :=
      multisetReach_lift_to_root r hmulti x rfl
    have hzy : ACEquiv z y :=
      (ACTree.flatten_eq_iff_ACEquiv _ _).mp
        (hz.trans (countMarking_injective hcount))
    exact .tail hxz (Or.inl hzy)

#print axioms ACPetriStep.lift_from_countMarking
#print axioms multisetReach_iff_petriReach
#print axioms rootReach_iff_petriReach

#print axioms ACMultisetStep.countMarking_sound

end RTA101
