import RTA101.OrdinaryRootConverse

/-! Executable finite ordinary-root graph search. -/

namespace RTA101

deriving instance DecidableEq for SourceRule

def OrdinaryRootExplicitStep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (x y : OrdinaryRootConfig A f) : Prop :=
  (∃ i : Fin A.ruleCount, ∃ q p : Fin A.stateCount,
    A.rules i = .epsilon q p ∧ x = .inl q ∧ y = .inl p) ∨
  (∃ i : Fin A.ruleCount,
    ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
    ∃ j : Fin (A.signature.arity f),
    ∃ q p : Fin A.stateCount,
    qs j = q ∧ A.rules i = .epsilon q p ∧
      x = .inr qs ∧ y = .inr (Function.update qs j p)) ∨
  (∃ i : Fin A.ruleCount,
    ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
    ∃ p : Fin A.stateCount,
    A.rules i = .collapse f qs p ∧ x = .inr qs ∧ y = .inl p) ∨
  (∃ i : Fin A.ruleCount,
    ∃ qs ps : Fin (A.signature.arity f) → Fin A.stateCount,
    A.rules i = .relabel f qs ps ∧ x = .inr qs ∧ y = .inr ps)

example (A : SourceAutomaton) (f : Fin A.signature.symbolCount)
    (x y : OrdinaryRootConfig A f) :
    Decidable (∃ i : Fin A.ruleCount, ∃ q p : Fin A.stateCount,
      A.rules i = .epsilon q p ∧ x = .inl q ∧ y = .inl p) := inferInstance

example (A : SourceAutomaton) (f : Fin A.signature.symbolCount)
    (x y : OrdinaryRootConfig A f) :
    Decidable (∃ i : Fin A.ruleCount,
      ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
      ∃ j : Fin (A.signature.arity f),
      ∃ q p : Fin A.stateCount,
      qs j = q ∧ A.rules i = .epsilon q p ∧
        x = .inr qs ∧ y = .inr (Function.update qs j p)) := inferInstance

example (A : SourceAutomaton) (f : Fin A.signature.symbolCount)
    (x y : OrdinaryRootConfig A f) :
    Decidable (∃ i : Fin A.ruleCount,
      ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
      ∃ p : Fin A.stateCount,
      A.rules i = .collapse f qs p ∧ x = .inr qs ∧ y = .inl p) := inferInstance

example (A : SourceAutomaton) (f : Fin A.signature.symbolCount)
    (x y : OrdinaryRootConfig A f) :
    Decidable (∃ i : Fin A.ruleCount,
      ∃ qs ps : Fin (A.signature.arity f) → Fin A.stateCount,
      A.rules i = .relabel f qs ps ∧ x = .inr qs ∧ y = .inr ps) := inferInstance

def ordinaryExplicitDecidable (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (x y : OrdinaryRootConfig A f) :
    Decidable (OrdinaryRootExplicitStep A f x y) := by
  letI : Decidable (∃ i : Fin A.ruleCount, ∃ q p : Fin A.stateCount,
      A.rules i = .epsilon q p ∧ x = .inl q ∧ y = .inl p) := inferInstance
  letI : Decidable (∃ i : Fin A.ruleCount,
      ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
      ∃ j : Fin (A.signature.arity f),
      ∃ q p : Fin A.stateCount,
      qs j = q ∧ A.rules i = .epsilon q p ∧
        x = .inr qs ∧ y = .inr (Function.update qs j p)) := inferInstance
  letI : Decidable (∃ i : Fin A.ruleCount,
      ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
      ∃ p : Fin A.stateCount,
      A.rules i = .collapse f qs p ∧ x = .inr qs ∧ y = .inl p) := inferInstance
  letI : Decidable (∃ i : Fin A.ruleCount,
      ∃ qs ps : Fin (A.signature.arity f) → Fin A.stateCount,
      A.rules i = .relabel f qs ps ∧ x = .inr qs ∧ y = .inr ps) := inferInstance
  unfold OrdinaryRootExplicitStep
  infer_instance

theorem ordinaryExplicitStep_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (x y : OrdinaryRootConfig A f) :
    OrdinaryRootExplicitStep A f x y ↔ OrdinaryRootStep A f x y := by
  constructor
  · intro h
    rcases h with ⟨i,q,p,hr,hx,hy⟩ |
      ⟨i,qs,j,q,p,hq,hr,hx,hy⟩ |
      ⟨i,qs,p,hr,hx,hy⟩ |
      ⟨i,qs,ps,hr,hx,hy⟩
    · subst x; subst y; exact .epsilon i q p hr
    · subst x; subst y; exact .coordinate i qs j q p hq hr
    · subst x; subst y; exact .collapse i qs p hr
    · subst x; subst y; exact .relabel i qs ps hr
  · intro h
    cases h with
    | epsilon i q p hr => exact Or.inl ⟨i,q,p,hr,rfl,rfl⟩
    | coordinate i qs j q p hq hr =>
        exact Or.inr (Or.inl ⟨i,qs,j,q,p,hq,hr,rfl,rfl⟩)
    | collapse i qs p hr =>
        exact Or.inr (Or.inr (Or.inl ⟨i,qs,p,hr,rfl,rfl⟩))
    | relabel i qs ps hr =>
        exact Or.inr (Or.inr (Or.inr ⟨i,qs,ps,hr,rfl,rfl⟩))

def ordinaryStepBool (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (x y : OrdinaryRootConfig A f) : Bool := by
  letI := ordinaryExplicitDecidable A f x y
  exact decide (OrdinaryRootExplicitStep A f x y)

theorem ordinaryStepBool_eq_true_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (x y : OrdinaryRootConfig A f) :
    ordinaryStepBool A f x y = true ↔ OrdinaryRootStep A f x y := by
  rw [← ordinaryExplicitStep_iff]
  simp [ordinaryStepBool]

def ordinaryNext (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (S : Finset (OrdinaryRootConfig A f)) :
    Finset (OrdinaryRootConfig A f) :=
  S ∪ Finset.univ.filter (fun y =>
    ∃ x ∈ S, ordinaryStepBool A f x y = true)

theorem ordinary_subset_next (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (S : Finset (OrdinaryRootConfig A f)) :
    S ⊆ ordinaryNext A f S := by
  intro x hx
  exact Finset.mem_union.mpr (Or.inl hx)

def ordinaryClosure (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (S : Finset (OrdinaryRootConfig A f)) :
    Finset (OrdinaryRootConfig A f) :=
  if h : ordinaryNext A f S = S then S
  else ordinaryClosure A f (ordinaryNext A f S)
termination_by Fintype.card (OrdinaryRootConfig A f) - S.card
decreasing_by
  have hsub := ordinary_subset_next A f S
  have hproper : S ⊂ ordinaryNext A f S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by intro heq; exact h heq.symm⟩
  have hcard := Finset.card_lt_card hproper
  have hbound : (ordinaryNext A f S).card ≤
      Fintype.card (OrdinaryRootConfig A f) := Finset.card_le_univ _
  omega

theorem ordinary_mem_next_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (S : Finset (OrdinaryRootConfig A f))
    (y : OrdinaryRootConfig A f) :
    y ∈ ordinaryNext A f S ↔
      y ∈ S ∨ ∃ x ∈ S, OrdinaryRootStep A f x y := by
  simp [ordinaryNext, ordinaryStepBool_eq_true_iff]

theorem ordinaryClosure_fixed (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (S : Finset (OrdinaryRootConfig A f)) :
    ordinaryNext A f (ordinaryClosure A f S) =
      ordinaryClosure A f S := by
  induction S using ordinaryClosure.induct A f with
  | case1 S h =>
      rw [ordinaryClosure.eq_def, dif_pos h]
      exact h
  | case2 S h ih =>
      rw [ordinaryClosure.eq_def, dif_neg h]
      exact ih

theorem ordinary_subset_closure (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (S : Finset (OrdinaryRootConfig A f)) :
    S ⊆ ordinaryClosure A f S := by
  induction S using ordinaryClosure.induct A f with
  | case1 S h =>
      rw [ordinaryClosure.eq_def, dif_pos h]
  | case2 S h ih =>
      rw [ordinaryClosure.eq_def, dif_neg h]
      exact (ordinary_subset_next A f S).trans ih

theorem ordinary_closure_sound (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (start : OrdinaryRootConfig A f)
    (S : Finset (OrdinaryRootConfig A f))
    (hS : ∀ y ∈ S, Reach (OrdinaryRootStep A f) start y) :
    ∀ y ∈ ordinaryClosure A f S,
      Reach (OrdinaryRootStep A f) start y := by
  induction S using ordinaryClosure.induct A f with
  | case1 S h =>
      rw [ordinaryClosure.eq_def, dif_pos h]
      exact hS
  | case2 S h ih =>
      rw [ordinaryClosure.eq_def, dif_neg h]
      apply ih
      intro y hy
      rcases (ordinary_mem_next_iff A f S y).mp hy with hyS | ⟨x,hx,hxy⟩
      · exact hS y hyS
      · exact .tail (hS x hx) hxy

theorem ordinary_reach_mem_closure (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (start y : OrdinaryRootConfig A f)
    (h : Reach (OrdinaryRootStep A f) start y) :
    y ∈ ordinaryClosure A f {start} := by
  induction h with
  | refl =>
      exact ordinary_subset_closure A f {start} (Finset.mem_singleton_self _)
  | tail hprev hstep ih =>
      have hnext : _ ∈ ordinaryNext A f (ordinaryClosure A f {start}) :=
        (ordinary_mem_next_iff A f _ _).mpr (Or.inr ⟨_, ih, hstep⟩)
      rw [ordinaryClosure_fixed] at hnext
      exact hnext

theorem ordinary_mem_closure_iff_reach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (start y : OrdinaryRootConfig A f) :
    y ∈ ordinaryClosure A f {start} ↔
      Reach (OrdinaryRootStep A f) start y := by
  constructor
  · intro hy
    exact ordinary_closure_sound A f start {start}
      (by intro z hz; have hz' := Finset.mem_singleton.mp hz;
          subst z; exact .refl _) y hy
  · exact ordinary_reach_mem_closure A f start y

def ordinaryReachBool (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (start y : OrdinaryRootConfig A f) : Bool :=
  decide (y ∈ ordinaryClosure A f {start})

theorem ordinaryReachBool_eq_true_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (start y : OrdinaryRootConfig A f) :
    ordinaryReachBool A f start y = true ↔
      Reach (OrdinaryRootStep A f) start y := by
  simp [ordinaryReachBool, ordinary_mem_closure_iff_reach]

def ordinaryDBool (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (q : Fin A.stateCount) : Bool := by
  letI : Decidable (∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
      (∀ i, qs i ∈ B i) ∧
        ordinaryReachBool A f (.inr qs) (.inl q) = true) := inferInstance
  exact decide (∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
    (∀ i, qs i ∈ B i) ∧
      ordinaryReachBool A f (.inr qs) (.inl q) = true)

theorem ordinaryDBool_eq_true_iff_D (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (q : Fin A.stateCount) :
    ordinaryDBool A f B q = true ↔ OrdinaryRootD A f B q := by
  simp [ordinaryDBool, OrdinaryRootD, ordinaryReachBool_eq_true_iff]

theorem ordinaryDBool_eq_true_iff_sourceOut (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (children : Fin (A.signature.arity f) → GroundTerm A.signature)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (hB : ∀ i p, p ∈ B i ↔ SourceOut A (children i) p)
    (q : Fin A.stateCount) :
    ordinaryDBool A f B q = true ↔
      SourceOut A (.node f children) q := by
  rw [ordinaryDBool_eq_true_iff_D]
  exact (ordinary_root_sourceOut_iff_D A f hf children B hB q).symm

#print axioms ordinaryReachBool_eq_true_iff
#print axioms ordinaryDBool_eq_true_iff_D
#print axioms ordinaryDBool_eq_true_iff_sourceOut
#print axioms ordinaryStepBool_eq_true_iff
#print axioms ordinaryStepBool
#print axioms ordinaryReachBool
#print axioms ordinaryDBool

private abbrev ordinaryTestSignature : SourceSignature :=
  { symbolCount := 1
    arity := fun _ => 0
    isAC := fun _ => false
    ac_binary := by intro f h; cases h }

private abbrev ordinaryTestAutomaton : SourceAutomaton :=
  { signature := ordinaryTestSignature
    stateCount := 1
    ruleCount := 1
    rules := fun _ => .collapse 0 (fun i => Fin.elim0 i) 0
    finalStates := {0} }

#eval ordinaryStepBool ordinaryTestAutomaton 0
  (.inr (fun i => Fin.elim0 i)) (.inl 0)
#eval ordinaryReachBool ordinaryTestAutomaton 0
  (.inr (fun i => Fin.elim0 i)) (.inl 0)
#eval ordinaryDBool ordinaryTestAutomaton 0
  (fun i => Fin.elim0 i) 0

end RTA101
