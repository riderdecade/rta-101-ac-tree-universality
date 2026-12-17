import RTA101.SourceSyntax

/-! Finite configurations at a non-AC source root. A configuration is either
an output state or the original root symbol applied to an ordered tuple of
states. This keeps both the arity and the order of the source syntax. -/

namespace RTA101

abbrev OrdinaryRootConfig (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :=
  Fin A.stateCount ⊕ (Fin (A.signature.arity f) → Fin A.stateCount)

def OrdinaryRootConfig.decode (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :
    OrdinaryRootConfig A f → MixedTerm A.signature A.stateCount
  | .inl q => .state q
  | .inr qs => .node f (fun i => .state (qs i))

inductive OrdinaryRootStep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :
    OrdinaryRootConfig A f → OrdinaryRootConfig A f → Prop
  | epsilon (i : Fin A.ruleCount) (q p : Fin A.stateCount)
      (hr : A.rules i = .epsilon q p) :
      OrdinaryRootStep A f (.inl q) (.inl p)
  | coordinate (i : Fin A.ruleCount)
      (qs : Fin (A.signature.arity f) → Fin A.stateCount)
      (j : Fin (A.signature.arity f))
      (q p : Fin A.stateCount)
      (hq : qs j = q) (hr : A.rules i = .epsilon q p) :
      OrdinaryRootStep A f (.inr qs)
        (.inr (Function.update qs j p))
  | collapse (i : Fin A.ruleCount)
      (qs : Fin (A.signature.arity f) → Fin A.stateCount)
      (p : Fin A.stateCount)
      (hr : A.rules i = .collapse f qs p) :
      OrdinaryRootStep A f (.inr qs) (.inl p)
  | relabel (i : Fin A.ruleCount)
      (qs ps : Fin (A.signature.arity f) → Fin A.stateCount)
      (hr : A.rules i = .relabel f qs ps) :
      OrdinaryRootStep A f (.inr qs) (.inr ps)

theorem OrdinaryRootStep.sourceRewrite (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {x y : OrdinaryRootConfig A f}
    (h : OrdinaryRootStep A f x y) :
    SourceRewrite A (OrdinaryRootConfig.decode A f x)
      (OrdinaryRootConfig.decode A f y) := by
  cases h with
  | epsilon i q p hr =>
      apply SourceRewrite.root i
      simp [hr, SourceRule.applies, OrdinaryRootConfig.decode]
  | coordinate i qs j q p hq hr =>
      have hchild : SourceRewrite A (.state (qs j)) (.state p) := by
        apply SourceRewrite.root i
        simpa [hr, hq, SourceRule.applies]
      have hctx := SourceRewrite.context f
        (fun k => .state (qs k)) j (.state p) hchild
      have hupd :
          (fun k => (MixedTerm.state (Function.update qs j p k) :
            MixedTerm A.signature A.stateCount)) =
          Function.update (fun k =>
            (MixedTerm.state (qs k) : MixedTerm A.signature A.stateCount))
            j (.state p) := by
        funext k
        by_cases hk : k = j
        · subst k; simp
        · simp [hk]
      simpa [OrdinaryRootConfig.decode, hupd] using hctx
  | collapse i qs p hr =>
      apply SourceRewrite.root i
      simp [hr, SourceRule.applies, OrdinaryRootConfig.decode]
  | relabel i qs ps hr =>
      apply SourceRewrite.root i
      simp [hr, SourceRule.applies, OrdinaryRootConfig.decode]

theorem OrdinaryRootStep.stepModuloAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {x y : OrdinaryRootConfig A f}
    (h : OrdinaryRootStep A f x y) :
    StepModuloAC A (OrdinaryRootConfig.decode A f x)
      (OrdinaryRootConfig.decode A f y) :=
  ⟨_, _, .refl _, h.sourceRewrite A f, .refl _⟩

theorem sourceRewrite_state_ordinary (A : SourceAutomaton)
    (q : Fin A.stateCount)
    {out : MixedTerm A.signature A.stateCount}
    (h : SourceRewrite A (.state q) out) :
    ∃ i : Fin A.ruleCount, ∃ p : Fin A.stateCount,
      out = .state p ∧ A.rules i = .epsilon q p := by
  cases h with
  | root i hroot =>
      cases hr : A.rules i with
      | collapse g input p =>
          simp [hr, SourceRule.applies] at hroot
      | relabel g input output =>
          simp [hr, SourceRule.applies] at hroot
      | epsilon a b =>
          simp [hr, SourceRule.applies] at hroot
          obtain ⟨ha, hb⟩ := hroot
          cases ha
          exact ⟨i, b, hb, hr⟩

theorem ordinaryRootReach_sourceReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {x y : OrdinaryRootConfig A f}
    (h : Reach (OrdinaryRootStep A f) x y) :
    Reach (StepModuloAC A)
      (OrdinaryRootConfig.decode A f x)
      (OrdinaryRootConfig.decode A f y) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih => exact .tail ih (hstep.stepModuloAC A f)

#print axioms OrdinaryRootStep.sourceRewrite
#print axioms sourceRewrite_state_ordinary
#print axioms ordinaryRootReach_sourceReach

end RTA101
