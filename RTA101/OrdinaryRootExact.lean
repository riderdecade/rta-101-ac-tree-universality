import RTA101.OrdinaryRoot
import RTA101.AtomRootInvariant
import RTA101.SourceACProfile

/-! Source-faithful ordered-root decomposition for a symbol not designated AC.
This is the shape invariant needed before relating complete source traces to
the finite ordinary-root graph. -/

namespace RTA101

private theorem node_of_rootSymbol {S : SourceSignature} {n : Nat}
    (f : Fin S.symbolCount) (x : MixedTerm S n)
    (h : rootSymbol x = some f) :
    ∃ args : Fin (S.arity f) → MixedTerm S n, x = .node f args := by
  cases x with
  | state q => simp [rootSymbol] at h
  | node g args =>
      have hgf : g = f := by simpa [rootSymbol] using h
      subst g
      exact ⟨args, rfl⟩

private theorem node_args_eq {S : SourceSignature} {n : Nat}
    (f : Fin S.symbolCount)
    (a b : Fin (S.arity f) → MixedTerm S n)
    (h : MixedTerm.node f a = MixedTerm.node f b) : a = b := by
  injection h

theorem SourceAC.nonAC_node_children {S : SourceSignature} {n : Nat}
    {x y : MixedTerm S n} (h : SourceAC x y)
    (f : Fin S.symbolCount) (hf : S.isAC f = false)
    (args : Fin (S.arity f) → MixedTerm S n)
    (hx : x = .node f args) :
    ∃ ys : Fin (S.arity f) → MixedTerm S n,
      y = .node f ys ∧ ∀ i, SourceAC (args i) (ys i) := by
  induction h generalizing args with
  | refl z =>
      subst z
      exact ⟨args, rfl, fun _ => .refl _⟩
  | symm h ih =>
      rename_i x₁ y₁
      have hroot : rootSymbol x₁ = some f := by
        calc
          rootSymbol x₁ = rootSymbol y₁ := h.rootSymbol_eq
          _ = some f := by simp [hx, rootSymbol]
      obtain ⟨xs, hxs⟩ := node_of_rootSymbol f x₁ hroot
      obtain ⟨ys, hys, hchildren⟩ := ih xs hxs
      have hargs : args = ys := node_args_eq f args ys (hx.symm.trans hys)
      subst ys
      exact ⟨xs, hxs, fun i => (hchildren i).symm⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      obtain ⟨mid, hmid, hleft⟩ := ih₁ args hx
      obtain ⟨ys, hys, hright⟩ := ih₂ mid hmid
      exact ⟨ys, hys, fun i => (hleft i).trans (hright i)⟩
  | comm g hg a b =>
      have hgf : g = f := by
        have hr := congrArg rootSymbol hx
        simpa [binaryNode, rootSymbol] using hr
      subst g
      simp [hf] at hg
  | assoc g hg a b c =>
      have hgf : g = f := by
        have hr := congrArg rootSymbol hx
        simpa [binaryNode, rootSymbol] using hr
      subst g
      simp [hf] at hg
  | context g as i out hchild ih =>
      have hgf : g = f := by
        have hr := congrArg rootSymbol hx
        simpa [rootSymbol] using hr
      subst g
      have has : as = args := node_args_eq f as args hx
      subst as
      refine ⟨Function.update args i out, rfl, ?_⟩
      intro j
      by_cases hji : j = i
      · subst j
        simpa using hchild
      · simpa [hji] using (SourceAC.refl (args j))

theorem sourceRewrite_node_ordinary (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (qs : Fin (A.signature.arity f) → Fin A.stateCount)
    {out : MixedTerm A.signature A.stateCount}
    (h : SourceRewrite A (.node f (fun j => .state (qs j))) out) :
    ∃ y : OrdinaryRootConfig A f,
      OrdinaryRootStep A f (.inr qs) y ∧
      OrdinaryRootConfig.decode A f y = out := by
  cases h with
  | root i hroot =>
      cases hr : A.rules i with
      | collapse g input p =>
          rw [hr] at hroot
          dsimp [SourceRule.applies] at hroot
          obtain ⟨hin, hout⟩ := hroot
          have hfg : f = g := by
            have h := congrArg rootSymbol hin
            simpa [rootSymbol] using h
          subst g
          have hargs := node_args_eq f _ _ hin
          have hqi : qs = input := by
            funext j
            exact MixedTerm.state.inj (congrFun hargs j)
          subst input
          exact ⟨.inl p, .collapse i qs p hr, hout.symm⟩
      | relabel g input output =>
          rw [hr] at hroot
          dsimp [SourceRule.applies] at hroot
          obtain ⟨hin, hout⟩ := hroot
          have hfg : f = g := by
            have h := congrArg rootSymbol hin
            simpa [rootSymbol] using h
          subst g
          have hargs := node_args_eq f _ _ hin
          have hqi : qs = input := by
            funext j
            exact MixedTerm.state.inj (congrFun hargs j)
          subst input
          exact ⟨.inr output, .relabel i qs output hr, hout.symm⟩
      | epsilon q p =>
          simp [hr, SourceRule.applies] at hroot
  | context g args j next hchild =>
      obtain ⟨i, p, hp, hr⟩ := sourceRewrite_state_ordinary A (qs j) hchild
      subst next
      let ps := Function.update qs j p
      have hroot :
          (fun k => (MixedTerm.state (ps k) :
            MixedTerm A.signature A.stateCount)) =
          Function.update (fun k =>
            (MixedTerm.state (qs k) : MixedTerm A.signature A.stateCount))
            j (.state p) := by
        funext k
        by_cases hk : k = j
        · subst k; simp [ps]
        · simp [ps, hk]
      refine ⟨.inr ps, ?_, ?_⟩
      · exact .coordinate i qs j (qs j) p rfl hr
      · simp [OrdinaryRootConfig.decode, ps, hroot]

theorem ordinaryRootConfig_ac_rigid (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (x : OrdinaryRootConfig A f)
    {y : MixedTerm A.signature A.stateCount}
    (h : SourceAC (OrdinaryRootConfig.decode A f x) y) :
    y = OrdinaryRootConfig.decode A f x := by
  cases x with
  | inl q =>
      exact h.state_rigid.1 q rfl
  | inr qs =>
      obtain ⟨ys, hy, hchild⟩ := h.nonAC_node_children f hf
        (fun i => .state (qs i)) rfl
      have heq : ys = (fun i => .state (qs i)) := by
        funext i
        exact (hchild i).state_rigid.1 (qs i) rfl
      simpa [OrdinaryRootConfig.decode, heq] using hy

theorem ordinaryRootConfig_decode_injective (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :
    Function.Injective (OrdinaryRootConfig.decode A f) := by
  intro x y h
  cases x with
  | inl q =>
      cases y with
      | inl p =>
          have hqp : q = p := MixedTerm.state.inj h
          simp [hqp]
      | inr ps => cases h
  | inr qs =>
      cases y with
      | inl p => cases h
      | inr ps =>
          have hargs := node_args_eq f _ _ h
          have hqs : qs = ps := by
            funext j
            exact MixedTerm.state.inj (congrFun hargs j)
          simp [hqs]

theorem sourceRewrite_ready_ordinary (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (x : OrdinaryRootConfig A f)
    {out : MixedTerm A.signature A.stateCount}
    (h : SourceRewrite A (OrdinaryRootConfig.decode A f x) out) :
    ∃ y : OrdinaryRootConfig A f,
      OrdinaryRootStep A f x y ∧ OrdinaryRootConfig.decode A f y = out := by
  cases x with
  | inl q =>
      obtain ⟨i, p, hp, hr⟩ := sourceRewrite_state_ordinary A q h
      exact ⟨.inl p, .epsilon i q p hr, hp.symm⟩
  | inr qs => exact sourceRewrite_node_ordinary A f qs h

theorem stepModuloAC_ready_ordinary (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (x y : OrdinaryRootConfig A f)
    (h : StepModuloAC A (OrdinaryRootConfig.decode A f x)
      (OrdinaryRootConfig.decode A f y)) :
    OrdinaryRootStep A f x y := by
  obtain ⟨u, v, hpre, hrewrite, hpost⟩ := h
  have hu : u = OrdinaryRootConfig.decode A f x :=
    ordinaryRootConfig_ac_rigid A f hf x hpre
  subst u
  obtain ⟨z, hstep, hz⟩ := sourceRewrite_ready_ordinary A f x hrewrite
  have hy : OrdinaryRootConfig.decode A f y =
      OrdinaryRootConfig.decode A f z := by
    rw [← hz] at hpost
    exact ordinaryRootConfig_ac_rigid A f hf z hpost
  have hzy : z = y := (ordinaryRootConfig_decode_injective A f) hy.symm
  simpa [hzy] using hstep

theorem stepModuloAC_ready_closed (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (x : OrdinaryRootConfig A f)
    {out : MixedTerm A.signature A.stateCount}
    (h : StepModuloAC A (OrdinaryRootConfig.decode A f x) out) :
    ∃ y : OrdinaryRootConfig A f,
      OrdinaryRootStep A f x y ∧
      OrdinaryRootConfig.decode A f y = out := by
  obtain ⟨u, v, hpre, hrewrite, hpost⟩ := h
  have hu : u = OrdinaryRootConfig.decode A f x :=
    ordinaryRootConfig_ac_rigid A f hf x hpre
  subst u
  obtain ⟨y, hstep, hy⟩ := sourceRewrite_ready_ordinary A f x hrewrite
  have hout : out = OrdinaryRootConfig.decode A f y := by
    rw [← hy] at hpost
    exact ordinaryRootConfig_ac_rigid A f hf y hpost
  exact ⟨y, hstep, hout.symm⟩

theorem sourceReach_ready_ordinary (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (x : OrdinaryRootConfig A f)
    {out : MixedTerm A.signature A.stateCount}
    (h : Reach (StepModuloAC A)
      (OrdinaryRootConfig.decode A f x) out) :
    ∃ y : OrdinaryRootConfig A f,
      Reach (OrdinaryRootStep A f) x y ∧
      OrdinaryRootConfig.decode A f y = out := by
  induction h with
  | refl => exact ⟨x, .refl _, rfl⟩
  | tail hprev hstep ih =>
      obtain ⟨mid, hmid, heq⟩ := ih
      obtain ⟨fin, hfin, hfinEq⟩ :=
        stepModuloAC_ready_closed A f hf mid (by simpa [heq] using hstep)
      exact ⟨fin, .tail hmid hfin, hfinEq⟩

theorem ordinaryRootStep_iff_sourceStep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (x y : OrdinaryRootConfig A f) :
    OrdinaryRootStep A f x y ↔
      StepModuloAC A (OrdinaryRootConfig.decode A f x)
        (OrdinaryRootConfig.decode A f y) := by
  constructor
  · exact OrdinaryRootStep.stepModuloAC A f
  · exact stepModuloAC_ready_ordinary A f hf x y

theorem ordinaryRootReach_iff_sourceReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (x y : OrdinaryRootConfig A f) :
    Reach (OrdinaryRootStep A f) x y ↔
      Reach (StepModuloAC A)
        (OrdinaryRootConfig.decode A f x)
        (OrdinaryRootConfig.decode A f y) := by
  constructor
  · exact ordinaryRootReach_sourceReach A f
  · intro h
    obtain ⟨z, hz, heq⟩ := sourceReach_ready_ordinary A f hf x h
    have hzy : z = y := (ordinaryRootConfig_decode_injective A f) heq
    simpa [hzy] using hz

theorem ordinary_children_completion (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (qs : Fin (A.signature.arity f) → Fin A.stateCount)
    (h : ∀ i, Reach (StepModuloAC A) (args i) (.state (qs i))) :
    Reach (StepModuloAC A) (.node f args)
      (.node f (fun i => .state (qs i))) := by
  let hybrid (S : Finset (Fin (A.signature.arity f))) :
      Fin (A.signature.arity f) → MixedTerm A.signature A.stateCount :=
    fun i => if i ∈ S then .state (qs i) else args i
  have hreach (S : Finset (Fin (A.signature.arity f))) :
      Reach (StepModuloAC A) (.node f args) (.node f (hybrid S)) := by
    induction S using Finset.induction_on with
    | empty => simpa [hybrid] using
        (Reach.refl (.node f args) : Reach (StepModuloAC A) _ _)
    | @insert i S hi ih =>
        have hstep : Reach (StepModuloAC A)
            (.node f (hybrid S))
            (.node f (Function.update (hybrid S) i (.state (qs i)))) := by
          apply SourceOut.context_lift A f (hybrid S) i (.state (qs i))
          simpa [hybrid, hi] using h i
        have heq : Function.update (hybrid S) i (.state (qs i)) =
            hybrid (insert i S) := by
          funext j
          by_cases hji : j = i
          · subst j; simp [hybrid]
          · simp [hybrid, hji]
        exact Reach.trans ih (by simpa [heq] using hstep)
  simpa [hybrid] using hreach Finset.univ

#print axioms SourceAC.nonAC_node_children
#print axioms sourceRewrite_node_ordinary
#print axioms ordinaryRootConfig_ac_rigid
#print axioms ordinaryRootConfig_decode_injective
#print axioms ordinaryRootStep_iff_sourceStep
#print axioms sourceReach_ready_ordinary
#print axioms ordinaryRootReach_iff_sourceReach
#print axioms ordinary_children_completion

end RTA101
