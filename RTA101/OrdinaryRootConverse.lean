import RTA101.OrdinaryRootSourceOut
import RTA101.SourceOutProfile

/-! Source-event invariant for the converse of ordinary-root evaluation.
Before the first root rule, each ordered child evolves independently. Once a
root rule fires, the configuration is in the finite ready-root graph. -/

namespace RTA101

private theorem ordinary_node_args_eq {S : SourceSignature} {n : Nat}
    (f : Fin S.symbolCount)
    (a b : Fin (S.arity f) → MixedTerm S n)
    (h : MixedTerm.node f a = MixedTerm.node f b) : a = b := by
  injection h

def OrdinaryFrontier (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (x : MixedTerm A.signature A.stateCount) : Prop :=
  ∃ args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount,
    x = .node f args ∧
    ∀ i, Reach (SourceEvent A) (original i) (args i)

def OrdinaryReadyRep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (x : MixedTerm A.signature A.stateCount) : Prop :=
  ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
    (∀ i, Reach (SourceEvent A) (original i) (.state (qs i))) ∧
    ∃ y : OrdinaryRootConfig A f,
      Reach (OrdinaryRootStep A f) (.inr qs) y ∧
      OrdinaryRootConfig.decode A f y = x

def OrdinarySourceRep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (x : MixedTerm A.signature A.stateCount) : Prop :=
  OrdinaryFrontier A f original x ∨ OrdinaryReadyRep A f original x

theorem ordinarySourceRep_initial (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount) :
    OrdinarySourceRep A f original (.node f original) :=
  Or.inl ⟨original, rfl, fun _ => .refl _⟩

theorem ordinaryFrontier_sourceAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    {x y : MixedTerm A.signature A.stateCount}
    (hfront : OrdinaryFrontier A f original x)
    (hxy : SourceAC x y) :
    OrdinaryFrontier A f original y := by
  obtain ⟨args, hx, hchildren⟩ := hfront
  subst x
  obtain ⟨next, hy, hchildAC⟩ :=
    hxy.nonAC_node_children f hf args rfl
  refine ⟨next, hy, ?_⟩
  intro i
  exact .tail (hchildren i) (Or.inl (hchildAC i))

theorem ordinaryReadyRep_sourceAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    {x y : MixedTerm A.signature A.stateCount}
    (hready : OrdinaryReadyRep A f original x)
    (hxy : SourceAC x y) :
    OrdinaryReadyRep A f original y := by
  obtain ⟨qs, hchildren, cfg, hgraph, hcfg⟩ := hready
  subst x
  have hy : y = OrdinaryRootConfig.decode A f cfg :=
    ordinaryRootConfig_ac_rigid A f hf cfg hxy
  exact ⟨qs, hchildren, cfg, hgraph, hy.symm⟩

theorem ordinaryRootRule_ready_input (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (i : Fin A.ruleCount)
    {out : MixedTerm A.signature A.stateCount}
    (h : (A.rules i).applies (.node f args) out) :
    ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
      args = (fun j => .state (qs j)) ∧
      ∃ y : OrdinaryRootConfig A f,
        OrdinaryRootStep A f (.inr qs) y ∧
        OrdinaryRootConfig.decode A f y = out := by
  cases hr : A.rules i with
  | collapse g input p =>
      rw [hr] at h
      obtain ⟨hin, hout⟩ := h
      have hfg : f = g := by
        have hroot := congrArg rootSymbol hin
        simpa [rootSymbol] using hroot
      subst g
      have hargs := ordinary_node_args_eq f _ _ hin
      refine ⟨input, hargs, ?_⟩
      have hroot : (A.rules i).applies
          (.node f (fun j => .state (input j))) out := by
        rw [hr]
        exact ⟨rfl, hout⟩
      exact sourceRewrite_node_ordinary A f input (.root i hroot)
  | relabel g input output =>
      rw [hr] at h
      obtain ⟨hin, hout⟩ := h
      have hfg : f = g := by
        have hroot := congrArg rootSymbol hin
        simpa [rootSymbol] using hroot
      subst g
      have hargs := ordinary_node_args_eq f _ _ hin
      refine ⟨input, hargs, ?_⟩
      have hroot : (A.rules i).applies
          (.node f (fun j => .state (input j))) out := by
        rw [hr]
        exact ⟨rfl, hout⟩
      exact sourceRewrite_node_ordinary A f input (.root i hroot)
  | epsilon q p =>
      simp [hr, SourceRule.applies] at h

theorem ordinaryFrontier_sourceRewrite (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    {x y : MixedTerm A.signature A.stateCount}
    (hfront : OrdinaryFrontier A f original x)
    (hxy : SourceRewrite A x y) :
    OrdinarySourceRep A f original y := by
  obtain ⟨args, hx, hchildren⟩ := hfront
  subst x
  rcases sourceRewrite_node_cases A f args hxy with
    ⟨i, hroot⟩ | ⟨j, next, hchild, hy⟩
  · obtain ⟨qs, hargs, cfg, hstep, hdecode⟩ :=
      ordinaryRootRule_ready_input A f args i hroot
    subst args
    exact Or.inr ⟨qs, hchildren, cfg, .single hstep, hdecode⟩
  · subst y
    refine Or.inl ⟨Function.update args j next, rfl, ?_⟩
    intro k
    by_cases hkj : k = j
    · subst k
      simpa using Reach.tail (hchildren j)
        (Or.inr (sourceRewrite_to_stepModuloAC A hchild))
    · simpa [hkj] using hchildren k

theorem ordinarySourceRep_sourceAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    {x y : MixedTerm A.signature A.stateCount}
    (hrep : OrdinarySourceRep A f original x)
    (hxy : SourceAC x y) : OrdinarySourceRep A f original y := by
  rcases hrep with hfront | hready
  · exact Or.inl (ordinaryFrontier_sourceAC A f hf original hfront hxy)
  · exact Or.inr (ordinaryReadyRep_sourceAC A f hf original hready hxy)

theorem ordinaryReadyRep_stepModuloAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    {x y : MixedTerm A.signature A.stateCount}
    (hready : OrdinaryReadyRep A f original x)
    (hxy : StepModuloAC A x y) : OrdinaryReadyRep A f original y := by
  obtain ⟨qs, hchildren, cfg, hgraph, hcfg⟩ := hready
  subst x
  obtain ⟨cfg', hstep, hnext⟩ :=
    stepModuloAC_ready_closed A f hf cfg hxy
  exact ⟨qs, hchildren, cfg', .tail hgraph hstep, hnext⟩

theorem ordinaryFrontier_stepModuloAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    {x y : MixedTerm A.signature A.stateCount}
    (hfront : OrdinaryFrontier A f original x)
    (hxy : StepModuloAC A x y) : OrdinarySourceRep A f original y := by
  obtain ⟨u, v, hpre, hraw, hpost⟩ := hxy
  have hpreRep : OrdinaryFrontier A f original u :=
    ordinaryFrontier_sourceAC A f hf original hfront hpre
  have hrawRep : OrdinarySourceRep A f original v :=
    ordinaryFrontier_sourceRewrite A f original hpreRep hraw
  exact ordinarySourceRep_sourceAC A f hf original hrawRep hpost

theorem ordinarySourceRep_sourceEvent (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    {x y : MixedTerm A.signature A.stateCount}
    (hrep : OrdinarySourceRep A f original x)
    (hxy : SourceEvent A x y) : OrdinarySourceRep A f original y := by
  rcases hxy with hac | hstep
  · exact ordinarySourceRep_sourceAC A f hf original hrep hac
  · rcases hrep with hfront | hready
    · exact ordinaryFrontier_stepModuloAC A f hf original hfront hstep
    · exact Or.inr (ordinaryReadyRep_stepModuloAC A f hf original hready hstep)

theorem ordinarySourceRep_sourceReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (original : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    {out : MixedTerm A.signature A.stateCount}
    (h : Reach (StepModuloAC A) (.node f original) out) :
    OrdinarySourceRep A f original out := by
  induction h with
  | refl => exact ordinarySourceRep_initial A f original
  | tail hprev hstep ih =>
      exact ordinarySourceRep_sourceEvent A f hf original ih (Or.inr hstep)

theorem ordinary_root_sourceOut_graph (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (children : Fin (A.signature.arity f) → GroundTerm A.signature)
    (q : Fin A.stateCount)
    (h : SourceOut A (.node f children) q) :
    ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
      (∀ i, SourceOut A (children i) (qs i)) ∧
      Reach (OrdinaryRootStep A f) (.inr qs) (.inl q) := by
  have hrep := ordinarySourceRep_sourceReach A f hf
    (fun i => (children i).toMixed) h
  rcases hrep with ⟨args, heq, _⟩ |
    ⟨qs, hchildren, cfg, hgraph, hcfg⟩
  · cases heq
  · cases cfg with
    | inl p =>
        have hp : p = q := MixedTerm.state.inj hcfg
        subst p
        refine ⟨qs, ?_, hgraph⟩
        intro i
        exact sourceEventReach_to_state A (qs i) (hchildren i)
    | inr ps => cases hcfg

theorem ordinary_root_sourceOut_le_D (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (children : Fin (A.signature.arity f) → GroundTerm A.signature)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (hB : ∀ i p, SourceOut A (children i) p → p ∈ B i)
    (q : Fin A.stateCount)
    (h : SourceOut A (.node f children) q) :
    OrdinaryRootD A f B q := by
  obtain ⟨qs, hqs, hgraph⟩ :=
    ordinary_root_sourceOut_graph A f hf children q h
  exact ⟨qs, fun i => hB i (qs i) (hqs i), hgraph⟩

theorem ordinary_root_sourceOut_iff_D (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (children : Fin (A.signature.arity f) → GroundTerm A.signature)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (hB : ∀ i p, p ∈ B i ↔ SourceOut A (children i) p)
    (q : Fin A.stateCount) :
    SourceOut A (.node f children) q ↔ OrdinaryRootD A f B q := by
  constructor
  · exact ordinary_root_sourceOut_le_D A f hf children B
      (fun i p hp => (hB i p).2 hp) q
  · exact ordinary_root_D_sound_sourceOut A f children B q
      (fun i p hp => (hB i p).1 hp)

#print axioms ordinaryFrontier_sourceAC
#print axioms ordinaryReadyRep_sourceAC
#print axioms ordinaryRootRule_ready_input
#print axioms ordinaryFrontier_sourceRewrite
#print axioms ordinarySourceRep_sourceEvent
#print axioms ordinary_root_sourceOut_graph
#print axioms ordinary_root_sourceOut_le_D
#print axioms ordinary_root_sourceOut_iff_D

end RTA101
