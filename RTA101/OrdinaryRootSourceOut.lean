import RTA101.OrdinaryRootExact

/-! The original SourceOut semantics, not an abstract surrogate, supplies the
child-state choices used by the finite ordinary-root graph. -/

namespace RTA101

def OrdinaryRootD (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (q : Fin A.stateCount) : Prop :=
  ∃ qs : Fin (A.signature.arity f) → Fin A.stateCount,
    (∀ i, qs i ∈ B i) ∧
    Reach (OrdinaryRootStep A f) (.inr qs) (.inl q)

theorem sourceRewrite_node_cases (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    {out : MixedTerm A.signature A.stateCount}
    (h : SourceRewrite A (.node f args) out) :
    (∃ i, (A.rules i).applies (.node f args) out) ∨
      ∃ (j : Fin (A.signature.arity f))
        (next : MixedTerm A.signature A.stateCount),
        SourceRewrite A (args j) next ∧
        out = .node f (Function.update args j next) := by
  cases h with
  | root i hroot => exact Or.inl ⟨i, hroot⟩
  | context g as j next hchild =>
      exact Or.inr ⟨j, next, hchild, rfl⟩

theorem ordinary_root_graph_sound_sourceOut (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (children : Fin (A.signature.arity f) → GroundTerm A.signature)
    (qs : Fin (A.signature.arity f) → Fin A.stateCount)
    (q : Fin A.stateCount)
    (hchildren : ∀ i, SourceOut A (children i) (qs i))
    (hroot : Reach (OrdinaryRootStep A f) (.inr qs) (.inl q)) :
    SourceOut A (.node f children) q := by
  unfold SourceOut at hchildren ⊢
  have hready : Reach (StepModuloAC A)
      (.node f (fun i => (children i).toMixed))
      (.node f (fun i => .state (qs i))) :=
    ordinary_children_completion A f (fun i => (children i).toMixed)
      qs hchildren
  have hfinish := ordinaryRootReach_sourceReach A f hroot
  exact Reach.trans hready hfinish

theorem ordinary_root_D_sound_sourceOut (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (children : Fin (A.signature.arity f) → GroundTerm A.signature)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (q : Fin A.stateCount)
    (hchild : ∀ i, ∀ p ∈ B i, SourceOut A (children i) p)
    (hD : OrdinaryRootD A f B q) :
    SourceOut A (.node f children) q := by
  obtain ⟨qs, hqs, hreach⟩ := hD
  exact ordinary_root_graph_sound_sourceOut A f children qs q
    (fun i => hchild i (qs i) (hqs i)) hreach

#print axioms ordinary_root_graph_sound_sourceOut
#print axioms ordinary_root_D_sound_sourceOut
#print axioms sourceRewrite_node_cases

end RTA101
