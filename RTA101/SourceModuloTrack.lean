import RTA101.SourceRewriteTrack

/-! A source term may rearrange a maximal f-cluster while changing the
AC presentation inside each opaque atom. The relation below retains actual
atom occurrences and their fixed output-profile tags. -/

namespace RTA101

inductive LeafwiseAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true) :
    ACTree (TrackedToken A f) →
      MixedTerm A.signature A.stateCount → Prop
  | atom (a : TrackedAtom A f) {u}
      (h : SourceAC a.current u) : LeafwiseAC A f hf (.leaf (.inl a)) u
  | state (q : Fin A.stateCount) :
      LeafwiseAC A f hf (.leaf (.inr q)) (.state q)
  | node {l r : ACTree (TrackedToken A f)}
      {u v : MixedTerm A.signature A.stateCount} :
      LeafwiseAC A f hf l u → LeafwiseAC A f hf r v →
      LeafwiseAC A f hf (.node l r)
        (binaryNode f (A.signature.ac_binary f hf) u v)

theorem LeafwiseAC.sourceAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {t : ACTree (TrackedToken A f)}
    {u : MixedTerm A.signature A.stateCount}
    (h : LeafwiseAC A f hf t u) :
    SourceAC (decodeTracked f (A.signature.ac_binary f hf) t) u := by
  induction h with
  | atom a h => simpa [decodeTracked] using h
  | state q => exact .refl _
  | node hl hr ihl ihr =>
      exact (binaryNode_left_context f (A.signature.ac_binary f hf) _ ihl).trans
        (binaryNode_right_context f (A.signature.ac_binary f hf) _ ihr)

theorem LeafwiseAC.decode (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f)) :
    LeafwiseAC A f hf t
      (decodeTracked f (A.signature.ac_binary f hf) t) := by
  induction t with
  | leaf z =>
      cases z with
      | inl a => exact .atom a (.refl _)
      | inr q => exact .state q
  | node l r ihl ihr => exact .node ihl ihr

def TrackedRep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f))
    (u : MixedTerm A.signature A.stateCount) : Prop :=
  ∃ t', ACEquiv t t' ∧ LeafwiseAC A f hf t' u

theorem TrackedRep.decode (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f)) :
    TrackedRep A f hf t
      (decodeTracked f (A.signature.ac_binary f hf) t) :=
  ⟨t, .refl _, LeafwiseAC.decode A f hf t⟩

theorem TrackedRep.sourceAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {t : ACTree (TrackedToken A f)}
    {u : MixedTerm A.signature A.stateCount}
    (h : TrackedRep A f hf t u) :
    SourceAC (decodeTracked f (A.signature.ac_binary f hf) t) u := by
  obtain ⟨t', htree, hleaf⟩ := h
  exact (decodeTracked_ACEquiv A f hf htree).trans
    (hleaf.sourceAC A f hf)

theorem TrackedRep.regroup (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {t t' : ACTree (TrackedToken A f)}
    {u : MixedTerm A.signature A.stateCount}
    (h : TrackedRep A f hf t u)
    (ht : ACEquiv t' t) : TrackedRep A f hf t' u := by
  obtain ⟨v, htv, hvu⟩ := h
  exact ⟨v, ht.trans htv, hvu⟩

theorem TrackedRep.atom_ac (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (a : TrackedAtom A f)
    {u : MixedTerm A.signature A.stateCount}
    (h : SourceAC a.current u) :
    TrackedRep A f hf (.leaf (.inl a)) u :=
  ⟨.leaf (.inl a), .refl _, .atom a h⟩

theorem TrackedRep.f_comm (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {l r : ACTree (TrackedToken A f)}
    {u v : MixedTerm A.signature A.stateCount}
    (hl : LeafwiseAC A f hf l u)
    (hr : LeafwiseAC A f hf r v) :
    TrackedRep A f hf (.node l r)
      (binaryNode f (A.signature.ac_binary f hf) v u) :=
  ⟨.node r l, .step (.comm l r), .node hr hl⟩

theorem TrackedRep.f_assoc (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {a b c : ACTree (TrackedToken A f)}
    {u v w : MixedTerm A.signature A.stateCount}
    (ha : LeafwiseAC A f hf a u)
    (hb : LeafwiseAC A f hf b v)
    (hc : LeafwiseAC A f hf c w) :
    TrackedRep A f hf (.node (.node a b) c)
      (binaryNode f (A.signature.ac_binary f hf) u
        (binaryNode f (A.signature.ac_binary f hf) v w)) :=
  ⟨.node a (.node b c), .step (.assoc a b c), .node ha (.node hb hc)⟩

theorem TrackedRep.final_state_normalize (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f))
    (q : Fin A.stateCount)
    (h : TrackedRep A f hf t (.state q)) :
    Reach (TrackedTreeStep A f hf) t (.leaf (.inr q)) := by
  obtain ⟨u, htree, hleaf⟩ := h
  have hfirst : Reach (TrackedTreeStep A f hf) t u :=
    .single (.ac htree)
  cases hleaf with
  | atom a hac =>
      have ha : a.current = .state q := hac.state_rigid.2 q rfl
      exact Reach.trans hfirst (.single (.complete a q ha))
  | state => exact hfirst

#print axioms LeafwiseAC.sourceAC
#print axioms TrackedRep.sourceAC
#print axioms TrackedRep.regroup
#print axioms TrackedRep.f_comm
#print axioms TrackedRep.f_assoc
#print axioms TrackedRep.final_state_normalize

end RTA101
