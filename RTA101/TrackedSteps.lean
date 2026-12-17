import RTA101.TrackedCluster

/-! Local stuttering and completion events for occurrence-labeled AC atoms. -/

namespace RTA101

noncomputable def trackedProfileMultiset (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (m : Multiset (TrackedToken A f)) :
    Multiset (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount) :=
  m.map (trackedProfileToken A f)

theorem tracked_internal_source_step (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (atom : TrackedAtom A f)
    (next : MixedTerm A.signature A.stateCount)
    (h : StepModuloAC A atom.current next) :
    StepModuloAC A
      (decodeTracked f hbin (.leaf (.inl atom)))
      (decodeTracked f hbin (.leaf (.inl (atom.advance A f next h)))) := by
  simpa [decodeTracked, TrackedAtom.advance] using h

theorem tracked_internal_profile_stutter (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atom : TrackedAtom A f)
    (next : MixedTerm A.signature A.stateCount)
    (h : StepModuloAC A atom.current next)
    (rest : Multiset (TrackedToken A f)) :
    trackedProfileMultiset A f (Sum.inl atom ::ₘ rest) =
      trackedProfileMultiset A f
        (Sum.inl (atom.advance A f next h) ::ₘ rest) := by
  simp [trackedProfileMultiset, advance_preserves_tag]

theorem tracked_completion_source_eq (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (atom : TrackedAtom A f) (q : Fin A.stateCount)
    (h : atom.current = .state q) :
    decodeTracked f hbin (.leaf (.inl atom)) =
      decodeTracked f hbin (.leaf (.inr q)) := by
  simpa [decodeTracked] using h

theorem tracked_completion_profile_step (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (atom : TrackedAtom A f) (q : Fin A.stateCount)
    (h : atom.current = .state q)
    (rest : Multiset (TrackedToken A f)) :
    ACMultisetStep (finiteProfileRules A f hf)
      (trackedProfileMultiset A f (Sum.inl atom ::ₘ rest))
      (trackedProfileMultiset A f (Sum.inr q ::ₘ rest)) := by
  have hbase : ACMultisetStep (finiteProfileRules A f hf)
      {Sum.inl (profileTag A f atom.origin)} {Sum.inr q} :=
    .atom (profileTag A f atom.origin) q
      (atom.completed_tag_transition A f hf q h)
  simpa [trackedProfileMultiset, trackedProfileToken] using
    (ACMultisetStep.add (rest.map (trackedProfileToken A f)) hbase)

#print axioms tracked_internal_profile_stutter
#print axioms tracked_completion_profile_step

end RTA101
