import RTA101.SourceACFactor

/-! Original modulo-AC source steps simulated by occurrence-labeled clusters. -/

namespace RTA101

theorem leafwise_sourceRewrite_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {t : ACTree (TrackedToken A f)}
    {x y : MixedTerm A.signature A.stateCount}
    (hrep : LeafwiseAC A f hf t x)
    (hrew : SourceRewrite A x y) :
    ∃ t' : ACTree (TrackedToken A f),
      Reach (TrackedTreeStep A f hf) t t' ∧
      LeafwiseAC A f hf t' y := by
  induction hrep generalizing y with
  | atom atom hac =>
      let hs : StepModuloAC A atom.current y :=
        ⟨_, _, hac, hrew, .refl _⟩
      exact ⟨.leaf (.inl (atom.advance A f y hs)),
        Reach.single (.internal atom y hs), .atom _ (.refl _)⟩
  | state q =>
      obtain ⟨p, hp, hstep⟩ := sourceRewrite_state_tracked A f hf q hrew
      subst y
      exact ⟨.leaf (.inr p), Reach.single hstep, .state p⟩
  | @node l r u v hl hr ihl ihr =>
      have hcases := sourceRewrite_binary_cases A f
        (A.signature.ac_binary f hf) u v y hrew
      rcases hcases with ⟨i, hroot⟩ |
        ⟨leftOut, hleft, hout⟩ | ⟨rightOut, hright, hout⟩
      · obtain ⟨q, s, hq, hs⟩ := source_f_root_has_state_children A f hf u v i hroot
        have hdl : decodeTracked f (A.signature.ac_binary f hf) l = .state q := by
          exact (hl.sourceAC A f hf).state_rigid.2 q hq
        have hdr : decodeTracked f (A.signature.ac_binary f hf) r = .state s := by
          exact (hr.sourceAC A f hf).state_rigid.2 s hs
        obtain ⟨u, hu, hdecode⟩ := source_f_root_rewrite_tracked_general
          A f hf l r i (by simpa [decodeTracked, hdl, hdr, hq, hs] using hroot)
        subst y
        exact ⟨u, hu, LeafwiseAC.decode A f hf u⟩
      · obtain ⟨l', hll', hleaf⟩ := ihl hleft
        subst y
        exact ⟨.node l' r, trackedReach_left A f hf r hll',
          .node hleaf hr⟩
      · obtain ⟨r', hrr', hleaf⟩ := ihr hright
        subst y
        exact ⟨.node l r', trackedReach_right A f hf l hrr',
          .node hl hleaf⟩

theorem trackedRep_sourceRewrite (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f))
    {x y : MixedTerm A.signature A.stateCount}
    (hrep : TrackedRep A f hf t x)
    (hrew : SourceRewrite A x y) :
    ∃ t' : ACTree (TrackedToken A f),
      Reach (TrackedTreeStep A f hf) t t' ∧
      TrackedRep A f hf t' y := by
  obtain ⟨u, htree, hleaf⟩ := hrep
  obtain ⟨v, hreach, hv⟩ :=
    leafwise_sourceRewrite_tracked A f hf hleaf hrew
  exact ⟨v, Reach.trans (Reach.single (.ac htree)) hreach,
    ⟨v, .refl _, hv⟩⟩

theorem trackedRep_stepModuloAC (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f))
    {x y : MixedTerm A.signature A.stateCount}
    (hrep : TrackedRep A f hf t x)
    (hstep : StepModuloAC A x y) :
    ∃ t' : ACTree (TrackedToken A f),
      Reach (TrackedTreeStep A f hf) t t' ∧
      TrackedRep A f hf t' y := by
  obtain ⟨u, v, hpre, hrew, hpost⟩ := hstep
  have hpreRep := (trackedRep_sourceAC_iff A f hf hpre t).mp hrep
  obtain ⟨t', hreach, hmid⟩ :=
    trackedRep_sourceRewrite A f hf t hpreRep hrew
  exact ⟨t', hreach,
    (trackedRep_sourceAC_iff A f hf hpost t').mp hmid⟩

theorem sourceReach_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f))
    {y : MixedTerm A.signature A.stateCount}
    (h : Reach (StepModuloAC A)
      (decodeTracked f (A.signature.ac_binary f hf) t) y) :
    ∃ t' : ACTree (TrackedToken A f),
      Reach (TrackedTreeStep A f hf) t t' ∧
      TrackedRep A f hf t' y := by
  induction h with
  | refl => exact ⟨t, .refl _, TrackedRep.decode A f hf t⟩
  | tail hprev hstep ih =>
      obtain ⟨u, hu, hrep⟩ := ih
      obtain ⟨v, hv, hrep'⟩ :=
        trackedRep_stepModuloAC A f hf u hrep hstep
      exact ⟨v, Reach.trans hu hv, hrep'⟩

theorem sourceReach_to_profilePetriReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f))
    (q : Fin A.stateCount)
    (h : Reach (StepModuloAC A)
      (decodeTracked f (A.signature.ac_binary f hf) t) (.state q)) :
    Reach (ACPetriStep (finiteProfileRules A f hf))
      (countMarking (trackedProfileTree A f t).flatten)
      (countMarking ({Sum.inr q} : Multiset
        (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))) := by
  obtain ⟨u, hreach, hrep⟩ := sourceReach_tracked A f hf t h
  have hfinal := hrep.final_state_normalize A f hf u q
  have htotal := Reach.trans hreach hfinal
  simpa [trackedProfileTree, ACTree.flatten, trackedProfileToken]
    using trackedReach_to_profilePetriReach A f hf htotal

#print axioms leafwise_sourceRewrite_tracked
#print axioms trackedRep_stepModuloAC
#print axioms sourceReach_tracked
#print axioms sourceReach_to_profilePetriReach

end RTA101
