import RTA101.SourceACProfile

/-! Exact source rewrites inside one occurrence-labeled opaque atom. -/

namespace RTA101

theorem sourceRewrite_to_stepModuloAC (A : SourceAutomaton)
    {x y : MixedTerm A.signature A.stateCount}
    (h : SourceRewrite A x y) : StepModuloAC A x y :=
  ⟨x, y, .refl _, h, .refl _⟩

theorem sourceRewrite_atom_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (atom : TrackedAtom A f)
    (next : MixedTerm A.signature A.stateCount)
    (h : SourceRewrite A atom.current next) :
    TrackedTreeStep A f hf (.leaf (.inl atom))
      (.leaf (.inl (atom.advance A f next
        (sourceRewrite_to_stepModuloAC A h)))) :=
  .internal atom next (sourceRewrite_to_stepModuloAC A h)

theorem sourceRewrite_atom_to_state_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (atom : TrackedAtom A f)
    (q : Fin A.stateCount)
    (h : SourceRewrite A atom.current (.state q)) :
    Reach (TrackedTreeStep A f hf) (.leaf (.inl atom))
      (.leaf (.inr q)) := by
  let hs := sourceRewrite_to_stepModuloAC A h
  have h₁ : TrackedTreeStep A f hf (.leaf (.inl atom))
      (.leaf (.inl (atom.advance A f (.state q) hs))) :=
    .internal atom (.state q) hs
  have h₂ : TrackedTreeStep A f hf
      (.leaf (.inl (atom.advance A f (.state q) hs)))
      (.leaf (.inr q)) :=
    .complete (atom.advance A f (.state q) hs) q rfl
  exact .tail (.single h₁) h₂

theorem sourceRewrite_state_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (q : Fin A.stateCount)
    {y : MixedTerm A.signature A.stateCount}
    (h : SourceRewrite A (.state q) y) :
    ∃ p : Fin A.stateCount,
      y = .state p ∧
      TrackedTreeStep A f hf (.leaf (.inr q)) (.leaf (.inr p)) := by
  cases h with
  | root i hroot => exact source_state_root_tracked A f hf q i hroot

theorem decodeTracked_state_normalize (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (x : ACTree (TrackedToken A f))
    (q : Fin A.stateCount)
    (h : decodeTracked f (A.signature.ac_binary f hf) x = .state q) :
    Reach (TrackedTreeStep A f hf) x (.leaf (.inr q)) := by
  cases x with
  | leaf z =>
      cases z with
      | inl atom =>
          have ha : atom.current = .state q := by simpa [decodeTracked] using h
          exact .single (.complete atom q ha)
      | inr p =>
          have hp : p = q := by simpa [decodeTracked] using h
          subst p
          exact .refl _
  | node l r =>
      simp [decodeTracked, binaryNode] at h

theorem trackedReach_left (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {x y : ACTree (TrackedToken A f)}
    (z : ACTree (TrackedToken A f))
    (h : Reach (TrackedTreeStep A f hf) x y) :
    Reach (TrackedTreeStep A f hf) (.node x z) (.node y z) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih => exact .tail ih (.left z hstep)

theorem trackedReach_right (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (x : ACTree (TrackedToken A f))
    {y z : ACTree (TrackedToken A f)}
    (h : Reach (TrackedTreeStep A f hf) y z) :
    Reach (TrackedTreeStep A f hf) (.node x y) (.node x z) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih => exact .tail ih (.right x hstep)

private theorem binaryNode_state_children (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (x y : MixedTerm A.signature A.stateCount)
    (input : Fin (A.signature.arity f) → Fin A.stateCount)
    (h : binaryNode f hbin x y =
      .node f (fun i => .state (input i))) :
    x = .state (input (Fin.cast hbin.symm 0)) ∧
      y = .state (input (Fin.cast hbin.symm 1)) := by
  unfold binaryNode at h
  injection h with hfg hargs
  constructor
  · have hzero := congrFun hargs (Fin.cast hbin.symm 0)
    simpa using hzero
  · have hone := congrFun hargs (Fin.cast hbin.symm 1)
    simpa using hone

theorem source_f_root_has_state_children (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (x y : MixedTerm A.signature A.stateCount)
    (i : Fin A.ruleCount)
    {out : MixedTerm A.signature A.stateCount}
    (h : (A.rules i).applies
      (binaryNode f (A.signature.ac_binary f hf) x y) out) :
    ∃ q s : Fin A.stateCount, x = .state q ∧ y = .state s := by
  cases hr : A.rules i with
  | collapse g input z =>
      rw [hr] at h
      obtain ⟨hin, _⟩ := h
      have hgf : g = f := by
        have hs := congrArg rootSymbol hin
        have hfg : f = g := by simpa [rootSymbol, binaryNode] using hs
        exact hfg.symm
      subst g
      obtain ⟨hx, hy⟩ := binaryNode_state_children A f
        (A.signature.ac_binary f hf) x y input hin
      exact ⟨_, _, hx, hy⟩
  | relabel g input output =>
      rw [hr] at h
      obtain ⟨hin, _⟩ := h
      have hgf : g = f := by
        have hs := congrArg rootSymbol hin
        have hfg : f = g := by simpa [rootSymbol, binaryNode] using hs
        exact hfg.symm
      subst g
      obtain ⟨hx, hy⟩ := binaryNode_state_children A f
        (A.signature.ac_binary f hf) x y input hin
      exact ⟨_, _, hx, hy⟩
  | epsilon q p =>
      rw [hr] at h
      simp [SourceRule.applies, binaryNode] at h

theorem source_f_root_rewrite_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (l r : ACTree (TrackedToken A f))
    (q s : Fin A.stateCount)
    (hl : decodeTracked f (A.signature.ac_binary f hf) l = .state q)
    (hr : decodeTracked f (A.signature.ac_binary f hf) r = .state s)
    (i : Fin A.ruleCount)
    {out : MixedTerm A.signature A.stateCount}
    (hroot : (A.rules i).applies
      (decodeTracked f (A.signature.ac_binary f hf) (.node l r)) out) :
    ∃ t : ACTree (TrackedToken A f),
      Reach (TrackedTreeStep A f hf) (.node l r) t ∧
      decodeTracked f (A.signature.ac_binary f hf) t = out := by
  have hleft := trackedReach_left A f hf r
    (decodeTracked_state_normalize A f hf l q hl)
  have hright := trackedReach_right A f hf (.leaf (.inr q))
    (decodeTracked_state_normalize A f hf r s hr)
  have hready : Reach (TrackedTreeStep A f hf) (.node l r)
      (.node (.leaf (.inr q)) (.leaf (.inr s))) :=
    Reach.trans hleft hright
  have hlocal : (A.rules i).applies
      (binaryNode f (A.signature.ac_binary f hf) (.state q) (.state s)) out := by
    simpa [decodeTracked, hl, hr] using hroot
  rcases source_f_root_tracked A f hf q s i hlocal with
    ⟨z, hz, hstep⟩ | ⟨p, t, hz, hstep⟩
  · refine ⟨.leaf (.inr z), .tail hready hstep, ?_⟩
    simpa [decodeTracked] using hz.symm
  · refine ⟨.node (.leaf (.inr p)) (.leaf (.inr t)),
      .tail hready hstep, ?_⟩
    simpa [decodeTracked] using hz.symm

theorem source_f_root_rewrite_tracked_general (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (l r : ACTree (TrackedToken A f))
    (i : Fin A.ruleCount)
    {out : MixedTerm A.signature A.stateCount}
    (hroot : (A.rules i).applies
      (decodeTracked f (A.signature.ac_binary f hf) (.node l r)) out) :
    ∃ t : ACTree (TrackedToken A f),
      Reach (TrackedTreeStep A f hf) (.node l r) t ∧
      decodeTracked f (A.signature.ac_binary f hf) t = out := by
  have hshape : (A.rules i).applies
      (binaryNode f (A.signature.ac_binary f hf)
        (decodeTracked f (A.signature.ac_binary f hf) l)
        (decodeTracked f (A.signature.ac_binary f hf) r)) out := by
    simpa [decodeTracked] using hroot
  obtain ⟨q, s, hq, hs⟩ := source_f_root_has_state_children A f hf
    (decodeTracked f (A.signature.ac_binary f hf) l)
    (decodeTracked f (A.signature.ac_binary f hf) r) i hshape
  exact source_f_root_rewrite_tracked A f hf l r q s hq hs i hroot

theorem sourceRewrite_binary_cases (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (x y out : MixedTerm A.signature A.stateCount)
    (h : SourceRewrite A (binaryNode f hbin x y) out) :
    (∃ i, (A.rules i).applies (binaryNode f hbin x y) out) ∨
    (∃ x', SourceRewrite A x x' ∧ out = binaryNode f hbin x' y) ∨
    (∃ y', SourceRewrite A y y' ∧ out = binaryNode f hbin x y') := by
  cases h with
  | root i hroot => exact Or.inl ⟨i, hroot⟩
  | context g args i z hchild =>
      by_cases hi : i.val = 0
      · refine Or.inr (Or.inl ⟨z, ?_, ?_⟩)
        · simpa [binaryNode, hi] using hchild
        · unfold binaryNode
          congr 1
          funext j
          by_cases hj : j.val = 0
          · have hji : j = i := Fin.ext (hj.trans hi.symm)
            subst j
            simp [Function.update, hi]

          · have hji : j ≠ i := by
              intro heq; subst j; exact hj hi
            simp [Function.update, hj, hji]
      · refine Or.inr (Or.inr ⟨z, ?_, ?_⟩)
        · have hi1 : i.val = 1 := by
            have hi2 : i.val < 2 := by simpa [hbin] using i.isLt
            omega
          simpa [binaryNode, hi] using hchild
        · unfold binaryNode
          congr 1
          funext j
          by_cases hj : j.val = 0
          · have hji : j ≠ i := by
              intro heq; subst j; exact hi hj
            simp [Function.update, hj, hji]
          · have hi1 : i.val = 1 := by
              have hi2 : i.val < 2 := by simpa [hbin] using i.isLt
              omega
            have hj1 : j.val = 1 := by
              have hj2 : j.val < 2 := by simpa [hbin] using j.isLt
              omega
            have hji : j = i := Fin.ext (hj1.trans hi1.symm)
            subst j
            simp [Function.update, hi]

theorem sourceRewrite_decode_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (x : ACTree (TrackedToken A f))
    {out : MixedTerm A.signature A.stateCount}
    (h : SourceRewrite A
      (decodeTracked f (A.signature.ac_binary f hf) x) out) :
    ∃ y : ACTree (TrackedToken A f),
      Reach (TrackedTreeStep A f hf) x y ∧
      decodeTracked f (A.signature.ac_binary f hf) y = out := by
  induction x generalizing out with
  | leaf z =>
      cases z with
      | inl atom =>
          let hs := sourceRewrite_to_stepModuloAC A (by simpa [decodeTracked] using h)
          refine ⟨.leaf (.inl (atom.advance A f out hs)),
            Reach.single (.internal atom out hs), ?_⟩
          rfl
      | inr q =>
          obtain ⟨p, hp, hstep⟩ := sourceRewrite_state_tracked A f hf q
            (by simpa [decodeTracked] using h)
          exact ⟨.leaf (.inr p), Reach.single hstep,
            by simpa [decodeTracked] using hp.symm⟩
  | node l r ihl ihr =>
      have hcases := sourceRewrite_binary_cases A f
        (A.signature.ac_binary f hf)
        (decodeTracked f (A.signature.ac_binary f hf) l)
        (decodeTracked f (A.signature.ac_binary f hf) r) out
        (by simpa [decodeTracked] using h)
      rcases hcases with ⟨i, hroot⟩ |
        ⟨leftOut, hleft, hout⟩ | ⟨rightOut, hright, hout⟩
      · exact source_f_root_rewrite_tracked_general A f hf l r i
          (by simpa [decodeTracked] using hroot)
      · obtain ⟨l', hl', hdecode⟩ := ihl hleft
        refine ⟨.node l' r, trackedReach_left A f hf r hl', ?_⟩
        simpa [decodeTracked, hdecode] using hout.symm
      · obtain ⟨r', hr', hdecode⟩ := ihr hright
        refine ⟨.node l r', trackedReach_right A f hf l hr', ?_⟩
        simpa [decodeTracked, hdecode] using hout.symm

theorem sourceRewriteReach_decode_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (x : ACTree (TrackedToken A f))
    {out : MixedTerm A.signature A.stateCount}
    (h : Reach (SourceRewrite A)
      (decodeTracked f (A.signature.ac_binary f hf) x) out) :
    ∃ y : ACTree (TrackedToken A f),
      Reach (TrackedTreeStep A f hf) x y ∧
      decodeTracked f (A.signature.ac_binary f hf) y = out := by
  induction h with
  | refl => exact ⟨x, .refl _, rfl⟩
  | tail hprev hstep ih =>
      obtain ⟨mid, hmid, heq⟩ := ih
      obtain ⟨fin, hfin, hfinEq⟩ := sourceRewrite_decode_tracked A f hf mid
        (by simpa [heq] using hstep)
      exact ⟨fin, Reach.trans hmid hfin, hfinEq⟩
theorem trackedReach_to_profilePetriReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {x y : ACTree (TrackedToken A f)}
    (h : Reach (TrackedTreeStep A f hf) x y) :
    Reach (ACPetriStep (finiteProfileRules A f hf))
      (countMarking (trackedProfileTree A f x).flatten)
      (countMarking (trackedProfileTree A f y).flatten) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      rcases hstep.profile_effect A f hf with heq | hmulti
      · simpa [heq] using ih
      · exact .tail ih hmulti.countMarking_sound

theorem trackedReach_to_sourceEventReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {x y : ACTree (TrackedToken A f)}
    (h : Reach (TrackedTreeStep A f hf) x y) :
    Reach (SourceEvent A)
      (decodeTracked f (A.signature.ac_binary f hf) x)
      (decodeTracked f (A.signature.ac_binary f hf) y) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      exact Reach.trans ih (hstep.source_effect A f hf)

#print axioms sourceRewrite_atom_tracked
#print axioms sourceRewrite_atom_to_state_tracked
#print axioms sourceRewrite_state_tracked
#print axioms decodeTracked_state_normalize
#print axioms source_f_root_rewrite_tracked
#print axioms source_f_root_rewrite_tracked_general
#print axioms sourceRewrite_decode_tracked
#print axioms sourceRewriteReach_decode_tracked
#print axioms trackedReach_to_profilePetriReach
#print axioms trackedReach_to_sourceEventReach

end RTA101
