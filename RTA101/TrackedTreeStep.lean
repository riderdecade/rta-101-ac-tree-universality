import RTA101.TrackedSteps

/-! Contextual occurrence-labeled cluster events and finite-profile effects. -/

namespace RTA101

noncomputable def trackedProfileTree (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :
    ACTree (TrackedToken A f) →
      ACTree (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
  | .leaf z => .leaf (trackedProfileToken A f z)
  | .node l r => .node (trackedProfileTree A f l) (trackedProfileTree A f r)

theorem trackedProfileTree_flatten (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (t : ACTree (TrackedToken A f)) :
    (trackedProfileTree A f t).flatten =
      t.flatten.map (trackedProfileToken A f) := by
  induction t with
  | leaf z => simp [trackedProfileTree, ACTree.flatten]
  | node l r ihl ihr =>
      simp [trackedProfileTree, ACTree.flatten, ihl, ihr, Multiset.map_add]

inductive TrackedTreeStep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true) :
    ACTree (TrackedToken A f) → ACTree (TrackedToken A f) → Prop
  | internal (atom : TrackedAtom A f)
      (next : MixedTerm A.signature A.stateCount)
      (h : StepModuloAC A atom.current next) :
      TrackedTreeStep A f hf (.leaf (.inl atom))
        (.leaf (.inl (atom.advance A f next h)))
  | complete (atom : TrackedAtom A f) (q : Fin A.stateCount)
      (h : atom.current = .state q) :
      TrackedTreeStep A f hf (.leaf (.inl atom)) (.leaf (.inr q))
  | epsilon (q p : Fin A.stateCount)
      (h : (sourceACRules A f hf).epsilon q p) :
      TrackedTreeStep A f hf (.leaf (.inr q)) (.leaf (.inr p))
  | contract (q s out : Fin A.stateCount)
      (h : (sourceACRules A f hf).contract q s out) :
      TrackedTreeStep A f hf
        (.node (.leaf (.inr q)) (.leaf (.inr s)))
        (.leaf (.inr out))
  | relabel (q s p t : Fin A.stateCount)
      (h : (sourceACRules A f hf).relabel q s p t) :
      TrackedTreeStep A f hf
        (.node (.leaf (.inr q)) (.leaf (.inr s)))
        (.node (.leaf (.inr p)) (.leaf (.inr t)))
  | left {x y : ACTree (TrackedToken A f)}
      (z : ACTree (TrackedToken A f)) :
      TrackedTreeStep A f hf x y →
      TrackedTreeStep A f hf (.node x z) (.node y z)
  | right (x : ACTree (TrackedToken A f))
      {y z : ACTree (TrackedToken A f)} :
      TrackedTreeStep A f hf y z →
      TrackedTreeStep A f hf (.node x y) (.node x z)
  | ac {x y : ACTree (TrackedToken A f)} :
      ACEquiv x y → TrackedTreeStep A f hf x y

theorem TrackedTreeStep.profile_effect (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {x y : ACTree (TrackedToken A f)}
    (h : TrackedTreeStep A f hf x y) :
    (trackedProfileTree A f x).flatten =
        (trackedProfileTree A f y).flatten ∨
      ACMultisetStep (finiteProfileRules A f hf)
        (trackedProfileTree A f x).flatten
        (trackedProfileTree A f y).flatten := by
  induction h with
  | internal atom next h =>
      exact Or.inl (by simp [trackedProfileTree, ACTree.flatten, advance_preserves_tag])
  | complete atom q h =>
      exact Or.inr (.atom (profileTag A f atom.origin) q
        (atom.completed_tag_transition A f hf q h))
  | epsilon q p h => exact Or.inr (.epsilon q p h)
  | contract q s out h => exact Or.inr (.contract q s out h)
  | relabel q s p t h => exact Or.inr (.relabel q s p t h)
  | left z h ih =>
      rcases ih with heq | hstep
      · exact Or.inl (by simp [trackedProfileTree, ACTree.flatten, heq])
      · exact Or.inr (by simpa [trackedProfileTree, ACTree.flatten] using
          (ACMultisetStep.add (trackedProfileTree A f z).flatten hstep))
  | right z h ih =>
      rcases ih with heq | hstep
      · exact Or.inl (by simp [trackedProfileTree, ACTree.flatten, heq])
      · exact Or.inr (by simpa [trackedProfileTree, ACTree.flatten, add_comm] using
          (ACMultisetStep.add (trackedProfileTree A f z).flatten hstep))
  | ac h =>
      apply Or.inl
      rw [trackedProfileTree_flatten, trackedProfileTree_flatten,
        h.flatten_eq]

private theorem stepReach_to_eventReach (A : SourceAutomaton)
    {x y : MixedTerm A.signature A.stateCount}
    (h : Reach (StepModuloAC A) x y) :
    Reach (SourceEvent A) x y := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih => exact .tail ih (Or.inr hstep)

private theorem sourceEventReach_binary_left (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {x y : MixedTerm A.signature A.stateCount}
    (z : MixedTerm A.signature A.stateCount)
    (h : Reach (SourceEvent A) x y) :
    Reach (SourceEvent A)
      (binaryNode f (A.signature.ac_binary f hf) x z)
      (binaryNode f (A.signature.ac_binary f hf) y z) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      rcases hstep with hac | hs
      · exact .tail ih (Or.inl
          (binaryNode_left_context f (A.signature.ac_binary f hf) z hac))
      · exact Reach.trans ih (stepReach_to_eventReach A
          (sourceReach_binary_left A f hf z (Reach.single hs)))

private theorem sourceEventReach_binary_right (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (x : MixedTerm A.signature A.stateCount)
    {y z : MixedTerm A.signature A.stateCount}
    (h : Reach (SourceEvent A) y z) :
    Reach (SourceEvent A)
      (binaryNode f (A.signature.ac_binary f hf) x y)
      (binaryNode f (A.signature.ac_binary f hf) x z) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      rcases hstep with hac | hs
      · exact .tail ih (Or.inl
          (binaryNode_right_context f (A.signature.ac_binary f hf) x hac))
      · exact Reach.trans ih (stepReach_to_eventReach A
          (sourceReach_binary_right A f hf x (Reach.single hs)))

theorem decodeTracked_ACEquiv (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {x y : ACTree (TrackedToken A f)}
    (h : ACEquiv x y) :
    SourceAC (decodeTracked f (A.signature.ac_binary f hf) x)
      (decodeTracked f (A.signature.ac_binary f hf) y) := by
  induction h with
  | refl => exact .refl _
  | step h =>
      induction h with
      | assoc a b c => exact .assoc f hf _ _ _
      | comm a b => exact .comm f hf _ _
      | left c h ih =>
          exact binaryNode_left_context f (A.signature.ac_binary f hf) _ ih
      | right a h ih =>
          exact binaryNode_right_context f (A.signature.ac_binary f hf) _ ih
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem TrackedTreeStep.source_effect (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {x y : ACTree (TrackedToken A f)}
    (h : TrackedTreeStep A f hf x y) :
    Reach (SourceEvent A)
      (decodeTracked f (A.signature.ac_binary f hf) x)
      (decodeTracked f (A.signature.ac_binary f hf) y) := by
  induction h with
  | internal atom next h => exact Reach.single (Or.inr h)
  | complete atom q h =>
      simpa [decodeTracked, h] using
        (Reach.refl (atom.current) : Reach (SourceEvent A) _ _)
  | epsilon q p h => exact Reach.single (Or.inr (source_step_of_rule A h))
  | contract q s out h => exact Reach.single (Or.inr (source_step_of_rule A h))
  | relabel q s p t h => exact Reach.single (Or.inr (source_step_of_rule A h))
  | left z h ih => exact sourceEventReach_binary_left A f hf _ ih
  | right z h ih => exact sourceEventReach_binary_right A f hf _ ih
  | ac h => exact Reach.single (Or.inl (decodeTracked_ACEquiv A f hf h))

#print axioms TrackedTreeStep.profile_effect
#print axioms TrackedTreeStep.source_effect

end RTA101
