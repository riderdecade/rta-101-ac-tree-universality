import RTA101.ProfileLift

/-!
Each opaque occurrence retains its original non-f-root atom while carrying
the current mixed subterm reached by internal rewrites. Its finite Petri tag
is computed from the original atom, not from the changing current subterm.
-/

namespace RTA101

structure TrackedAtom (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) where
  origin : NonFNodeTerm A.stateCount f
  current : MixedTerm A.signature A.stateCount
  trace : Reach (StepModuloAC A) origin.val current

def TrackedAtom.initial (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (origin : NonFNodeTerm A.stateCount f) : TrackedAtom A f :=
  ⟨origin, origin.val, .refl _⟩

def TrackedAtom.advance (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atom : TrackedAtom A f)
    (next : MixedTerm A.signature A.stateCount)
    (h : StepModuloAC A atom.current next) : TrackedAtom A f :=
  ⟨atom.origin, next, .tail atom.trace h⟩

theorem nonFNode_not_hasRoot (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atom : NonFNodeTerm A.stateCount f) :
    ¬ HasRoot f atom.val := by
  obtain ⟨term, hterm⟩ := atom
  cases term with
  | state q => exact False.elim hterm
  | node g args => exact hterm

theorem TrackedAtom.current_not_f_root (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (atom : TrackedAtom A f) :
    ¬ HasRoot f atom.current :=
  sourceReach_nonF_root_preserved A f atom.trace
    (nonFNode_not_hasRoot A f atom.origin)

theorem TrackedAtom.completed_in_original_profile (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atom : TrackedAtom A f) (q : Fin A.stateCount)
    (h : atom.current = .state q) :
    q ∈ outputProfile A f atom.origin := by
  apply (mem_outputProfile A f atom.origin q).mpr
  rw [← h]
  exact atom.trace

theorem TrackedAtom.completed_tag_transition (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (atom : TrackedAtom A f) (q : Fin A.stateCount)
    (h : atom.current = .state q) :
    (finiteProfileRules A f hf).atomOut
      (profileTag A f atom.origin) q := by
  have hreach : Reach (StepModuloAC A) atom.origin.val (.state q) := by
    simpa [h] using atom.trace
  exact (profileTag_out_iff A f hf atom.origin q).mpr
    (by simpa [sourceACRules] using hreach)

abbrev TrackedToken (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :=
  TrackedAtom A f ⊕ Fin A.stateCount

noncomputable def trackedProfileToken (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :
    TrackedToken A f →
      (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
  | .inl atom => .inl (profileTag A f atom.origin)
  | .inr q => .inr q

theorem advance_preserves_tag (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atom : TrackedAtom A f)
    (next : MixedTerm A.signature A.stateCount)
    (h : StepModuloAC A atom.current next) :
    trackedProfileToken A f (.inl (atom.advance A f next h)) =
      trackedProfileToken A f (.inl atom) := rfl

def decodeTracked {A : SourceAutomaton}
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2) :
    ACTree (TrackedToken A f) → MixedTerm A.signature A.stateCount
  | .leaf (.inl atom) => atom.current
  | .leaf (.inr q) => .state q
  | .node l r => binaryNode f hbin
      (decodeTracked f hbin l) (decodeTracked f hbin r)

def initiallyTracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :
    ACTree (ClusterToken A.stateCount f) → ACTree (TrackedToken A f)
  | .leaf (.inl atom) => .leaf (.inl (TrackedAtom.initial A f atom))
  | .leaf (.inr q) => .leaf (.inr q)
  | .node l r => .node (initiallyTracked A f l) (initiallyTracked A f r)

theorem decodeTracked_initiallyTracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (t : ACTree (ClusterToken A.stateCount f)) :
    decodeTracked f hbin (initiallyTracked A f t) =
      decodeCluster f hbin t := by
  induction t with
  | leaf z => cases z <;> rfl
  | node l r ihl ihr => simp [decodeTracked, initiallyTracked, decodeCluster, ihl, ihr]

#print axioms TrackedAtom.completed_tag_transition
#print axioms decodeTracked_initiallyTracked

end RTA101
