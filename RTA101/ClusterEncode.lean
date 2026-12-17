import RTA101.TrackedTreeStep

/-! Encode an actual mixed term as an occurrence-labeled maximal AC cluster. -/

namespace RTA101

noncomputable def encodeCluster (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (t : MixedTerm A.signature A.stateCount) :
    ACTree (TrackedToken A f) :=
  MixedTerm.rec
    (motive := fun _ => ACTree (TrackedToken A f))
    (fun q => .leaf (.inr q))
    (fun g args ih =>
      if hgf : g = f then by
        subst g
        exact .node (ih (Fin.cast hbin.symm 0))
          (ih (Fin.cast hbin.symm 1))
      else .leaf (.inl (TrackedAtom.initial A f
        ⟨.node g args, hgf⟩)))
    t

theorem encodeCluster_f_node (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount) :
    encodeCluster A f hbin (.node f args) =
      .node
        (encodeCluster A f hbin (args (Fin.cast hbin.symm 0)))
        (encodeCluster A f hbin (args (Fin.cast hbin.symm 1))) := by
  simp [encodeCluster]

private theorem binaryNode_two_args (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount) :
    binaryNode f hbin
      (args (Fin.cast hbin.symm 0))
      (args (Fin.cast hbin.symm 1)) = .node f args := by
  unfold binaryNode
  congr 1
  funext i
  have hi : i.val < 2 := by simpa [hbin] using i.isLt
  have hzero : i.val = 0 ∨ i.val = 1 := by omega
  rcases hzero with hz | ho
  · have heq : i = Fin.cast hbin.symm 0 := Fin.ext hz
    subst i
    simp
  · have heq : i = Fin.cast hbin.symm 1 := Fin.ext ho
    subst i
    simp

theorem decode_encodeCluster (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (t : MixedTerm A.signature A.stateCount) :
    decodeTracked f hbin (encodeCluster A f hbin t) = t := by
  induction t using MixedTerm.rec with
  | state q => rfl
  | node g args ih =>
      by_cases hgf : g = f
      · subst g
        rw [encodeCluster_f_node]
        simp only [decodeTracked]
        have h₀ := ih (Fin.cast hbin.symm 0)
        have h₁ := ih (Fin.cast hbin.symm 1)
        rw [h₀, h₁]
        exact binaryNode_two_args A f hbin args
      · simp [encodeCluster, hgf, decodeTracked, TrackedAtom.initial]

theorem encodeCluster_initial_profiles (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (t : MixedTerm A.signature A.stateCount) :
    (trackedProfileTree A f (encodeCluster A f hbin t)).flatten =
      (clusterFlatten f hbin t).map (profileToken A f) := by
  induction t using MixedTerm.rec with
  | state q => simp [encodeCluster, clusterFlatten, trackedProfileTree,
      ACTree.flatten, trackedProfileToken, profileToken]
  | node g args ih =>
      by_cases hgf : g = f
      · subst g
        rw [encodeCluster_f_node]
        simp only [trackedProfileTree, ACTree.flatten]
        rw [← binaryNode_two_args A f hbin args,
          clusterFlatten_binary, Multiset.map_add]
        have h₀ := ih (Fin.cast hbin.symm 0)
        have h₁ := ih (Fin.cast hbin.symm 1)
        rw [h₀, h₁]
      · simp [encodeCluster, clusterFlatten, hgf, trackedProfileTree,
          ACTree.flatten, trackedProfileToken, profileToken,
          TrackedAtom.initial]

#print axioms decode_encodeCluster
#print axioms encodeCluster_initial_profiles

end RTA101
