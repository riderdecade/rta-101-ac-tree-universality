import RTA101.AtomRootInvariant

/-! Decode a labeled abstract AC cluster back into exact mixed source syntax. -/

namespace RTA101

def decodeCluster {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2) :
    ACTree (ClusterToken stateCount f) → MixedTerm S stateCount
  | .leaf (.inl atom) => atom.val
  | .leaf (.inr q) => .state q
  | .node l r => binaryNode f hbin (decodeCluster f hbin l)
      (decodeCluster f hbin r)

theorem clusterFlatten_decodeCluster {S : SourceSignature}
    {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (t : ACTree (ClusterToken stateCount f)) :
    clusterFlatten f hbin (decodeCluster f hbin t) = t.flatten := by
  induction t with
  | leaf z =>
      cases z with
      | inl atom =>
          obtain ⟨term, hterm⟩ := atom
          cases term with
          | state q => exact False.elim hterm
          | node g args =>
              simpa [decodeCluster, ACTree.flatten] using
                clusterFlatten_nonF_node f g hbin hterm args
      | inr q => simp [decodeCluster, ACTree.flatten, clusterFlatten_state]
  | node l r ihl ihr =>
      simp [decodeCluster, ACTree.flatten, clusterFlatten_binary, ihl, ihr]

#print axioms clusterFlatten_decodeCluster

end RTA101
