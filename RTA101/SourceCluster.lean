import RTA101.SourceSyntax

/-!
Flatten one maximal cluster of a designated binary AC symbol. Every emitted
opaque atom is an actual mixed source subterm whose root is not that symbol;
state leaves remain state tokens. Nested AC symbols other than the selected
root are retained inside opaque atoms.
-/

namespace RTA101

def HasRoot {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) : MixedTerm S stateCount → Prop
  | .state _ => False
  | .node g _ => g = f

def IsNonFNode {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) : MixedTerm S stateCount → Prop
  | .state _ => False
  | .node g _ => g ≠ f

abbrev NonFNodeTerm {S : SourceSignature} (stateCount : Nat)
    (f : Fin S.symbolCount) :=
  {t : MixedTerm S stateCount // IsNonFNode f t}

abbrev ClusterToken {S : SourceSignature} (stateCount : Nat)
    (f : Fin S.symbolCount) :=
  NonFNodeTerm stateCount f ⊕ Fin stateCount

noncomputable def clusterFlatten {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (t : MixedTerm S stateCount) :
    Multiset (ClusterToken stateCount f) :=
  MixedTerm.rec
    (motive := fun _ => Multiset (ClusterToken stateCount f))
    (fun q => {Sum.inr q})
    (fun g args ih =>
      if hgf : g = f then by
        subst g
        exact ih (Fin.cast hbin.symm 0) + ih (Fin.cast hbin.symm 1)
      else {Sum.inl ⟨.node g args, hgf⟩})
    t

theorem clusterFlatten_state {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (q : Fin stateCount) :
    clusterFlatten f hbin (.state q) = {Sum.inr q} := rfl

theorem clusterFlatten_nonF_node {S : SourceSignature} {stateCount : Nat}
    (f g : Fin S.symbolCount) (hbin : S.arity f = 2)
    (hgf : g ≠ f)
    (args : Fin (S.arity g) → MixedTerm S stateCount) :
    clusterFlatten f hbin (.node g args) =
      {Sum.inl (⟨.node g args, hgf⟩ : NonFNodeTerm stateCount f)} := by
  simp [clusterFlatten, hgf]

theorem clusterFlatten_binary {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (x y : MixedTerm S stateCount) :
    clusterFlatten f hbin (binaryNode f hbin x y) =
      clusterFlatten f hbin x + clusterFlatten f hbin y := by
  simp [binaryNode, clusterFlatten]

theorem clusterFlatten_f_comm {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (x y : MixedTerm S stateCount) :
    clusterFlatten f hbin (binaryNode f hbin x y) =
      clusterFlatten f hbin (binaryNode f hbin y x) := by
  rw [clusterFlatten_binary, clusterFlatten_binary, add_comm]

theorem clusterFlatten_f_assoc {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (x y z : MixedTerm S stateCount) :
    clusterFlatten f hbin
        (binaryNode f hbin (binaryNode f hbin x y) z) =
      clusterFlatten f hbin
        (binaryNode f hbin x (binaryNode f hbin y z)) := by
  rw [clusterFlatten_binary, clusterFlatten_binary,
    clusterFlatten_binary, clusterFlatten_binary, add_assoc]

theorem clusterFlatten_token_cases {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (t : MixedTerm S stateCount)
    (z : ClusterToken stateCount f)
    (hz : z ∈ clusterFlatten f hbin t) :
    (∃ q, z = Sum.inr q) ∨
      ∃ atom : NonFNodeTerm stateCount f, z = Sum.inl atom := by
  cases z with
  | inl atom => exact Or.inr ⟨atom, rfl⟩
  | inr q => exact Or.inl ⟨q, rfl⟩

#print axioms clusterFlatten_binary
#print axioms clusterFlatten_f_assoc

end RTA101
