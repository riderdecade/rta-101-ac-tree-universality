import RTA101.SourceCluster

/-! A concrete binary AC ground witness built from occurrence-labeled non-f atoms. -/

namespace RTA101

def groundRoot {S : SourceSignature} : GroundTerm S → Fin S.symbolCount
  | .node g _ => g

abbrev NonFGroundAtom (S : SourceSignature) (f : Fin S.symbolCount) :=
  {t : GroundTerm S // groundRoot t ≠ f}

def groundBinary {S : SourceSignature} (f : Fin S.symbolCount)
    (hbin : S.arity f = 2) (x y : GroundTerm S) : GroundTerm S :=
  .node f (fun i => if (Fin.cast hbin i).val = 0 then x else y)

theorem groundBinary_toMixed {S : SourceSignature} {q : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (x y : GroundTerm S) :
    (groundBinary f hbin x y).toMixed =
      binaryNode f hbin (x.toMixed (stateCount := q)) y.toMixed := by
  unfold groundBinary binaryNode GroundTerm.toMixed
  congr 1
  funext i
  simp only [Fin.cast]
  split_ifs <;> cases x <;> cases y <;> rfl

def joinGroundAtoms {S : SourceSignature}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (x : NonFGroundAtom S f) : List (NonFGroundAtom S f) → GroundTerm S
  | [] => x.1
  | y :: ys => groundBinary f hbin x.1 (joinGroundAtoms f hbin y ys)

def atomToken {S : SourceSignature} {q : Nat}
    (f : Fin S.symbolCount) (x : NonFGroundAtom S f) :
    ClusterToken q f :=
  .inl ⟨x.1.toMixed, by
    rcases x with ⟨⟨g, args⟩, hx⟩
    simpa [groundRoot, GroundTerm.toMixed, IsNonFNode] using hx⟩

theorem clusterFlatten_atom {S : SourceSignature} {q : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (x : NonFGroundAtom S f) :
    clusterFlatten f hbin (x.1.toMixed (stateCount := q)) =
      {atomToken (q := q) f x} := by
  rcases x with ⟨⟨g, args⟩, hx⟩
  simpa [atomToken, GroundTerm.toMixed] using
    (clusterFlatten_nonF_node f g hbin
      (by simpa [groundRoot] using hx)
      (fun i => (args i).toMixed (stateCount := q)))

theorem clusterFlatten_joinGroundAtoms {S : SourceSignature} {q : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (x : NonFGroundAtom S f) (xs : List (NonFGroundAtom S f)) :
    clusterFlatten f hbin
        ((joinGroundAtoms f hbin x xs).toMixed (stateCount := q)) =
      {atomToken (q := q) f x} +
        ((xs.map (atomToken (q := q) f) : List (ClusterToken q f)) : Multiset _) := by
  induction xs generalizing x with
  | nil => simp [joinGroundAtoms, clusterFlatten_atom]
  | cons y ys ih =>
      rw [joinGroundAtoms, groundBinary_toMixed, clusterFlatten_binary,
        clusterFlatten_atom, ih]
      simp [List.map_cons, add_assoc]

theorem joinGroundAtoms_root {S : SourceSignature}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (x y : NonFGroundAtom S f) (ys : List (NonFGroundAtom S f)) :
    groundRoot (joinGroundAtoms f hbin x (y :: ys)) = f := rfl

#print axioms groundBinary_toMixed
#print axioms clusterFlatten_joinGroundAtoms
#print axioms joinGroundAtoms_root

end RTA101
