import RTA101.ClusterDecode

/-! Abstract AC rearrangements decode to original source AC congruence. -/

namespace RTA101

theorem binaryNode_left_context {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    {x y : MixedTerm S stateCount} (z : MixedTerm S stateCount)
    (h : SourceAC x y) :
    SourceAC (binaryNode f hbin x z) (binaryNode f hbin y z) := by
  let i : Fin (S.arity f) := ⟨0, by omega⟩
  let args : Fin (S.arity f) → MixedTerm S stateCount :=
    fun j => if j.val = 0 then x else z
  have hi : args i = x := by simp [args, i]
  have hctx := SourceAC.context f args i y (by simpa [hi] using h)
  have hargs : Function.update args i y =
      (fun j => if j.val = 0 then y else z) := by
    funext j
    by_cases hj : j.val = 0
    · have hji : j = i := Fin.ext hj
      subst j
      simp [args, i]
    · have hji : j ≠ i := by
        intro heq
        subst j
        exact hj rfl
      simp [Function.update, args, hj, hji]
  simpa [binaryNode, args, hargs] using hctx

theorem binaryNode_right_context {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (x : MixedTerm S stateCount)
    {y z : MixedTerm S stateCount} (h : SourceAC y z) :
    SourceAC (binaryNode f hbin x y) (binaryNode f hbin x z) := by
  let i : Fin (S.arity f) := ⟨1, by omega⟩
  let args : Fin (S.arity f) → MixedTerm S stateCount :=
    fun j => if j.val = 0 then x else y
  have hi : args i = y := by simp [args, i]
  have hctx := SourceAC.context f args i z (by simpa [hi] using h)
  have hargs : Function.update args i z =
      (fun j => if j.val = 0 then x else z) := by
    funext j
    by_cases hj : j.val = 0
    · have hji : j ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        simp [i] at this
        omega
      simp [Function.update, args, hj, hji]
    · have hjone : j.val = 1 := by
        have hjlt : j.val < 2 := by simpa [hbin] using j.isLt
        omega
      have hji : j = i := Fin.ext hjone
      subst j
      simp [args, i]
  simpa [binaryNode, args, hargs] using hctx

theorem decodeCluster_ACStep {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hf : S.isAC f = true)
    {x y : ACTree (ClusterToken stateCount f)}
    (h : ACStep x y) :
    SourceAC (decodeCluster f (S.ac_binary f hf) x)
      (decodeCluster f (S.ac_binary f hf) y) := by
  induction h with
  | assoc a b c => exact .assoc f hf _ _ _
  | comm a b => exact .comm f hf _ _
  | left c h ih => exact binaryNode_left_context f (S.ac_binary f hf) _ ih
  | right a h ih => exact binaryNode_right_context f (S.ac_binary f hf) _ ih

theorem decodeCluster_ACEquiv {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (hf : S.isAC f = true)
    {x y : ACTree (ClusterToken stateCount f)}
    (h : ACEquiv x y) :
    SourceAC (decodeCluster f (S.ac_binary f hf) x)
      (decodeCluster f (S.ac_binary f hf) y) := by
  induction h with
  | refl => exact .refl _
  | step h => exact decodeCluster_ACStep f hf h
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

#print axioms decodeCluster_ACEquiv

end RTA101
