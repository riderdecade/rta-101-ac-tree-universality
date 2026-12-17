import RTA101.ClusterEncode

/-! Classify every original root rule on a state or a designated AC node.
The resulting tracked event keeps the exact source rule witness. -/

namespace RTA101

theorem source_state_root_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (q : Fin A.stateCount)
    (i : Fin A.ruleCount)
    {y : MixedTerm A.signature A.stateCount}
    (h : (A.rules i).applies (.state q) y) :
    ∃ p : Fin A.stateCount,
      y = .state p ∧
      TrackedTreeStep A f hf (.leaf (.inr q)) (.leaf (.inr p)) := by
  cases hr : A.rules i with
  | collapse g input out =>
      rw [hr] at h
      simp [SourceRule.applies] at h
  | relabel g input output =>
      rw [hr] at h
      simp [SourceRule.applies] at h
  | epsilon a b =>
      rw [hr] at h
      change (MixedTerm.state q = MixedTerm.state a ∧
        y = MixedTerm.state b) at h
      rcases h with ⟨hqa, rfl⟩
      have hq : q = a := by cases hqa; rfl
      subst a
      exact ⟨b, rfl, .epsilon q b ⟨i, by rw [hr]; simp [SourceRule.applies]⟩⟩

theorem source_f_root_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (q s : Fin A.stateCount)
    (i : Fin A.ruleCount)
    {y : MixedTerm A.signature A.stateCount}
    (h : (A.rules i).applies
      (binaryNode f (A.signature.ac_binary f hf) (.state q) (.state s)) y) :
    (∃ out : Fin A.stateCount,
      y = .state out ∧
      TrackedTreeStep A f hf
        (.node (.leaf (.inr q)) (.leaf (.inr s)))
        (.leaf (.inr out))) ∨
    (∃ p t : Fin A.stateCount,
      y = binaryNode f (A.signature.ac_binary f hf) (.state p) (.state t) ∧
      TrackedTreeStep A f hf
        (.node (.leaf (.inr q)) (.leaf (.inr s)))
        (.node (.leaf (.inr p)) (.leaf (.inr t)))) := by
  cases hr : A.rules i with
  | collapse g input out =>
      rw [hr] at h
      change (binaryNode f (A.signature.ac_binary f hf) (.state q) (.state s) =
        .node g (fun j => .state (input j))) ∧ y = .state out at h
      rcases h with ⟨hin, rfl⟩
      exact Or.inl ⟨out, rfl, .contract q s out ⟨i, by simpa [hr] using ⟨hin, rfl⟩⟩⟩
  | relabel g input output =>
      rw [hr] at h
      change (binaryNode f (A.signature.ac_binary f hf) (.state q) (.state s) =
        .node g (fun j => .state (input j))) ∧
        y = .node g (fun j => .state (output j)) at h
      rcases h with ⟨hin, rfl⟩
      have hgf : g = f := by
        unfold binaryNode at hin
        injection hin with hfg
        exact hfg.symm
      subst g
      let p := output (Fin.cast (A.signature.ac_binary f hf).symm 0)
      let t := output (Fin.cast (A.signature.ac_binary f hf).symm 1)
      have hout : (MixedTerm.node f (fun j => .state (output j)) :
          MixedTerm A.signature A.stateCount) =
          binaryNode f (A.signature.ac_binary f hf) (.state p) (.state t) := by
        unfold binaryNode
        congr 1
        funext j
        have hj : j.val < 2 := by
          simpa [A.signature.ac_binary f hf] using j.isLt
        have hj01 : j.val = 0 ∨ j.val = 1 := by omega
        rcases hj01 with hj0 | hj1
        · have hji : j = Fin.cast (A.signature.ac_binary f hf).symm 0 := Fin.ext hj0
          subst j
          simp [p]
        · have hji : j = Fin.cast (A.signature.ac_binary f hf).symm 1 := Fin.ext hj1
          subst j
          simp [p, t]
      refine Or.inr ⟨p, t, hout, ?_⟩
      exact .relabel q s p t ⟨i, by
        rw [hr]
        exact ⟨hin, hout.symm⟩⟩
  | epsilon a b =>
      rw [hr] at h
      simp [SourceRule.applies, binaryNode] at h

#print axioms source_state_root_tracked
#print axioms source_f_root_tracked

end RTA101
