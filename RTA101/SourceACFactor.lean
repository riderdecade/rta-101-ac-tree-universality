import RTA101.SourceModuloTrack

/-! Factor original AC equivalence into tracked f-cluster regrouping and
AC equivalence within fixed opaque occurrences. -/

namespace RTA101

private theorem leafwise_node_inv (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (l r : ACTree (TrackedToken A f))
    (x : MixedTerm A.signature A.stateCount)
    (h : LeafwiseAC A f hf (.node l r) x) :
    ∃ u v, x = binaryNode f (A.signature.ac_binary f hf) u v ∧
      LeafwiseAC A f hf l u ∧ LeafwiseAC A f hf r v := by
  cases h with
  | node hl hr => exact ⟨_, _, rfl, hl, hr⟩

private theorem binaryNode_eq_parts (A : SourceAutomaton)
    (f g : Fin A.signature.symbolCount)
    (hf : A.signature.arity f = 2)
    (hg : A.signature.arity g = 2)
    (a b u v : MixedTerm A.signature A.stateCount)
    (h : binaryNode g hg a b = binaryNode f hf u v) :
    g = f ∧ a = u ∧ b = v := by
  have hgf : g = f := by
    have hs := congrArg rootSymbol h
    simpa [rootSymbol, binaryNode] using hs
  subst g
  unfold binaryNode at h
  injection h with _ hargs
  constructor
  · rfl
  constructor
  · have hzero := congrFun hargs (Fin.cast hf.symm 0)
    simpa using hzero
  · have hone := congrFun hargs (Fin.cast hf.symm 1)
    simpa using hone

private theorem leafwise_froot_inv (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f))
    (a b : MixedTerm A.signature A.stateCount)
    (h : LeafwiseAC A f hf t
      (binaryNode f (A.signature.ac_binary f hf) a b)) :
    ∃ l r, t = .node l r ∧
      LeafwiseAC A f hf l a ∧ LeafwiseAC A f hf r b := by
  cases t with
  | leaf z =>
      cases z with
      | inl atom =>
          cases h with
          | atom atom hac =>
              have hroot : HasRoot f atom.current := by
                apply (hasRoot_iff_rootSymbol f atom.current).mpr
                have hs := hac.rootSymbol_eq
                simpa [rootSymbol, binaryNode] using hs
              exact False.elim (atom.current_not_f_root A f hroot)
      | inr q => cases h
  | node l r =>
      obtain ⟨u, v, huv, hl, hr⟩ := leafwise_node_inv A f hf l r _ h
      obtain ⟨_, ha, hb⟩ := binaryNode_eq_parts A f f
        (A.signature.ac_binary f hf) (A.signature.ac_binary f hf)
        a b u v huv
      subst u
      subst v
      exact ⟨l, r, rfl, hl, hr⟩

private theorem node_two_args (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount) :
    (MixedTerm.node f args : MixedTerm A.signature A.stateCount) =
      binaryNode f hbin (args (Fin.cast hbin.symm 0))
        (args (Fin.cast hbin.symm 1)) := by
  unfold binaryNode
  congr 1
  funext j
  have hj : j.val < 2 := by simpa [hbin] using j.isLt
  by_cases hj0 : j.val = 0
  · have heq : j = Fin.cast hbin.symm 0 := Fin.ext hj0
    subst j
    simp
  · have hj1 : j.val = 1 := by omega
    have heq : j = Fin.cast hbin.symm 1 := Fin.ext hj1
    subst j
    simp [hj0]

private theorem node_update_left (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (out : MixedTerm A.signature A.stateCount) :
    (MixedTerm.node f
      (Function.update args (Fin.cast hbin.symm 0) out) :
      MixedTerm A.signature A.stateCount) =
      binaryNode f hbin out (args (Fin.cast hbin.symm 1)) := by
  rw [node_two_args A f hbin]
  simp [Function.update]

private theorem node_update_right (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (out : MixedTerm A.signature A.stateCount) :
    (MixedTerm.node f
      (Function.update args (Fin.cast hbin.symm 1) out) :
      MixedTerm A.signature A.stateCount) =
      binaryNode f hbin (args (Fin.cast hbin.symm 0)) out := by
  rw [node_two_args A f hbin]
  simp [Function.update]

private theorem rep_comm_forward (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (g : Fin A.signature.symbolCount)
    (hg : A.signature.isAC g = true)
    (a b : MixedTerm A.signature A.stateCount)
    (t : ACTree (TrackedToken A f))
    (hrep : TrackedRep A f hf t
      (binaryNode g (A.signature.ac_binary g hg) a b)) :
    TrackedRep A f hf t
      (binaryNode g (A.signature.ac_binary g hg) b a) := by
  obtain ⟨u, htree, hleaf⟩ := hrep
  cases u with
  | leaf z =>
      cases hleaf with
      | atom atom hac =>
          exact ⟨_, htree, .atom atom (hac.trans (.comm g hg a b))⟩
  | node l r =>
      obtain ⟨x, y, hxy, hl, hr⟩ := leafwise_node_inv A f hf l r _ hleaf
      obtain ⟨hgf, ha, hb⟩ := binaryNode_eq_parts A f g
        (A.signature.ac_binary f hf) (A.signature.ac_binary g hg)
        a b x y hxy
      subst g
      subst x
      subst y
      obtain ⟨w, hw, hwl⟩ := TrackedRep.f_comm A f hf hl hr
      exact ⟨w, htree.trans hw, hwl⟩

private theorem rep_assoc_forward (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (g : Fin A.signature.symbolCount)
    (hg : A.signature.isAC g = true)
    (a b c : MixedTerm A.signature A.stateCount)
    (t : ACTree (TrackedToken A f))
    (hrep : TrackedRep A f hf t
      (binaryNode g (A.signature.ac_binary g hg)
        (binaryNode g (A.signature.ac_binary g hg) a b) c)) :
    TrackedRep A f hf t
      (binaryNode g (A.signature.ac_binary g hg) a
        (binaryNode g (A.signature.ac_binary g hg) b c)) := by
  obtain ⟨u, htree, hleaf⟩ := hrep
  cases u with
  | leaf z =>
      cases hleaf with
      | atom atom hac =>
          exact ⟨_, htree, .atom atom (hac.trans (.assoc g hg a b c))⟩
  | node l r =>
      obtain ⟨x, y, hxy, hl, hr⟩ := leafwise_node_inv A f hf l r _ hleaf
      obtain ⟨hgf, hx, hy⟩ := binaryNode_eq_parts A f g
        (A.signature.ac_binary f hf) (A.signature.ac_binary g hg)
        (binaryNode g (A.signature.ac_binary g hg) a b) c x y hxy
      subst g
      subst x
      subst y
      obtain ⟨p, q, hlpq, hp, hq⟩ := leafwise_froot_inv A f hf l a b hl
      subst l
      obtain ⟨w, hw, hwl⟩ := TrackedRep.f_assoc A f hf hp hq hr
      exact ⟨w, htree.trans hw, hwl⟩

private theorem rep_assoc_reverse (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (g : Fin A.signature.symbolCount)
    (hg : A.signature.isAC g = true)
    (a b c : MixedTerm A.signature A.stateCount)
    (t : ACTree (TrackedToken A f))
    (hrep : TrackedRep A f hf t
      (binaryNode g (A.signature.ac_binary g hg) a
        (binaryNode g (A.signature.ac_binary g hg) b c))) :
    TrackedRep A f hf t
      (binaryNode g (A.signature.ac_binary g hg)
        (binaryNode g (A.signature.ac_binary g hg) a b) c) := by
  obtain ⟨u, htree, hleaf⟩ := hrep
  cases u with
  | leaf z =>
      cases hleaf with
      | atom atom hac =>
          exact ⟨_, htree,
            .atom atom (hac.trans (SourceAC.assoc g hg a b c).symm)⟩
  | node l r =>
      obtain ⟨x, y, hxy, hl, hr⟩ := leafwise_node_inv A f hf l r _ hleaf
      obtain ⟨hgf, hx, hy⟩ := binaryNode_eq_parts A f g
        (A.signature.ac_binary f hf) (A.signature.ac_binary g hg)
        a (binaryNode g (A.signature.ac_binary g hg) b c) x y hxy
      subst g
      subst x
      subst y
      obtain ⟨p, q, hrpq, hp, hq⟩ := leafwise_froot_inv A f hf r b c hr
      subst r
      exact ⟨.node (.node l p) q,
        htree.trans (ACEquiv.symm (.step (.assoc l p q))),
        .node (.node hl hp) hq⟩

private theorem rep_context_transfer (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (g : Fin A.signature.symbolCount)
    (args : Fin (A.signature.arity g) →
      MixedTerm A.signature A.stateCount)
    (i : Fin (A.signature.arity g))
    (out : MixedTerm A.signature A.stateCount)
    (hchild : SourceAC (args i) out)
    (htransfer : ∀ t : ACTree (TrackedToken A f),
      TrackedRep A f hf t (args i) → TrackedRep A f hf t out)
    (t : ACTree (TrackedToken A f))
    (hrep : TrackedRep A f hf t (.node g args)) :
    TrackedRep A f hf t (.node g (Function.update args i out)) := by
  obtain ⟨u, htree, hleaf⟩ := hrep
  cases u with
  | leaf z =>
      cases hleaf with
      | atom atom hac =>
          exact ⟨_, htree,
            .atom atom (hac.trans (.context g args i out hchild))⟩
  | node l r =>
      obtain ⟨x, y, hxy, hl, hr⟩ := leafwise_node_inv A f hf l r _ hleaf
      have hgf : g = f := by
        have hs := congrArg rootSymbol hxy
        have hfg : f = g := by simpa [rootSymbol, binaryNode] using hs.symm
        exact hfg.symm
      subst g
      let hbin := A.signature.ac_binary f hf
      rw [node_two_args A f hbin args] at hxy
      obtain ⟨_, h₀, h₁⟩ := binaryNode_eq_parts A f f hbin hbin
        (args (Fin.cast hbin.symm 0))
        (args (Fin.cast hbin.symm 1)) x y hxy
      subst x
      subst y
      by_cases hi : i.val = 0
      · have heq : i = Fin.cast hbin.symm 0 := Fin.ext hi
        subst i
        obtain ⟨l', hll', hl'⟩ := htransfer l ⟨l, .refl _, hl⟩
        refine ⟨.node l' r, htree.trans ?_, ?_⟩
        · apply (ACTree.flatten_eq_iff_ACEquiv _ _).mp
          simp [ACTree.flatten, hll'.flatten_eq]
        · rw [node_update_left]
          exact .node hl' hr
      · have hi1 : i.val = 1 := by
          have hi2 : i.val < 2 := by simpa [hbin] using i.isLt
          omega
        have heq : i = Fin.cast hbin.symm 1 := Fin.ext hi1
        subst i
        obtain ⟨r', hrr', hr'⟩ := htransfer r ⟨r, .refl _, hr⟩
        refine ⟨.node l r', htree.trans ?_, ?_⟩
        · apply (ACTree.flatten_eq_iff_ACEquiv _ _).mp
          simp [ACTree.flatten, hrr'.flatten_eq]
        · rw [node_update_right]
          exact .node hl hr'

theorem trackedRep_sourceAC_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    {x y : MixedTerm A.signature A.stateCount}
    (h : SourceAC x y) :
    ∀ t : ACTree (TrackedToken A f),
      TrackedRep A f hf t x ↔ TrackedRep A f hf t y := by
  induction h with
  | refl => intro t; rfl
  | symm h ih => intro t; exact (ih t).symm
  | trans h₁ h₂ ih₁ ih₂ => intro t; exact (ih₁ t).trans (ih₂ t)
  | comm g hg a b =>
      intro t
      exact ⟨rep_comm_forward A f hf g hg a b t,
        rep_comm_forward A f hf g hg b a t⟩
  | assoc g hg a b c =>
      intro t
      exact ⟨rep_assoc_forward A f hf g hg a b c t,
        rep_assoc_reverse A f hf g hg a b c t⟩
  | context g args i out hchild ih =>
      intro t
      constructor
      · exact rep_context_transfer A f hf g args i out hchild
          (fun v hv => (ih v).mp hv) t
      · have hback := rep_context_transfer A f hf g
          (Function.update args i out) i (args i)
          (by simpa using hchild.symm)
          (fun v hv => (ih v).mpr (by simpa using hv)) t
        intro ht
        simpa [Function.update_idem, Function.update_eq_self] using hback ht

theorem sourceAC_factor_tracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : ACTree (TrackedToken A f))
    {u : MixedTerm A.signature A.stateCount}
    (h : SourceAC
      (decodeTracked f (A.signature.ac_binary f hf) t) u) :
    TrackedRep A f hf t u :=
  (trackedRep_sourceAC_iff A f hf h t).mp
    (TrackedRep.decode A f hf t)

#print axioms rep_comm_forward
#print axioms trackedRep_sourceAC_iff
#print axioms sourceAC_factor_tracked

end RTA101
