import RTA101.ACComplete

/-! Every selected multiset rule can be grouped and executed modulo AC. -/

namespace RTA101

theorem tree_of_nonzero_multiset {α : Type} (m : Multiset α) (hm : m ≠ 0) :
    ∃ t : ACTree α, t.flatten = m := by
  induction m using Multiset.induction_on with
  | empty => contradiction
  | cons a rest ih =>
      by_cases hrest : rest = 0
      · subst rest
        exact ⟨.leaf a, by simp [ACTree.flatten]⟩
      · obtain ⟨t, ht⟩ := ih hrest
        exact ⟨.node (.leaf a) t, by simp [ACTree.flatten, ht]⟩

theorem ACMultisetStep.source_card_pos {Atom State : Type}
    {r : ACRules Atom State} {m n : Multiset (Atom ⊕ State)}
    (h : ACMultisetStep r m n) : 0 < m.card := by
  induction h with
  | atom a q h => simp
  | epsilon q p h => simp
  | contract q s out h => simp
  | relabel q s p t h => simp
  | add rest h ih => simp only [Multiset.card_add]; omega

theorem ACMultisetStep.source_ne_zero {Atom State : Type}
    {r : ACRules Atom State} {m n : Multiset (Atom ⊕ State)}
    (h : ACMultisetStep r m n) : m ≠ 0 := by
  intro hm
  have hp := h.source_card_pos
  rw [hm] at hp
  simp at hp

theorem ACMultisetStep.lift_to_tree {Atom State : Type}
    {r : ACRules Atom State} {m n : Multiset (Atom ⊕ State)}
    (h : ACMultisetStep r m n) (a : ACRootTree Atom State)
    (ha : a.flatten = m) :
    ∃ b : ACRootTree Atom State,
      ModuloACRootStep r a b ∧ b.flatten = n := by
  induction h generalizing a with
  | atom v q hv =>
      have hac : ACEquiv a (.leaf (.inl v)) :=
        (ACTree.flatten_eq_iff_ACEquiv _ _).mp (by simpa [ACTree.flatten] using ha)
      exact ⟨.leaf (.inr q), ⟨_, _, hac, .atom v q hv, .refl _⟩, rfl⟩
  | epsilon q p hp =>
      have hac : ACEquiv a (.leaf (.inr q)) :=
        (ACTree.flatten_eq_iff_ACEquiv _ _).mp (by simpa [ACTree.flatten] using ha)
      exact ⟨.leaf (.inr p), ⟨_, _, hac, .epsilon q p hp, .refl _⟩, rfl⟩
  | contract q s out hc =>
      let source : ACRootTree Atom State :=
        .node (.leaf (.inr q)) (.leaf (.inr s))
      have hac : ACEquiv a source :=
        (ACTree.flatten_eq_iff_ACEquiv _ _).mp (by simpa [source, ACTree.flatten] using ha)
      exact ⟨.leaf (.inr out), ⟨_, _, hac, .contract q s out hc, .refl _⟩, rfl⟩
  | relabel q s p t hr =>
      let source : ACRootTree Atom State :=
        .node (.leaf (.inr q)) (.leaf (.inr s))
      let target : ACRootTree Atom State :=
        .node (.leaf (.inr p)) (.leaf (.inr t))
      have hac : ACEquiv a source :=
        (ACTree.flatten_eq_iff_ACEquiv _ _).mp (by simpa [source, ACTree.flatten] using ha)
      exact ⟨target, ⟨_, _, hac, .relabel q s p t hr, .refl _⟩,
        by simp [target, ACTree.flatten]⟩
  | @add m n rest h ih =>
      by_cases hrest : rest = 0
      · subst rest
        obtain ⟨b, hb, hbn⟩ := ih a (by simpa using ha)
        exact ⟨b, hb, by simpa using hbn⟩
      · obtain ⟨t, ht⟩ := tree_of_nonzero_multiset rest hrest
        obtain ⟨s, hs⟩ := tree_of_nonzero_multiset m h.source_ne_zero
        have hac : ACEquiv a (.node s t) :=
          (ACTree.flatten_eq_iff_ACEquiv _ _).mp (by
            simpa [ACTree.flatten, hs, ht] using ha)
        obtain ⟨u, ⟨c, d, hsc, hcd, hdu⟩, hun⟩ := ih s hs
        let b : ACRootTree Atom State := .node u t
        have hbefore : ACEquiv a (.node c t) :=
          hac.trans (hsc.node_left t)
        have hafter : ACEquiv (.node d t) b := hdu.node_left t
        refine ⟨b, ⟨_, _, hbefore, .left t hcd, hafter⟩, ?_⟩
        simp [b, ACTree.flatten, hun, ht]

theorem multisetStep_iff_moduloACRootStep {Atom State : Type}
    (r : ACRules Atom State) (a b : ACRootTree Atom State) :
    ACMultisetStep r a.flatten b.flatten ↔ ModuloACRootStep r a b := by
  constructor
  · intro h
    obtain ⟨c, ⟨s, t, has, hst, htc⟩, hcb⟩ :=
      h.lift_to_tree a rfl
    have hcb' : ACEquiv c b :=
      (ACTree.flatten_eq_iff_ACEquiv _ _).mp hcb
    exact ⟨s, t, has, hst, htc.trans hcb'⟩
  · exact moduloACRootStep_flatten_sound

#print axioms multisetStep_iff_moduloACRootStep

end RTA101
