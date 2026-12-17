import RTA101.ACRootStep

/-! Completeness of contextual AC equations for finite binary trees. -/

namespace RTA101

def ACTree.leafList {α : Type} : ACTree α → List α
  | .leaf a => [a]
  | .node l r => l.leafList ++ r.leafList

def rightComb {α : Type} (a : α) : List α → ACTree α
  | [] => .leaf a
  | b :: bs => .node (.leaf a) (rightComb b bs)

def combOfList {α : Type} (default : α) : List α → ACTree α
  | [] => .leaf default
  | a :: as => rightComb a as

theorem ACEquiv.node_left {α : Type} {a b : ACTree α}
    (h : ACEquiv a b) (c : ACTree α) :
    ACEquiv (.node a c) (.node b c) := by
  induction h with
  | refl a => exact .refl _
  | step h => exact .step (.left c h)
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ACEquiv.node_right {α : Type} (a : ACTree α)
    {b c : ACTree α} (h : ACEquiv b c) :
    ACEquiv (.node a b) (.node a c) := by
  induction h with
  | refl b => exact .refl _
  | step h => exact .step (.right a h)
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ACEquiv.node_congr {α : Type} {a b c d : ACTree α}
    (h₁ : ACEquiv a b) (h₂ : ACEquiv c d) :
    ACEquiv (.node a c) (.node b d) :=
  (h₁.node_left c).trans (h₂.node_right b)

theorem node_rightComb {α : Type} (a b : α) (as bs : List α) :
    ACEquiv (.node (rightComb a as) (rightComb b bs))
      (rightComb a (as ++ b :: bs)) := by
  induction as generalizing a with
  | nil => exact .refl _
  | cons c cs ih =>
      exact (ACEquiv.step (.assoc (.leaf a) (rightComb c cs)
        (rightComb b bs))).trans
          (ih c |>.node_right (.leaf a))

theorem ACTree.to_rightComb {α : Type} (t : ACTree α) :
    ∃ a as, t.leafList = a :: as ∧ ACEquiv t (rightComb a as) := by
  induction t with
  | leaf a => exact ⟨a, [], rfl, .refl _⟩
  | node l r ihl ihr =>
      obtain ⟨a, as, hl, hleq⟩ := ihl
      obtain ⟨b, bs, hr, hreq⟩ := ihr
      refine ⟨a, as ++ b :: bs, ?_, ?_⟩
      · simp [ACTree.leafList, hl, hr]
      · exact (hleq.node_congr hreq).trans (node_rightComb a b as bs)

theorem rightComb_swap {α : Type} (a b : α) (xs : List α) :
    ACEquiv (rightComb a (b :: xs)) (rightComb b (a :: xs)) := by
  cases xs with
  | nil => exact .step (.comm (.leaf a) (.leaf b))
  | cons c cs =>
      let rest := rightComb c cs
      have h₁ : ACEquiv (.node (.leaf a) (.node (.leaf b) rest))
          (.node (.node (.leaf a) (.leaf b)) rest) :=
        (ACEquiv.step (.assoc (.leaf a) (.leaf b) rest)).symm
      have h₂ : ACEquiv (.node (.node (.leaf a) (.leaf b)) rest)
          (.node (.node (.leaf b) (.leaf a)) rest) :=
        (ACEquiv.step (.comm (.leaf a) (.leaf b))).node_left rest
      have h₃ : ACEquiv (.node (.node (.leaf b) (.leaf a)) rest)
          (.node (.leaf b) (.node (.leaf a) rest)) :=
        .step (.assoc (.leaf b) (.leaf a) rest)
      exact h₁.trans (h₂.trans h₃)

theorem combOfList_perm {α : Type} (default : α)
    {xs ys : List α} (h : xs.Perm ys) :
    ACEquiv (combOfList default xs) (combOfList default ys) := by
  induction h with
  | nil => exact .refl _
  | @cons a xs ys h ih =>
      cases xs with
      | nil =>
          have hy : ys = [] := List.Perm.eq_nil h.symm
          subst ys
          exact .refl _
      | cons b bs =>
          cases ys with
          | nil =>
              have hx : b :: bs = [] := List.Perm.eq_nil h
              contradiction
          | cons c cs =>
              exact ih.node_right (.leaf a)
  | @swap a b xs => exact rightComb_swap b a xs
  | @trans xs ys zs h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ACTree.leafList_coe_eq_flatten {α : Type} (t : ACTree α) :
    (t.leafList : Multiset α) = t.flatten := by
  induction t with
  | leaf v => simp [ACTree.leafList, ACTree.flatten]
  | node l r ihl ihr =>
      change (↑(l.leafList ++ r.leafList) : Multiset α) =
        l.flatten + r.flatten
      rw [← ihl, ← ihr]
      rfl

theorem ACTree.flatten_eq_iff_ACEquiv {α : Type} (a b : ACTree α) :
    a.flatten = b.flatten ↔ ACEquiv a b := by
  constructor
  · intro h
    obtain ⟨x, xs, ha, hae⟩ := a.to_rightComb
    obtain ⟨y, ys, hb, hbe⟩ := b.to_rightComb
    have hla := a.leafList_coe_eq_flatten
    have hlb := b.leafList_coe_eq_flatten
    have hperm : a.leafList.Perm b.leafList :=
      Multiset.coe_eq_coe.mp (hla.trans (h.trans hlb.symm))
    rw [ha, hb] at hperm
    have hcomb := combOfList_perm x hperm
    exact hae.trans (hcomb.trans hbe.symm)
  · exact ACEquiv.flatten_eq

#print axioms ACTree.flatten_eq_iff_ACEquiv

end RTA101
