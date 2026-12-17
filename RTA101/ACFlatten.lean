import Mathlib

/-!
Binary syntax for one maximal AC cluster. Leaves remain labeled, even when
their values coincide, and flattening records their multiset of occurrences.
The contextual AC equations preserve exactly that multiset.
-/

namespace RTA101

inductive ACTree (α : Type) where
  | leaf (value : α)
  | node (left right : ACTree α)
  deriving DecidableEq

def ACTree.flatten {α : Type} : ACTree α → Multiset α
  | .leaf a => {a}
  | .node l r => l.flatten + r.flatten

inductive ACStep {α : Type} : ACTree α → ACTree α → Prop
  | assoc (a b c : ACTree α) :
      ACStep (.node (.node a b) c) (.node a (.node b c))
  | comm (a b : ACTree α) :
      ACStep (.node a b) (.node b a)
  | left {a b : ACTree α} (c : ACTree α) :
      ACStep a b → ACStep (.node a c) (.node b c)
  | right (a : ACTree α) {b c : ACTree α} :
      ACStep b c → ACStep (.node a b) (.node a c)

inductive ACEquiv {α : Type} : ACTree α → ACTree α → Prop
  | refl (a : ACTree α) : ACEquiv a a
  | step {a b : ACTree α} : ACStep a b → ACEquiv a b
  | symm {a b : ACTree α} : ACEquiv a b → ACEquiv b a
  | trans {a b c : ACTree α} : ACEquiv a b → ACEquiv b c → ACEquiv a c

theorem ACStep.flatten_eq {α : Type} {a b : ACTree α}
    (h : ACStep a b) : a.flatten = b.flatten := by
  induction h with
  | assoc a b c => simp [ACTree.flatten, add_assoc]
  | comm a b => simp [ACTree.flatten, add_comm]
  | left c h ih => simp [ACTree.flatten, ih]
  | right a h ih => simp [ACTree.flatten, ih]

theorem ACEquiv.flatten_eq {α : Type} {a b : ACTree α}
    (h : ACEquiv a b) : a.flatten = b.flatten := by
  induction h with
  | refl a => rfl
  | step h => exact h.flatten_eq
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ACStep.preserves_card {α : Type} {a b : ACTree α}
    (h : ACStep a b) : a.flatten.card = b.flatten.card := by
  rw [h.flatten_eq]

#print axioms ACEquiv.flatten_eq

end RTA101
