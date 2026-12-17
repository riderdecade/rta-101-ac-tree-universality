import RTA101.ACFlatten

/-!
One maximal AC-root cluster, with opaque non-root atoms and state leaves.
All three original automaton rule forms appear: atom evaluation represents
rewrites inside a non-root child, epsilon is `q → p`, contraction is
`f(q,r) → s`, and relabeling is `f(q,r) → f(p,s)`.
-/

namespace RTA101

structure ACRules (Atom State : Type) where
  atomOut : Atom → State → Prop
  epsilon : State → State → Prop
  contract : State → State → State → Prop
  relabel : State → State → State → State → Prop

abbrev ACRootTree (Atom State : Type) := ACTree (Atom ⊕ State)

inductive ACRootStep {Atom State : Type} (r : ACRules Atom State) :
    ACRootTree Atom State → ACRootTree Atom State → Prop
  | atom (a : Atom) (q : State) (h : r.atomOut a q) :
      ACRootStep r (.leaf (.inl a)) (.leaf (.inr q))
  | epsilon (q p : State) (h : r.epsilon q p) :
      ACRootStep r (.leaf (.inr q)) (.leaf (.inr p))
  | contract (q s out : State) (h : r.contract q s out) :
      ACRootStep r (.node (.leaf (.inr q)) (.leaf (.inr s)))
        (.leaf (.inr out))
  | relabel (q s p t : State) (h : r.relabel q s p t) :
      ACRootStep r (.node (.leaf (.inr q)) (.leaf (.inr s)))
        (.node (.leaf (.inr p)) (.leaf (.inr t)))
  | left {a b : ACRootTree Atom State} (c : ACRootTree Atom State) :
      ACRootStep r a b → ACRootStep r (.node a c) (.node b c)
  | right (a : ACRootTree Atom State) {b c : ACRootTree Atom State} :
      ACRootStep r b c → ACRootStep r (.node a b) (.node a c)

inductive ACMultisetStep {Atom State : Type} (r : ACRules Atom State) :
    Multiset (Atom ⊕ State) → Multiset (Atom ⊕ State) → Prop
  | atom (a : Atom) (q : State) (h : r.atomOut a q) :
      ACMultisetStep r {Sum.inl a} {Sum.inr q}
  | epsilon (q p : State) (h : r.epsilon q p) :
      ACMultisetStep r {Sum.inr q} {Sum.inr p}
  | contract (q s out : State) (h : r.contract q s out) :
      ACMultisetStep r ({Sum.inr q} + {Sum.inr s}) {Sum.inr out}
  | relabel (q s p t : State) (h : r.relabel q s p t) :
      ACMultisetStep r ({Sum.inr q} + {Sum.inr s})
        ({Sum.inr p} + {Sum.inr t})
  | add {m n : Multiset (Atom ⊕ State)} (rest : Multiset (Atom ⊕ State)) :
      ACMultisetStep r m n → ACMultisetStep r (m + rest) (n + rest)

theorem ACRootStep.flatten_sound {Atom State : Type}
    {r : ACRules Atom State} {a b : ACRootTree Atom State}
    (h : ACRootStep r a b) :
    ACMultisetStep r a.flatten b.flatten := by
  induction h with
  | atom a q h => exact .atom a q h
  | epsilon q p h => exact .epsilon q p h
  | contract q s out h => exact .contract q s out h
  | relabel q s p t h => exact .relabel q s p t h
  | left c h ih => exact .add c.flatten ih
  | right a h ih =>
      simpa [ACTree.flatten, add_comm] using
        (ACMultisetStep.add a.flatten ih)

def ModuloACRootStep {Atom State : Type} (r : ACRules Atom State)
    (a b : ACRootTree Atom State) : Prop :=
  ∃ c d, ACEquiv a c ∧ ACRootStep r c d ∧ ACEquiv d b

theorem moduloACRootStep_flatten_sound {Atom State : Type}
    {r : ACRules Atom State} {a b : ACRootTree Atom State}
    (h : ModuloACRootStep r a b) :
    ACMultisetStep r a.flatten b.flatten := by
  obtain ⟨c, d, hac, hcd, hdb⟩ := h
  rw [hac.flatten_eq, ← hdb.flatten_eq]
  exact hcd.flatten_sound

#print axioms moduloACRootStep_flatten_sound

end RTA101
