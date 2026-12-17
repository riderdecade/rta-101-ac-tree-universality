import RTA101.SourceSyntax

/-!
A four-state example in the original contextual, modulo-AC semantics.
The two automata differ only in whether the fourth rule is present.
The proof uses structural induction and a conserved weight, independently
of any bounded search or saturation algorithm.
-/

namespace RTA101.RelabelExample

def a : Fin 2 := 0
def f : Fin 2 := 1

def signature : SourceSignature where
  symbolCount := 2
  arity g := if g = f then 2 else 0
  isAC g := decide (g = f)
  ac_binary := by
    intro g hg
    exact ite_eq_left (of_decide_eq_true hg)

def p : Fin 4 := 0
def q : Fin 4 := 1
def r : Fin 4 := 2
def s : Fin 4 := 3

private def qr (i : Fin 2) : Fin 4 := if i.val = 0 then q else r

/-- The common rules are a → p, f(q,r) → s, s → p, in that order.
The optional rule f(p,p) → f(q,r) changes both arguments at once. -/
def automaton (withRelabel : Bool) : SourceAutomaton where
  signature := signature
  stateCount := 4
  finalStates := {p}
  ruleCount := if withRelabel then 4 else 3
  rules i := match i.val with
    | 0 => .collapse a (fun _ => p) p
    | 1 => .collapse f qr s
    | 2 => .epsilon s p
    | _ => .relabel f (fun _ => p) qr

def leaf : GroundTerm signature := .node a (fun i => Fin.elim0 i)
def twoLeaves : GroundTerm signature := .node f (fun _ => leaf)

private theorem symbol_cases : ∀ g : Fin 2, g = a ∨ g = f := by decide

private theorem combine :
    Reach (StepModuloAC (automaton true))
      (.node f (fun _ => .state p)) (.state p) := by
  let middle : MixedTerm signature 4 := .node f (fun i => .state (qr i))
  have changeBoth : StepModuloAC (automaton true)
      (.node f (fun _ => .state p)) middle := by
    refine ⟨_, _, .refl _, .root (3 : Fin 4) ?_, .refl _⟩
    exact ⟨rfl, rfl⟩
  have collapse : StepModuloAC (automaton true) middle (.state s) := by
    refine ⟨_, _, .refl _, .root (1 : Fin 4) ?_, .refl _⟩
    exact ⟨rfl, rfl⟩
  have finish : StepModuloAC (automaton true) (.state s) (.state p) := by
    refine ⟨_, _, .refl _, .root (2 : Fin 4) ?_, .refl _⟩
    exact ⟨rfl, rfl⟩
  exact .tail (.tail (Reach.single changeBoth) collapse) finish

/-- Reduce both children inside their actual contexts, then use the
relabel, collapse and epsilon rules at the root. -/
theorem withRelabel_out (t : GroundTerm signature) :
    SourceOut (automaton true) t p := by
  induction t with
  | node g args ih =>
      rcases symbol_cases g with rfl | rfl
      · apply Reach.single
        refine ⟨_, _, .refl _, .root (0 : Fin 4) ?_, .refl _⟩
        refine ⟨?_, rfl⟩
        change MixedTerm.node (S := signature) (stateCount := 4) a
          (fun i => (args i).toMixed) = .node a (fun _ => .state p)
        congr 1
        funext i
        exact Fin.elim0 i
      · let start : Fin 2 → MixedTerm signature 4 := fun i => (args i).toMixed
        let left := Function.update start 0 (MixedTerm.state p)
        have hleft := groundChild_output_lift (automaton true) f args
          (0 : Fin 2) p (ih (0 : Fin 2))
        have hright := SourceOut.context_lift (automaton true) f left
          (1 : Fin 2) (.state p) (by
            have e : left 1 = (args (1 : Fin 2)).toMixed := by
              simp [left, start]
            rw [e]
            exact ih (1 : Fin 2))
        have heq : Function.update left 1 (.state p) = fun _ => .state p := by
          funext i
          fin_cases i <;> simp [left]
        erw [heq] at hright
        exact Reach.trans hleft (Reach.trans hright combine)

theorem withRelabel_universal :
    ∀ t : GroundTerm signature, AcceptsModuloAC (automaton true) t :=
  fun t => ⟨p, Finset.mem_singleton_self p, withRelabel_out t⟩

#print axioms withRelabel_universal

/- Without relabeling, assign weight 1 to a, p, r, s, weight 0 to q,
and interpret f by addition. This invariant works in arbitrary contexts. -/

private def nodeWeight (g : Fin 2) (w : Fin (signature.arity g) → Nat) : Nat :=
  if hg : signature.isAC g = true then
    let h := signature.ac_binary g hg
    w (Fin.cast h.symm 0) + w (Fin.cast h.symm 1)
  else 1

private noncomputable def weight : MixedTerm signature 4 → Nat :=
  MixedTerm.rec (motive := fun _ => Nat)
    (fun i => if i = q then 0 else 1) (fun g _ w => nodeWeight g w)

private theorem weight_context (g : Fin 2)
    (args : Fin (signature.arity g) → MixedTerm signature 4)
    (i : Fin (signature.arity g)) (out : MixedTerm signature 4)
    (heq : weight (args i) = weight out) :
    weight (.node g args) = weight (.node g (Function.update args i out)) := by
  change nodeWeight g (fun j => weight (args j)) =
    nodeWeight g (fun j => weight (Function.update args i out j))
  apply congrArg (nodeWeight g)
  funext j
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using heq
  · rw [Function.update_of_ne h]

private theorem only_ac (g : Fin 2) (hg : signature.isAC g = true) : g = f :=
  of_decide_eq_true hg

private theorem weight_ac {x y : MixedTerm signature 4} (h : SourceAC x y) :
    weight x = weight y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comm g hg x y =>
      have heq := only_ac g hg
      subst g
      exact Nat.add_comm (weight x) (weight y)
  | assoc g hg x y z =>
      have heq := only_ac g hg
      subst g
      exact Nat.add_assoc (weight x) (weight y) (weight z)
  | context g args i out _ ih => exact weight_context g args i out ih

private theorem weight_root (i : Fin 3) {x y : MixedTerm signature 4}
    (h : ((automaton false).rules i).applies x y) :
    weight x = weight y := by
  fin_cases i <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

private theorem weight_rewrite
    {x y : MixedTerm (automaton false).signature (automaton false).stateCount}
    (h : SourceRewrite (automaton false) x y) :
    weight x = weight y := by
  induction h with
  | root i h => exact weight_root i h
  | context g args i out _ ih => exact weight_context g args i out ih

private theorem weight_reach {x y : MixedTerm signature 4}
    (h : Reach (StepModuloAC (automaton false)) x y) :
    weight x = weight y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      obtain ⟨u, v, h₁, hr, h₂⟩ := hstep
      exact ih.trans ((weight_ac h₁).trans ((weight_rewrite hr).trans (weight_ac h₂)))

/-- Even allowing arbitrary AC equations between the steps, no run on
f(a,a) without the relabeling rule can end at the sole final state p. -/
theorem withoutRelabel_rejects :
    ¬ AcceptsModuloAC (automaton false) twoLeaves := by
  rintro ⟨i, hi, hout⟩
  have heq : i = p := Finset.mem_singleton.mp hi
  subst i
  have hbad : (2 : Nat) = 1 := weight_reach hout
  exact absurd hbad (by decide)

#print axioms withoutRelabel_rejects

end RTA101.RelabelExample
