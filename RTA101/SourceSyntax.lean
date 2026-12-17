import RTA101.TagMarking

/-!
Finite source syntax for RTALooP #101. States are disjoint from signature
symbols. All original rule forms act inside arbitrary term contexts, with AC
equations available before and after each rewrite step.
-/

namespace RTA101

structure SourceSignature where
  symbolCount : Nat
  arity : Fin symbolCount → Nat
  isAC : Fin symbolCount → Bool
  ac_binary : ∀ f, isAC f = true → arity f = 2

inductive MixedTerm (S : SourceSignature) (stateCount : Nat) where
  | state (q : Fin stateCount)
  | node (f : Fin S.symbolCount)
      (args : Fin (S.arity f) → MixedTerm S stateCount)

inductive GroundTerm (S : SourceSignature) where
  | node (f : Fin S.symbolCount)
      (args : Fin (S.arity f) → GroundTerm S)

def GroundTerm.toMixed {S : SourceSignature} {stateCount : Nat} :
    GroundTerm S → MixedTerm S stateCount
  | .node f args => .node f (fun i => (args i).toMixed)

def binaryNode {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (h : S.arity f = 2)
    (x y : MixedTerm S stateCount) : MixedTerm S stateCount :=
  .node f (fun i => if i.val = 0 then x else y)

inductive SourceRule (S : SourceSignature) (stateCount : Nat) where
  | collapse (f : Fin S.symbolCount)
      (input : Fin (S.arity f) → Fin stateCount) (out : Fin stateCount)
  | relabel (f : Fin S.symbolCount)
      (input output : Fin (S.arity f) → Fin stateCount)
  | epsilon (input output : Fin stateCount)

def SourceRule.applies {S : SourceSignature} {stateCount : Nat} :
    SourceRule S stateCount → MixedTerm S stateCount →
      MixedTerm S stateCount → Prop
  | .collapse f input out, x, y =>
      x = .node f (fun i => .state (input i)) ∧ y = .state out
  | .relabel f input output, x, y =>
      x = .node f (fun i => .state (input i)) ∧
        y = .node f (fun i => .state (output i))
  | .epsilon input output, x, y =>
      x = .state input ∧ y = .state output

structure SourceAutomaton where
  signature : SourceSignature
  stateCount : Nat
  ruleCount : Nat
  rules : Fin ruleCount → SourceRule signature stateCount
  finalStates : Finset (Fin stateCount)

inductive SourceAC {S : SourceSignature} {stateCount : Nat} :
    MixedTerm S stateCount → MixedTerm S stateCount → Prop
  | refl (x : MixedTerm S stateCount) : SourceAC x x
  | symm {x y : MixedTerm S stateCount} : SourceAC x y → SourceAC y x
  | trans {x y z : MixedTerm S stateCount} :
      SourceAC x y → SourceAC y z → SourceAC x z
  | comm (f : Fin S.symbolCount) (hf : S.isAC f = true)
      (x y : MixedTerm S stateCount) :
      SourceAC (binaryNode f (S.ac_binary f hf) x y)
        (binaryNode f (S.ac_binary f hf) y x)
  | assoc (f : Fin S.symbolCount) (hf : S.isAC f = true)
      (x y z : MixedTerm S stateCount) :
      SourceAC
        (binaryNode f (S.ac_binary f hf)
          (binaryNode f (S.ac_binary f hf) x y) z)
        (binaryNode f (S.ac_binary f hf)
          x (binaryNode f (S.ac_binary f hf) y z))
  | context (f : Fin S.symbolCount)
      (args : Fin (S.arity f) → MixedTerm S stateCount)
      (i : Fin (S.arity f)) (out : MixedTerm S stateCount) :
      SourceAC (args i) out →
      SourceAC (.node f args) (.node f (Function.update args i out))

inductive SourceRewrite (A : SourceAutomaton) :
    MixedTerm A.signature A.stateCount →
      MixedTerm A.signature A.stateCount → Prop
  | root (i : Fin A.ruleCount) {x y}
      (h : (A.rules i).applies x y) : SourceRewrite A x y
  | context (f : Fin A.signature.symbolCount)
      (args : Fin (A.signature.arity f) →
        MixedTerm A.signature A.stateCount)
      (i : Fin (A.signature.arity f))
      (out : MixedTerm A.signature A.stateCount) :
      SourceRewrite A (args i) out →
      SourceRewrite A (.node f args)
        (.node f (Function.update args i out))

def StepModuloAC (A : SourceAutomaton)
    (x y : MixedTerm A.signature A.stateCount) : Prop :=
  ∃ u v, SourceAC x u ∧ SourceRewrite A u v ∧ SourceAC v y

def SourceOut (A : SourceAutomaton) (t : GroundTerm A.signature)
    (q : Fin A.stateCount) : Prop :=
  Reach (StepModuloAC A) t.toMixed (.state q)

def AcceptsModuloAC (A : SourceAutomaton)
    (t : GroundTerm A.signature) : Prop :=
  ∃ q ∈ A.finalStates, SourceOut A t q

theorem SourceAC.context_lift {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount)
    (args : Fin (S.arity f) → MixedTerm S stateCount)
    (i : Fin (S.arity f)) {x y : MixedTerm S stateCount}
    (hx : args i = x) (h : SourceAC x y) :
    SourceAC (.node f args)
      (.node f (Function.update args i y)) := by
  subst x
  exact .context f args i y h

theorem StepModuloAC.context_lift (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (i : Fin (A.signature.arity f))
    (out : MixedTerm A.signature A.stateCount)
    (h : StepModuloAC A (args i) out) :
    StepModuloAC A (.node f args)
      (.node f (Function.update args i out)) := by
  obtain ⟨u, v, hac₁, hr, hac₂⟩ := h
  let argsU := Function.update args i u
  let argsV := Function.update args i v
  refine ⟨.node f argsU, .node f argsV, ?_, ?_, ?_⟩
  · exact .context f args i u hac₁
  · have hctx := SourceRewrite.context f argsU i v
        (by simpa [argsU] using hr)
    simpa [argsU, argsV, Function.update_idem] using hctx
  · have hctx : SourceAC (.node f argsV)
        (.node f (Function.update argsV i out)) := by
      apply SourceAC.context f argsV i out
      simpa [argsV] using hac₂
    simpa [argsU, argsV, Function.update_idem] using hctx

private theorem sourceReach_context_aux (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (i : Fin (A.signature.arity f))
    {x out : MixedTerm A.signature A.stateCount}
    (hx : args i = x)
    (h : Reach (StepModuloAC A) x out) :
    Reach (StepModuloAC A) (.node f args)
      (.node f (Function.update args i out)) := by
  induction h generalizing args with
  | refl =>
      subst x
      simpa [Function.update_eq_self] using
        (Reach.refl (.node f args) : Reach (StepModuloAC A) _ _)
  | tail hprev hstep ih =>
      have hfirst := ih args hx
      have hsecond := StepModuloAC.context_lift A f
        (Function.update args i _) i _ (by simpa using hstep)
      have htotal := Reach.tail hfirst hsecond
      simpa [Function.update_idem] using htotal

theorem SourceOut.context_lift (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount)
    (i : Fin (A.signature.arity f))
    (out : MixedTerm A.signature A.stateCount)
    (h : Reach (StepModuloAC A) (args i) out) :
    Reach (StepModuloAC A) (.node f args)
      (.node f (Function.update args i out)) :=
  sourceReach_context_aux A f args i rfl h

theorem groundChild_output_lift (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (children : Fin (A.signature.arity f) → GroundTerm A.signature)
    (i : Fin (A.signature.arity f)) (q : Fin A.stateCount)
    (h : SourceOut A (children i) q) :
    Reach (StepModuloAC A)
      (.node f (fun j => (children j).toMixed))
      (.node f (Function.update (fun j => (children j).toMixed) i
        (.state q))) :=
  SourceOut.context_lift A f (fun j => (children j).toMixed) i (.state q) h

#print axioms StepModuloAC.context_lift
#print axioms SourceOut.context_lift
#print axioms groundChild_output_lift

end RTA101
