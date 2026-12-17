import Mathlib

/-!
The two-phase control construction used when reducing Petri reachability to a
VAS reachability query. A start step consumes the *entire* input marking and
the ready token. Its completion produces the entire output marking and restores
the ready token. The residual marking is carried through the busy phase.

This file proves the boundary-to-boundary simulation. Encoding the phases as
literal finite-dimensional VAS vectors is a later, separate step.
-/

namespace RTA101

abbrev Marking (d : Nat) := Fin d → Nat

structure PetriRule (d : Nat) where
  input : Marking d
  output : Marking d

def Fires {d : Nat} (r : PetriRule d) (m n : Marking d) : Prop :=
  ∃ residual : Marking d,
    m = residual + r.input ∧ n = residual + r.output

inductive Reach {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : Reach R a a
  | tail {a b c : α} : Reach R a b → R b c → Reach R a c

namespace Reach

theorem single {α : Type} {R : α → α → Prop} {a b : α} (h : R a b) :
    Reach R a b :=
  .tail (.refl a) h

theorem trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h₁ : Reach R a b) (h₂ : Reach R b c) : Reach R a c := by
  induction h₂ with
  | refl => exact h₁
  | tail hprev hstep ih => exact .tail ih hstep

end Reach

def PetriStep {d k : Nat} (rules : Fin k → PetriRule d)
    (m n : Marking d) : Prop := ∃ i, Fires (rules i) m n

inductive Phase (d k : Nat)
  | ready (m : Marking d)
  | busy (i : Fin k) (residual : Marking d)

inductive ControlStep {d k : Nat} (rules : Fin k → PetriRule d) :
    Phase d k → Phase d k → Prop
  | start (i : Fin k) (residual : Marking d) :
      ControlStep rules (.ready (residual + (rules i).input))
        (.busy i residual)
  | finish (i : Fin k) (residual : Marking d) :
      ControlStep rules (.busy i residual)
        (.ready (residual + (rules i).output))

def before {d k : Nat} (rules : Fin k → PetriRule d) :
    Phase d k → Marking d
  | .ready m => m
  | .busy i residual => residual + (rules i).input

theorem controlStep_before_reach {d k : Nat}
    (rules : Fin k → PetriRule d) {a b : Phase d k}
    (h : ControlStep rules a b) :
    Reach (PetriStep rules) (before rules a) (before rules b) := by
  cases h with
  | start i residual => exact .refl _
  | finish i residual =>
      apply Reach.single
      exact ⟨i, residual, rfl, rfl⟩

theorem controlReach_implies_petriReach {d k : Nat}
    (rules : Fin k → PetriRule d) {a b : Phase d k}
    (h : Reach (ControlStep rules) a b) :
    Reach (PetriStep rules) (before rules a) (before rules b) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      exact Reach.trans ih (controlStep_before_reach rules hstep)

theorem petriStep_has_two_control_steps {d k : Nat}
    (rules : Fin k → PetriRule d) {m n : Marking d}
    (h : PetriStep rules m n) :
    Reach (ControlStep rules) (Phase.ready m) (Phase.ready n) := by
  obtain ⟨i, residual, hm, hn⟩ := h
  subst m
  subst n
  exact .tail (Reach.single (ControlStep.start i residual))
    (ControlStep.finish i residual)

theorem petriReach_implies_controlReach {d k : Nat}
    (rules : Fin k → PetriRule d) {m n : Marking d}
    (h : Reach (PetriStep rules) m n) :
    Reach (ControlStep rules) (Phase.ready m) (Phase.ready n) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      exact Reach.trans ih (petriStep_has_two_control_steps rules hstep)

theorem petriReach_iff_controlReach {d k : Nat}
    (rules : Fin k → PetriRule d) (m n : Marking d) :
    Reach (PetriStep rules) m n ↔
      Reach (ControlStep rules) (Phase.ready m) (Phase.ready n) := by
  constructor
  · exact petriReach_implies_controlReach rules
  · exact controlReach_implies_petriReach rules

#print axioms petriReach_iff_controlReach

end RTA101
