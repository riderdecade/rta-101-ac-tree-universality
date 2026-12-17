import Lean.Replay
import Lean.Elab.Command
import RTA101.CycleDirections
import RTA101.LinearContainmentReduction
import RTA101.TwoSearches
import RTA101.SearchExamples
import RTA101.RelabelExample

/-!
Named verification target for the reduction, unbounded one-sided search,
the rule-sensitive example and the cycle-direction lemmas. This module does
not provide the universal linear-set containment decision procedure.
-/

namespace RTA101

theorem linearVAS_agrees_with_trials (test : LinearVASOracle)
    (ok : LinearVASOracleCorrect test) (A : SourceAutomaton) :
    universalViaLinearVAS test A = true ↔
      ∀ B : Nat, detectsRejection A B = false :=
  (universalViaLinearVAS_correct test ok A).trans (universality_iff_all_trials A)

theorem relabel_changes_detection :
    (∀ B : Nat, detectsRejection (RelabelExample.automaton true) B = false) ∧
    (∃ B : Nat, detectsRejection (RelabelExample.automaton false) B = true) :=
  ⟨(universality_iff_all_trials _).mp RelabelExample.withRelabel_universal,
   (nonuniversality_iff_search _).mp
     ⟨RelabelExample.twoLeaves, RelabelExample.withoutRelabel_rejects⟩⟩

#print axioms universalBySearch_correct
#print axioms allPairsCertified_sound
#print axioms stopTrial_exists
#print axioms universalViaLinearVAS_correct
#print axioms nonuniversality_iff_search
#print axioms detectsRejection_eventually
#print axioms linearVAS_agrees_with_trials
#print axioms relabel_changes_detection
#print axioms boundedGraphWalk_exact_lift
#print axioms cycleDirection_sandwich
#print axioms transformer_cycleDirection_iff

namespace Audit

open Lean Elab Command

/-- Gather the actual dependency closure of the public results. No solver
is instantiated during the audit. -/
private partial def gather (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut work := roots
  let mut selected : Std.HashMap Name ConstantInfo := {}
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if selected.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"Missing declaration {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"Unsafe or partial declaration {n}")
    if ci matches .axiomInfo _ then
      unless n == `propext || n == `Classical.choice || n == `Quot.sound do
        throw (IO.userError s!"Unexpected axiom {n}")
    selected := selected.insert n ci
    work := ci.getUsedConstantsAsSet.toList ++ work
    if let .inductInfo v := ci then
      work := v.all ++ v.ctors ++ work
  return selected

private def replay (env : Environment) (roots : List Name) : IO Unit := do
  let closure ← gather env roots
  let initial ← mkEmptyEnvironment 0
  unless initial.header.trustLevel == 0 && initial.constants.toList.isEmpty do
    throw (IO.userError "Expected an empty environment at trust level zero")
  let checked ← Lean.Kernel.Environment.replay closure initial.toKernelEnv
  for name in roots do
    unless (checked.find? name).isSome do
      throw (IO.userError s!"Missing replayed declaration {name}")
  IO.println s!"RTA101_KERNEL_REPLAY_SUCCESS roots={roots.length} constants={closure.size}"

run_cmd do
  replay (← getEnv)
    [``universalBySearch_correct, ``stopTrial_exists, ``allPairsCertified_sound,
     ``universalViaLinearVAS_correct, ``nonuniversality_iff_search,
     ``detectsRejection_eventually, ``linearVAS_agrees_with_trials,
     ``relabel_changes_detection, ``ordinary_zero_trial,
     ``boundedGraphWalk_exact_lift, ``cycleDirection_sandwich,
     ``transformer_cycleDirection_iff, ``scaledCycleDirection_mul_iff,
     ``scaledCycleDirection_add, ``scaledCycleDirection_trans,
     ``SearchExamples.missing_second_token, ``SearchExamples.three_repeated_atoms,
     ``SearchExamples.different_ac_root_stays_atomic]

end Audit
end RTA101
