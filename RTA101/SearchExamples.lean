import RTA101.NonuniversalitySearch

/-!
Small executable regressions for the finite rejection trials, and source
level checks for order, repeated leaves, AC flattening and overlapping
Petri transitions. The guards do not supply any proof of the general theorem.
-/

namespace RTA101.SearchExamples

def emptySig : SourceSignature :=
  ⟨0, Fin.elim0, Fin.elim0, fun f => Fin.elim0 f⟩

def vacuous : SourceAutomaton := ⟨emptySig, 0, 0, Fin.elim0, ∅⟩

abbrev leafSig : SourceSignature :=
  ⟨1, fun _ => 0, fun _ => false, by simp⟩

def oneLeaf (accepting : Bool) : SourceAutomaton where
  signature := leafSig
  stateCount := 1
  ruleCount := 1
  rules := fun _ => .collapse 0 Fin.elim0 0
  finalStates := if accepting then {0} else ∅

def withEpsilonCycle : SourceAutomaton where
  signature := leafSig
  stateCount := 2
  ruleCount := 3
  rules := fun i =>
    if i.val = 0 then .collapse 0 Fin.elim0 0
    else if i.val = 1 then .epsilon 0 1 else .epsilon 1 0
  finalStates := {1}

#guard detectsRejection vacuous 0 == false
#guard detectsRejection (oneLeaf true) 0 == false
#guard detectsRejection (oneLeaf false) 0 == true
#guard detectsRejection withEpsilonCycle 0 == false

abbrev pairSig (ac : Bool) : SourceSignature where
  symbolCount := 2
  arity := fun i => if i.val = 0 then 0 else 2
  isAC := fun i => if i.val = 0 then false else ac
  ac_binary := by intro f; split <;> simp_all

/-- A single accepted constant. The binary AC rule, when present, accepts
all compositions of two already accepted terms. -/
def pairs (contract : Bool) : SourceAutomaton where
  signature := pairSig true
  stateCount := 1
  ruleCount := 2
  rules := fun i => if i.val = 0 then .collapse 0 Fin.elim0 0
    else if contract then .collapse 1 (fun _ => 0) 0 else .epsilon 0 0
  finalStates := {0}

-- A budget of one misses the rejected pair of identical leaves.
#guard detectsRejection (pairs false) 1 == false
#guard detectsRejection (pairs false) 2 == true
#guard detectsRejection (pairs true) 2 == false

abbrev ordered : SourceAutomaton where
  signature := pairSig false
  stateCount := 2
  ruleCount := 1
  rules := fun _ => .collapse 1 (fun i => if i.val = 0 then 0 else 1) 0
  finalStates := {0}

#guard ordinaryDBool ordered 1 (fun i => if i.val = 0 then {0} else {1}) 0 == true
#guard ordinaryDBool ordered 1 (fun i => if i.val = 0 then {1} else {0}) 0 == false

abbrev nested : SourceSignature where
  symbolCount := 3
  arity := fun i => if i.val = 0 then 0 else 2
  isAC := fun i => if i.val = 0 then false else true
  ac_binary := by intro f; split <;> simp_all

def leaf : GroundTerm nested := .node 0 Fin.elim0
def joinF (x y : GroundTerm nested) : GroundTerm nested :=
  .node 1 (fun i => if i.val = 0 then x else y)
def joinG (x y : GroundTerm nested) : GroundTerm nested :=
  .node 2 (fun i => if i.val = 0 then x else y)

-- Use the semantic recursor in proofs, independent of compiled evaluation.
noncomputable def atomRoots (t : GroundTerm nested) : List Nat :=
  (groundAtoms (S := nested) 1 rfl t).map (fun a => (groundRoot a.1).val)

theorem three_repeated_atoms :
    atomRoots (joinF leaf (joinF leaf leaf)) = [0, 0, 0] ∧
    atomRoots (joinF (joinF leaf leaf) leaf) = [0, 0, 0] :=
  ⟨rfl, rfl⟩

theorem different_ac_root_stays_atomic :
    atomRoots (joinF leaf (joinG leaf leaf)) = [0, 2] := rfl

def pqToQQ : PetriRule 2 := ⟨fun _ => 1, fun i => if i.val = 0 then 0 else 2⟩
def singleP : Marking 2 := fun i => if i.val = 0 then 1 else 0
def singleQ : Marking 2 := fun i => if i.val = 0 then 0 else 1

#guard firesBool pqToQQ singleP singleQ == false
#guard firesBool pqToQQ pqToQQ.input pqToQQ.output == true

/-- The displacement itself is nonnegative at singleP, but firing cannot
borrow an output token to satisfy the input requirement. -/
theorem missing_second_token : ¬ Fires pqToQQ singleP singleQ := by
  rintro ⟨m, hm, -⟩
  have h := congrFun hm 1
  change 0 = m 1 + 1 at h
  omega

#print axioms missing_second_token
#print axioms three_repeated_atoms
#print axioms different_ac_root_stays_atomic

end RTA101.SearchExamples
