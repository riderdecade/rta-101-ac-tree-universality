import RTA101.ArithmeticDecision

/-! Executable regressions for arbitrary, unbounded repetitions. -/

namespace RTA101.ArithmeticExamples

private def emptyNet : Fin 0 → PetriRule 0 := Fin.elim0
private def bump : VMarking 0 0 := fun _ => 1

#guard fixedSchemeTest 0 0 0 emptyNet 0 0 Fin.elim0 []
#guard !fixedSchemeTest 0 0 1 emptyNet 0 0 (fun _ => bump) []
#guard !fixedSchemeTest 0 0 0 emptyNet 0 bump Fin.elim0 [[]]

/-- A source-free transition adds one token on each completed iteration. -/
private def grow : Fin 1 → PetriRule 1 := fun _ => ⟨fun _ => 0, fun _ => 1⟩

private def origin : VMarking 1 1 := readyVec (fun _ => 0)
private def delta : VMarking 1 1 := fun z => match z with
  | .inl _ => 1
  | .inr _ => 0
private def addOne : List (SplitAction 1) := [.inl 0, .inr 0]

#guard fixedSchemeTest 1 1 1 grow origin origin (fun _ => delta) [addOne]
#guard !fixedSchemeTest 1 1 1 grow origin origin (fun _ => delta) [addOne ++ addOne]
#guard !fixedSchemeTest 1 1 1 grow origin origin (fun _ => delta) [addOne.reverse]

/-- The existentially quantified number may need many more digits than
the visible coefficient, even when the visible coefficient is zero. -/
private def digits : Binary.Machine
    (fun x : Fin 1 ⊕ Fin 1 → Nat =>
      0 ≤ (-257 : Int) + ∑ i, (Sum.elim (fun _ => -1) (fun _ => 1) i : Int) * (x i : Int)) :=
  Binary.nonneg _ _

#guard @decide _ (Binary.all (Binary.project digits))
#guard @decide _ (Binary.all (Binary.neg (Binary.neg (Binary.project digits))))

end RTA101.ArithmeticExamples
