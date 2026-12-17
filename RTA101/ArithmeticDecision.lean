import RTA101.BinaryAutomata
import RTA101.SchemeCompile

/-!
An executable, verified decision procedure for coverage by one fixed scheme.
It works in every dimension, including with zero periods and empty words.
The structural existence of a covering scheme is a separate problem.
-/

namespace RTA101

def binaryKit : ArithmeticKit where
  Rec := fun {_} [_] [_] P => Binary.Machine P
  nonneg := Binary.nonneg
  conj := Binary.conj
  neg := Binary.neg
  project := Binary.project
  all := Binary.all

def fixedSchemeTest : SchemeTest := verifiedSchemeTest binaryKit

theorem fixedSchemeTest_correct : SchemeTestCorrect fixedSchemeTest :=
  verifiedSchemeTest_correct binaryKit

/-- No VAS flattability theorem is needed to check a supplied certificate. -/
theorem fixedSchemeTest_iff (d k r : Nat) (rules : Fin k → PetriRule d)
    (start base : VMarking d k) (period : Fin r → VMarking d k)
    (ws : List (List (SplitAction k))) :
    fixedSchemeTest d k r rules start base period ws = true ↔
      ∀ coeff : Fin r → Nat, FlatSchemeRun rules ws start
        (base + ∑ i, coeff i • period i) := by
  rw [fixedSchemeTest_correct]
  exact forall_congr' fun _ => (flatSchemeRun_iff_endpointScheme _ _ _ _).symm

/-- The arithmetic obligation has been discharged. -/
def universalWithFlatness (h : LinearSubsetFlat) : SourceAutomaton → Bool :=
  universalBySearch fixedSchemeTest fixedSchemeTest_correct h

theorem universalWithFlatness_correct (h : LinearSubsetFlat) (A : SourceAutomaton) :
    universalWithFlatness h A = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t :=
  universalBySearch_correct fixedSchemeTest fixedSchemeTest_correct h A

#print axioms fixedSchemeTest
#print axioms fixedSchemeTest_correct
#print axioms fixedSchemeTest_iff
#print axioms universalWithFlatness_correct

end RTA101
