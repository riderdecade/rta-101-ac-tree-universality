import RTA101.ArithmeticDecision
import RTA101.GridCover

/-!
Universality for monotone AC-tree automata, RTALooP problem 101.
Both proofs required by the two-search algorithm are closed. The VAS
argument certifies termination and is erased during computation.
-/

namespace RTA101

def decideUniversal (A : SourceAutomaton) : Bool :=
  universalWithFlatness linearSubsetFlat_proved A

theorem decideUniversal_correct (A : SourceAutomaton) :
    decideUniversal A = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t :=
  universalWithFlatness_correct linearSubsetFlat_proved A

theorem decideUniversal_false_iff (A : SourceAutomaton) :
    decideUniversal A = false ↔
      ∃ t : GroundTerm A.signature, ¬ AcceptsModuloAC A t := by
  rw [← Bool.not_eq_true, decideUniversal_correct, not_forall]

/-- The original quantifiers expanded to contextual rewriting modulo AC. -/
theorem decideUniversal_rewriting (A : SourceAutomaton) :
    decideUniversal A = true ↔
      ∀ t : GroundTerm A.signature, ∃ q ∈ A.finalStates,
        Reach (StepModuloAC A) t.toMixed (.state q) :=
  decideUniversal_correct A

#check decideUniversal
#check decideUniversal_correct
#print axioms decideUniversal
#print axioms decideUniversal_correct
#print axioms decideUniversal_rewriting
#print axioms decideUniversal_false_iff

end RTA101
