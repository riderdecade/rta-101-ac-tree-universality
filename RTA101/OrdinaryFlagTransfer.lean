import RTA101.OrdinaryRootDecider
import RTA101.FlagSemantics

/-! Soundness and completeness obligations for a single ordinary-root flag test. -/

namespace RTA101

theorem ordinary_flag_sound (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (S : Finset (Fin A.stateCount))
    (hwitness : ∀ i, ∃ g, SourceFlagTrue A g (B i))
    (htest : ∀ q, ordinaryDBool A f B q = true → q ∈ S) :
    SourceFlagTrue A f S := by
  classical
  choose g hg using hwitness
  choose args hargs using hg
  let children : Fin (A.signature.arity f) → GroundTerm A.signature :=
    fun i => .node (g i) (args i)
  refine ⟨children, ?_⟩
  intro q hq
  apply htest q
  apply (ordinaryDBool_eq_true_iff_D A f B q).2
  apply ordinary_root_sourceOut_le_D A f hf children B
  · intro i p hp
    exact hargs i p hp
  · exact hq

theorem ordinary_flag_complete (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (children : Fin (A.signature.arity f) → GroundTerm A.signature)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (hB : ∀ i p, p ∈ B i ↔ SourceOut A (children i) p)
    (S : Finset (Fin A.stateCount))
    (hS : ∀ q, SourceOut A (.node f children) q → q ∈ S) :
    ∀ q, ordinaryDBool A f B q = true → q ∈ S := by
  intro q hq
  exact hS q ((ordinaryDBool_eq_true_iff_sourceOut
    A f hf children B hB q).mp hq)

#print axioms ordinary_flag_sound
#print axioms ordinary_flag_complete

end RTA101
