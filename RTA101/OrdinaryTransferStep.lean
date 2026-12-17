import RTA101.OrdinaryFlagTransfer

/-! Finite enumeration of available child-flag tuples at an ordinary root. -/

namespace RTA101

def ordinaryTransferBool (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount)) : Bool := by
  letI : Decidable
      (∃ choices : Fin (A.signature.arity f) → SourceFlag A,
        (∀ i, choices i ∈ available) ∧
        ∀ q, ordinaryDBool A f (fun i => (choices i).2) q = true → q ∈ S) :=
    inferInstance
  exact decide
    (∃ choices : Fin (A.signature.arity f) → SourceFlag A,
      (∀ i, choices i ∈ available) ∧
      ∀ q, ordinaryDBool A f (fun i => (choices i).2) q = true → q ∈ S)

theorem ordinaryTransferBool_eq_true_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount)) :
    ordinaryTransferBool A f available S = true ↔
      ∃ choices : Fin (A.signature.arity f) → SourceFlag A,
        (∀ i, choices i ∈ available) ∧
        ∀ q, ordinaryDBool A f (fun i => (choices i).2) q = true → q ∈ S := by
  simp [ordinaryTransferBool]

theorem ordinaryTransferBool_sound (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount))
    (havailable : ∀ flag ∈ available, SourceFlagTrue A flag.1 flag.2)
    (htest : ordinaryTransferBool A f available S = true) :
    SourceFlagTrue A f S := by
  obtain ⟨choices, hchoices, hbound⟩ :=
    (ordinaryTransferBool_eq_true_iff A f available S).mp htest
  apply ordinary_flag_sound A f hf (fun i => (choices i).2) S
  · intro i
    exact ⟨(choices i).1, havailable (choices i) (hchoices i)⟩
  · exact hbound

theorem ordinaryTransferBool_complete (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = false)
    (available : Finset (SourceFlag A))
    (children : Fin (A.signature.arity f) → GroundTerm A.signature)
    (B : Fin (A.signature.arity f) → Finset (Fin A.stateCount))
    (hB : ∀ i p, p ∈ B i ↔ SourceOut A (children i) p)
    (havailable : ∀ i, ∃ g, (g, B i) ∈ available)
    (S : Finset (Fin A.stateCount))
    (hS : ∀ q, SourceOut A (.node f children) q → q ∈ S) :
    ordinaryTransferBool A f available S = true := by
  classical
  choose g hg using havailable
  apply (ordinaryTransferBool_eq_true_iff A f available S).mpr
  refine ⟨fun i => (g i, B i), ?_, ?_⟩
  · intro i
    exact hg i
  · exact ordinary_flag_complete A f hf children B hB S hS

#print axioms ordinaryTransferBool_eq_true_iff
#print axioms ordinaryTransferBool_sound
#print axioms ordinaryTransferBool_complete

private abbrev transferTestSignature : SourceSignature :=
  { symbolCount := 1
    arity := fun _ => 0
    isAC := fun _ => false
    ac_binary := by intro f h; cases h }

private abbrev transferTestAutomaton : SourceAutomaton :=
  { signature := transferTestSignature
    stateCount := 1
    ruleCount := 1
    rules := fun _ => .collapse 0 (fun i => Fin.elim0 i) 0
    finalStates := {0} }

#eval ordinaryTransferBool transferTestAutomaton 0 ∅ {0}
#eval ordinaryTransferBool transferTestAutomaton 0 ∅ ∅

end RTA101
