import RTA101.FiniteSaturation

/-!
The source meaning of a saturation flag and the final rejection test.
This module does not assume that any computational transfer computes the flags.
-/

namespace RTA101

def SourceFlagTrue (A : SourceAutomaton) (f : Fin A.signature.symbolCount)
    (B : Finset (Fin A.stateCount)) : Prop :=
  ∃ args : Fin (A.signature.arity f) → GroundTerm A.signature,
    ∀ q, SourceOut A (.node f args) q → q ∈ B

theorem sourceFlagTrue_mono (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {B C : Finset (Fin A.stateCount)} (hBC : B ⊆ C)
    (h : SourceFlagTrue A f B) : SourceFlagTrue A f C := by
  obtain ⟨args, hargs⟩ := h
  exact ⟨args, fun q hq => hBC (hargs q hq)⟩

theorem not_universal_iff_bad_sourceFlag (A : SourceAutomaton) :
    (¬ ∀ t : GroundTerm A.signature, AcceptsModuloAC A t) ↔
      ∃ f B, SourceFlagTrue A f B ∧ Disjoint B A.finalStates := by
  classical
  constructor
  · intro h
    push_neg at h
    obtain ⟨t, ht⟩ := h
    cases t with
    | node f args =>
        refine ⟨f, Finset.univ \ A.finalStates, ?_, ?_⟩
        · refine ⟨args, ?_⟩
          intro q hq
          apply Finset.mem_sdiff.mpr
          constructor
          · exact Finset.mem_univ q
          · intro hf
            exact ht ⟨q, hf, hq⟩
        · apply Finset.disjoint_left.mpr
          intro q hq hf
          exact (Finset.mem_sdiff.mp hq).2 hf
  · rintro ⟨f, B, ⟨args, hargs⟩, hdisj⟩ huni
    obtain ⟨q, hfinal, hout⟩ := huni (.node f args)
    exact (Finset.disjoint_left.mp hdisj) (hargs q hout) hfinal

#print axioms sourceFlagTrue_mono
#print axioms not_universal_iff_bad_sourceFlag

end RTA101
