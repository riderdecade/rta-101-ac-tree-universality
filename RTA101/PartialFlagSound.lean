import RTA101.ACTransferAssembly

/-!
One-sided AC tests may miss flags.  Every flag they do derive still has
a ground witness.  In particular a negative universality test is sound
after any number of saturation rounds, even before stabilization.
-/

namespace RTA101

variable (A : SourceAutomaton)
    (acTest : (f : Fin A.signature.symbolCount) → A.signature.isAC f = true →
      Finset (SourceFlag A) → Finset (Fin A.stateCount) → Bool)

theorem partialAC_transfer_sound
    (hsound : ∀ f hf available S, acTest f hf available S = true →
      ACCanonicalFlagCandidate A f hf available S)
    (available : Finset (SourceFlag A)) (havail : available ⊆ semanticFlags A) :
    sourceFlagTransferWithAC A acTest available ⊆ semanticFlags A := by
  have hwitness : ∀ p ∈ available, SourceFlagTrue A p.1 p.2 :=
    fun p hp => (mem_semanticFlags A p.1 p.2).mp (havail hp)
  rintro ⟨f, S⟩ h
  rcases Finset.mem_union.mp h with hold | hnew
  · exact havail hold
  have htest := (Finset.mem_filter.mp hnew).2
  apply (mem_semanticFlags A f S).mpr
  split at htest
  · rename_i hf
    exact acCanonicalFlagCandidate_sound A f hf available hwitness S
      (hsound f hf available S htest)
  · rename_i hf
    exact ordinaryTransferBool_sound A f (Bool.eq_false_of_ne_true hf)
      available S hwitness htest

theorem partialAC_saturation_sound
    (hsound : ∀ f hf available S, acTest f hf available S = true →
      ACCanonicalFlagCandidate A f hf available S)
    (n : Nat) :
    saturationRound (sourceFlagTransferWithAC A acTest) n ⊆ semanticFlags A := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih => exact partialAC_transfer_sound A acTest hsound _ ih

/-- No completeness, monotonicity, or stabilization assumption is needed
to extract a genuine rejected source term from a negative answer. -/
theorem partialAC_negative_sound
    (hsound : ∀ f hf available S, acTest f hf available S = true →
      ACCanonicalFlagCandidate A f hf available S)
    (n : Nat) :
    flaggedUniversalBool A (saturationRound (sourceFlagTransferWithAC A acTest) n) = false →
      ∃ t : GroundTerm A.signature, ¬ AcceptsModuloAC A t := by
  intro hneg
  simp only [flaggedUniversalBool, decide_eq_false_iff_not, Finset.card_eq_zero] at hneg
  obtain ⟨⟨f, S⟩, hbad⟩ := Finset.nonempty_iff_ne_empty.mpr hneg
  obtain ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hbad
  obtain ⟨args, hbound⟩ := (mem_semanticFlags A f S).mp
    (partialAC_saturation_sound A acTest hsound n hmem)
  refine ⟨.node f args, ?_⟩
  rintro ⟨q, hfinal, hout⟩
  exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
    (hbound q hout) hfinal

#print axioms partialAC_transfer_sound
#print axioms partialAC_saturation_sound
#print axioms partialAC_negative_sound

end RTA101
