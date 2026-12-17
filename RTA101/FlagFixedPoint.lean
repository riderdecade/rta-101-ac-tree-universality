import RTA101.FlagDecision

/-!
Abstract fixed-point assembly for the finite source flags. The finite semantic
set is used in proofs only. An executable step must later establish the two
semantic obligations before this theorem can yield the original decider.
-/

namespace RTA101

noncomputable def semanticFlags (A : SourceAutomaton) :
    Finset (SourceFlag A) := by
  classical
  exact Finset.univ.filter fun fb => SourceFlagTrue A fb.1 fb.2

theorem mem_semanticFlags (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (B : Finset (Fin A.stateCount)) :
    (f, B) ∈ semanticFlags A ↔ SourceFlagTrue A f B := by
  classical
  simp [semanticFlags]

theorem saturation_exact_of_transfer (A : SourceAutomaton)
    (step : Finset (SourceFlag A) → Finset (SourceFlag A))
    (hext : ∀ s, s ⊆ step s)
    (hsound : ∀ s, s ⊆ semanticFlags A → step s ⊆ semanticFlags A)
    (hcomplete : ∀ s, step s = s → semanticFlags A ⊆ s) :
    saturationRound step (A.signature.symbolCount * 2 ^ A.stateCount) =
      semanticFlags A := by
  let N := A.signature.symbolCount * 2 ^ A.stateCount
  have hsub (n : Nat) : saturationRound step n ⊆ semanticFlags A := by
    induction n with
    | zero => simp [saturationRound]
    | succ n ih => simpa [saturationRound] using hsound _ ih
  have hstable := source_saturation_stable_at_bound A step hext
  have hfixed : step (saturationRound step N) = saturationRound step N := by
    simpa only [saturationRound] using hstable.symm
  exact Finset.Subset.antisymm (hsub N) (hcomplete _ hfixed)

theorem saturation_decides_original_of_transfer (A : SourceAutomaton)
    (step : Finset (SourceFlag A) → Finset (SourceFlag A))
    (hext : ∀ s, s ⊆ step s)
    (hsound : ∀ s, s ⊆ semanticFlags A → step s ⊆ semanticFlags A)
    (hcomplete : ∀ s, step s = s → semanticFlags A ⊆ s) :
    flaggedUniversalBool A
        (saturationRound step
          (A.signature.symbolCount * 2 ^ A.stateCount)) = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t := by
  rw [saturation_exact_of_transfer A step hext hsound hcomplete]
  apply flaggedUniversalBool_correct_of_exact
  exact mem_semanticFlags A

#print axioms saturation_exact_of_transfer
#print axioms saturation_decides_original_of_transfer

end RTA101
