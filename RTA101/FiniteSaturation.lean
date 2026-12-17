import RTA101.SourceSyntax

/-!
The finite fixed-point part of the universality algorithm.  The transfer is
kept as an explicit computable function; later modules instantiate it with the
ordinary-root and AC-root tests.  This file does not assume any decision oracle.
-/

namespace RTA101

variable {α : Type*} [Fintype α] [DecidableEq α]

def saturationRound (step : Finset α → Finset α) : Nat → Finset α
  | 0 => ∅
  | n + 1 => step (saturationRound step n)

theorem saturationRound_subset_succ (step : Finset α → Finset α)
    (hext : ∀ s, s ⊆ step s) (n : Nat) :
    saturationRound step n ⊆ saturationRound step (n + 1) := by
  simpa only [saturationRound] using hext (saturationRound step n)

theorem saturationRound_exists_stable (step : Finset α → Finset α)
    (hext : ∀ s, s ⊆ step s) :
    ∃ n ≤ Fintype.card α,
      saturationRound step n = saturationRound step (n + 1) := by
  classical
  let K := Fintype.card α
  by_contra h
  push_neg at h
  have hstrict (n : Nat) (hn : n ≤ K) :
      (saturationRound step n).card <
        (saturationRound step (n + 1)).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨saturationRound_subset_succ step hext n, ?_⟩
    exact h n hn
  have hgrowth (n : Nat) (hn : n ≤ K + 1) :
      n ≤ (saturationRound step n).card := by
    induction n with
    | zero => simp
    | succ n ih =>
        have hnK : n ≤ K := by omega
        have hprev := ih (by omega)
        have hnext := hstrict n hnK
        omega
  have hlarge := hgrowth (K + 1) (le_refl _)
  have hsmall : (saturationRound step (K + 1)).card ≤ K := by
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

theorem saturationRound_stable_at_bound (step : Finset α → Finset α)
    (hext : ∀ s, s ⊆ step s) :
    saturationRound step (Fintype.card α) =
      saturationRound step (Fintype.card α + 1) := by
  obtain ⟨n, hn, hstable⟩ := saturationRound_exists_stable step hext
  have hstay (k : Nat) :
      saturationRound step (n + k) = saturationRound step n := by
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          saturationRound step (n + (k + 1)) =
              saturationRound step ((n + k) + 1) := by congr 1
          _ = step (saturationRound step (n + k)) := rfl
          _ = step (saturationRound step n) := by rw [ih]
          _ = saturationRound step (n + 1) := rfl
          _ = saturationRound step n := hstable.symm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk]
  simpa only [Nat.add_assoc] using (hstay k).trans (hstay (k + 1)).symm

abbrev SourceFlag (A : SourceAutomaton) :=
  Fin A.signature.symbolCount × Finset (Fin A.stateCount)

theorem sourceFlag_card (A : SourceAutomaton) :
    Fintype.card (SourceFlag A) =
      A.signature.symbolCount * 2 ^ A.stateCount := by
  simp [SourceFlag, Fintype.card_prod, Fintype.card_finset]

theorem source_saturation_stable_at_bound (A : SourceAutomaton)
    (step : Finset (SourceFlag A) → Finset (SourceFlag A))
    (hext : ∀ s, s ⊆ step s) :
    saturationRound step (A.signature.symbolCount * 2 ^ A.stateCount) =
      saturationRound step (A.signature.symbolCount * 2 ^ A.stateCount + 1) := by
  classical
  rw [← sourceFlag_card A]
  exact saturationRound_stable_at_bound step hext

#print axioms saturationRound_exists_stable
#print axioms saturationRound_stable_at_bound
#print axioms source_saturation_stable_at_bound

end RTA101
