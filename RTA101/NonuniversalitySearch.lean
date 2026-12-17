import RTA101.BoundedFlagTest
import RTA101.PartialFlagSound

/-!
An executable one-sided search over the original three-rule model.
For any budget, a positive result proves nonuniversality. Conversely every
nonuniversal input is detected at all sufficiently large budgets. No upper
bound on the needed budget, and no total positive test for universality,
is assumed or extracted from this argument.
-/

namespace RTA101

/-- Finitely many eventually true statements hold with one common threshold.
The threshold is used only in the completeness proof. -/
private theorem uniform_eventual_bound {α : Type} [Fintype α]
    (p : α → Nat → Prop) (h : ∀ x, ∃ N, ∀ B : Nat, N ≤ B → p x B) :
    ∃ N, ∀ B : Nat, N ≤ B → ∀ x, p x B := by
  classical
  choose limit spec using h
  refine ⟨Finset.univ.sup limit, ?_⟩
  intro B hB x
  apply spec x B
  exact (Finset.le_sup (f := limit) (Finset.mem_univ x)).trans hB

/-- This type includes every possible intermediate set of flags. The
bound in the following lemma does not depend on the particular sequence
of saturation rounds produced by the search. -/
private abbrev FlagQuery (A : SourceAutomaton) :=
  {f : Fin A.signature.symbolCount // A.signature.isAC f = true} ×
    Finset (SourceFlag A) × Finset (Fin A.stateCount)

theorem all_boundedACFlags_eventually_correct (A : SourceAutomaton) :
    ∃ N : Nat, ∀ B : Nat, N ≤ B →
      ∀ f hf available S, boundedACFlag B A f hf available S = true ↔
        ACCanonicalFlagCandidate A f hf available S := by
  classical
  let ok (q : FlagQuery A) (B : Nat) : Prop :=
    boundedACFlag B A q.1.val q.1.property q.2.1 q.2.2 = true ↔
      ACCanonicalFlagCandidate A q.1.val q.1.property q.2.1 q.2.2
  obtain ⟨N, correct⟩ := uniform_eventual_bound ok (fun q =>
    boundedACFlag_eventually A q.1.val q.1.property q.2.1 q.2.2)
  exact ⟨N, fun B hB f hf available S => correct B hB (⟨f, hf⟩, available, S)⟩

/-- One finite trial. Only the AC-root witness size is limited. There is no
bound on the number of rewriting steps in the source semantics. -/
def detectsRejection (A : SourceAutomaton) (B : Nat) : Bool :=
  !flaggedUniversalBool A
    (saturationRound (sourceFlagTransferWithAC A (boundedACFlag B A))
      (A.signature.symbolCount * 2 ^ A.stateCount))

theorem detectsRejection_sound (A : SourceAutomaton) (B : Nat)
    (h : detectsRejection A B = true) :
    ∃ t : GroundTerm A.signature, ¬ AcceptsModuloAC A t := by
  apply partialAC_negative_sound A (boundedACFlag B A) (boundedACFlag_sound B A)
    (A.signature.symbolCount * 2 ^ A.stateCount)
  simpa only [detectsRejection, Bool.not_eq_true'] using h

/-- Completeness for the one-sided search. No monotonicity assumption about
the intermediate transfer function or the saturation schedule is needed. -/
theorem detectsRejection_eventually (A : SourceAutomaton) :
    ∃ N : Nat, ∀ B : Nat, N ≤ B →
      (detectsRejection A B = true ↔
        ∃ t : GroundTerm A.signature, ¬ AcceptsModuloAC A t) := by
  obtain ⟨N, correct⟩ := all_boundedACFlags_eventually_correct A
  refine ⟨N, ?_⟩
  intro B hB
  have exactTest := sourceSaturationWithAC_decides_original A
    (boundedACFlag B A) (correct B hB)
  rw [detectsRejection, Bool.not_eq_true', ← Bool.not_eq_true, exactTest, not_forall]

theorem nonuniversality_iff_search (A : SourceAutomaton) :
    (∃ t : GroundTerm A.signature, ¬ AcceptsModuloAC A t) ↔
      ∃ B : Nat, detectsRejection A B = true := by
  constructor
  · intro bad
    obtain ⟨N, complete⟩ := detectsRejection_eventually A
    exact ⟨N, (complete N le_rfl).mpr bad⟩
  · rintro ⟨B, h⟩
    exact detectsRejection_sound A B h

theorem universality_iff_all_trials (A : SourceAutomaton) :
    (∀ t : GroundTerm A.signature, AcceptsModuloAC A t) ↔
      ∀ B : Nat, detectsRejection A B = false := by
  classical
  rw [← not_iff_not, not_forall, nonuniversality_iff_search, not_forall]
  simp

/-- With no AC symbols the same executable test is already exact at zero. -/
theorem ordinary_zero_trial (A : SourceAutomaton)
    (ordinary : ∀ f, A.signature.isAC f = false) :
    detectsRejection A 0 = false ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t := by
  rw [detectsRejection, Bool.not_eq_false']
  apply sourceSaturationWithAC_decides_original
  intro f hf
  simp [ordinary f] at hf

#print axioms all_boundedACFlags_eventually_correct
#print axioms detectsRejection
#print axioms detectsRejection_sound
#print axioms detectsRejection_eventually
#print axioms nonuniversality_iff_search
#print axioms universality_iff_all_trials
#print axioms ordinary_zero_trial

end RTA101
