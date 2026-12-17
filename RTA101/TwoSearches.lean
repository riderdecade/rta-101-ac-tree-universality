import RTA101.LinearContainmentReduction
import RTA101.NonuniversalitySearch

/-!
Two searches for the AC flag test. The remaining structural premise is
Leroux's flattability theorem on a single linear subset. The only arithmetic
interface takes one *fixed* scheme and has no reachability predicate.
-/

namespace RTA101

/-- The specialization of Leroux (2013), Lemma XI.1, used here. -/
def LinearSubsetFlat : Prop :=
  ∀ (d k r : Nat) (rules : Fin k → PetriRule d)
    (start base : VMarking d k) (period : Fin r → VMarking d k),
    (∀ coeff : Fin r → Nat,
      Reach (DStep rules) start (base + ∑ i, coeff i • period i)) →
    ∃ ws : List (List (SplitAction k)), ∀ coeff : Fin r → Nat,
      FlatSchemeRun rules ws start (base + ∑ i, coeff i • period i)

abbrev SchemeTest :=
  (d k r : Nat) → (Fin k → PetriRule d) → VMarking d k →
    VMarking d k → (Fin r → VMarking d k) → List (List (SplitAction k)) → Bool

/-- This finite-input arithmetic test quantifies over coefficient vectors.
The list of words is supplied, not quantified inside the test. -/
def SchemeTestCorrect (check : SchemeTest) : Prop :=
  ∀ (d k r : Nat) (rules : Fin k → PetriRule d)
    (start base : VMarking d k) (period : Fin r → VMarking d k) ws,
    check d k r rules start base period ws = true ↔
      ∀ coeff : Fin r → Nat,
        EndpointScheme rules ws start (base + ∑ i, coeff i • period i)

def schemeProbe (check : SchemeTest) (n : Nat) : LinearVASOracle :=
  fun d k r rules start base period =>
    check d k r rules start base period
      ((Encodable.decode n : Option (List (List (SplitAction k)))).getD [])

theorem schemeProbe_sound (check : SchemeTest) (ok : SchemeTestCorrect check)
    (d k r : Nat) (rules : Fin k → PetriRule d) (start base : VMarking d k)
    (period : Fin r → VMarking d k) (n : Nat)
    (h : schemeProbe check n d k r rules start base period = true) :
    ∀ coeff : Fin r → Nat,
      Reach (DStep rules) start (base + ∑ i, coeff i • period i) := by
  unfold schemeProbe at h
  rw [ok] at h
  intro coeff
  exact flatSchemeRun_reach rules
    ((flatSchemeRun_iff_endpointScheme rules _ _ _).mpr (h coeff))

theorem schemeProbe_complete (check : SchemeTest) (ok : SchemeTestCorrect check)
    (flat : LinearSubsetFlat) (d k r : Nat) (rules : Fin k → PetriRule d)
    (start base : VMarking d k) (period : Fin r → VMarking d k)
    (h : ∀ coeff : Fin r → Nat,
      Reach (DStep rules) start (base + ∑ i, coeff i • period i)) :
    ∃ n, schemeProbe check n d k r rules start base period = true := by
  obtain ⟨ws, hw⟩ := flat d k r rules start base period h
  refine ⟨Encodable.encode ws, ?_⟩
  simp only [schemeProbe, Encodable.encodek, Option.getD_some]
  exact (ok _ _ _ _ _ _ _ _).mpr fun coeff =>
    (flatSchemeRun_iff_endpointScheme rules ws _ _).mp (hw coeff)

variable (check : SchemeTest) (ok : SchemeTestCorrect check) (flat : LinearSubsetFlat)
    (A : SourceAutomaton) (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A)) (S : Finset (Fin A.stateCount))

def pairSeen (B : Nat) (i j : Fin (CanonicalProfileCount A.stateCount)) : Bool :=
  (List.range (B+1)).any fun n =>
    pairCovered (schemeProbe check n) A f hf available S i j

def allPairsCertified (B : Nat) : Bool :=
  let tags := eligibleACTags A f available
  decide (∀ i ∈ tags, ∀ j ∈ tags, pairSeen check A f hf available S B i j = true)

include ok in
theorem allPairsCertified_sound (B : Nat)
    (h : allPairsCertified check A f hf available S B = true) :
    ¬ ACCanonicalFlagCandidate A f hf available S := by
  rw [acCanonicalFlagCandidate_iff_not_coefficientCoverage]
  apply not_not_intro
  simp only [allPairsCertified, pairSeen, decide_eq_true_eq, List.any_eq_true] at h
  intro i hi j hj counts
  obtain ⟨n, _, hn⟩ := h i hi j hj
  unfold pairCovered at hn
  have reach := schemeProbe_sound check ok _ _ _ _ _ _ _ n hn counts
  rw [selectedPeriod_sum, eligiblePeriod_sum] at reach
  exact reach

include ok flat in
theorem allPairsCertified_complete
    (h : ¬ ACCanonicalFlagCandidate A f hf available S) :
    ∃ B, allPairsCertified check A f hf available S B = true := by
  classical
  rw [acCanonicalFlagCandidate_iff_not_coefficientCoverage, not_not] at h
  let tags := eligibleACTags A f available
  have hp : ∀ i : ↥tags, ∀ j : ↥tags, ∃ n,
      pairCovered (schemeProbe check n) A f hf available S i j = true := by
    intro i j
    unfold pairCovered
    apply schemeProbe_complete check ok flat
    intro counts
    rw [selectedPeriod_sum, eligiblePeriod_sum]
    exact h i i.property j j.property counts
  choose cert valid using hp
  let bound := fun i => Finset.univ.sup (cert i)
  refine ⟨Finset.univ.sup bound, ?_⟩
  simp only [allPairsCertified, pairSeen, decide_eq_true_eq, List.any_eq_true]
  intro i hi j hj
  let u : ↥tags := ⟨i, hi⟩
  let v : ↥tags := ⟨j, hj⟩
  refine ⟨cert u v, List.mem_range.mpr (Nat.lt_succ_of_le ?_), valid u v⟩
  exact (Finset.le_sup (f := cert u) (Finset.mem_univ v)).trans
    (Finset.le_sup (f := bound) (Finset.mem_univ u))

def stopTrial (B : Nat) : Bool :=
  boundedACFlag B A f hf available S || allPairsCertified check A f hf available S B

include ok flat in
theorem stopTrial_exists : ∃ B, stopTrial check A f hf available S B = true := by
  by_cases h : ACCanonicalFlagCandidate A f hf available S
  · obtain ⟨N, hn⟩ := boundedACFlag_eventually A f hf available S
    exact ⟨N, Bool.or_eq_true_iff.mpr (.inl ((hn N le_rfl).mpr h))⟩
  · obtain ⟨B, hb⟩ := allPairsCertified_complete check ok flat A f hf available S h
    exact ⟨B, Bool.or_eq_true_iff.mpr (.inr hb)⟩

/-- A terminating search, with the termination assumptions passed as proofs. -/
def searchFlag (test : SchemeTest) (ht : SchemeTestCorrect test)
    (hl : LinearSubsetFlat) (a : SourceAutomaton)
    (g : Fin a.signature.symbolCount) (hg : a.signature.isAC g = true)
    (U : Finset (SourceFlag a)) (T : Finset (Fin a.stateCount)) : Bool :=
  boundedACFlag (Nat.find (stopTrial_exists test ht hl a g hg U T)) a g hg U T

include ok flat in
theorem searchFlag_correct :
    searchFlag check ok flat A f hf available S = true ↔
      ACCanonicalFlagCandidate A f hf available S := by
  unfold searchFlag
  constructor
  · apply boundedACFlag_sound
  · intro h
    have hs := Nat.find_spec (stopTrial_exists check ok flat A f hf available S)
    rcases Bool.or_eq_true_iff.mp hs with found | covered
    · exact found
    · exact (allPairsCertified_sound check ok A f hf available S _ covered h).elim

def universalBySearch (test : SchemeTest) (ht : SchemeTestCorrect test)
    (hl : LinearSubsetFlat) (a : SourceAutomaton) : Bool :=
  flaggedUniversalBool a
    (saturationRound (sourceFlagTransferWithAC a (searchFlag test ht hl a))
      (a.signature.symbolCount * 2 ^ a.stateCount))

include ok flat in
theorem universalBySearch_correct :
    universalBySearch check ok flat A = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t :=
  sourceSaturationWithAC_decides_original A (searchFlag check ok flat A)
    (searchFlag_correct check ok flat A)

#print axioms schemeProbe_sound
#print axioms allPairsCertified_sound
#print axioms stopTrial_exists
#print axioms universalBySearch_correct

end RTA101
