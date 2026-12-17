import RTA101.FlatSemilinearCoverage

/-!
An executable reduction of the original universality question to the generic
**single linear set** containment problem for a VAS. The call interface knows
nothing about signatures, profiles, or automata. Only its correctness is a
hypothesis. No containment algorithm or classical decision instance is added.

Each eligible pair supplies one base. There is a fixed finite collection of
periods: eligible tag units, with zeros in the other slots. The base carries
the ready token exactly once, and every period carries zero control tokens.
-/

namespace RTA101

/-- The oracle takes dimensions, a finite net in split-action VAS form, an
initial marking, a base and finitely many period vectors. -/
abbrev LinearVASOracle :=
  (d k r : Nat) → (Fin k → PetriRule d) → VMarking d k →
    VMarking d k → (Fin r → VMarking d k) → Bool

def LinearVASOracleCorrect (test : LinearVASOracle) : Prop :=
  ∀ (d k r : Nat) (rules : Fin k → PetriRule d)
    (start base : VMarking d k) (period : Fin r → VMarking d k),
    test d k r rules start base period = true ↔
      ∀ coeff : Fin r → Nat,
        Reach (DStep rules) start (base + ∑ i, coeff i • period i)

/-- Linear part of the affine embedding m ↦ readyVec (initSelected m). -/
def selectedPeriod {d k : Nat} (m : Marking d) : VMarking (d + 1) k
  | .inl i => initSelected m i
  | .inr _ => 0

theorem selectedPeriod_sum {d k r : Nat} (base : Marking d)
    (marks : Fin r → Marking d) (coeff : Fin r → Nat) :
    readyVec (k := k) (initSelected base) +
      (∑ i, coeff i • selectedPeriod (k := k) (marks i)) =
    readyVec (initSelected (base + ∑ i, coeff i • marks i)) := by
  funext z
  cases z with
  | inr c =>
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, selectedPeriod,
        smul_zero, Finset.sum_const_zero, add_zero]
      cases c <;> rfl
  | inl i =>
      cases i using Fin.cases with
      | zero =>
          simp [Pi.add_apply, Finset.sum_apply, selectedPeriod,
            readyVec, initSelected, initMarking]
      | succ j =>
          simp [Pi.add_apply, Finset.sum_apply, selectedPeriod,
            readyVec, initSelected, initMarking]

def eligiblePeriod {a q : Nat} (tags : Finset (Fin a)) (i : Fin a) : Marking (a + q) :=
  if i ∈ tags then unitMarking (tagPlace (q := q) i) else 0

theorem eligiblePeriod_sum {a q : Nat} (tags : Finset (Fin a)) (coeff : Fin a → Nat) :
    (∑ i, coeff i • eligiblePeriod (q := q) tags i) =
      tagCoefficientMarking tags coeff := by
  simp only [eligiblePeriod, smul_ite, smul_zero, ← Finset.sum_filter]
  simp [tagCoefficientMarking]

/-- All coverage queries for an AC symbol have exactly the same rules,
start and periods. They differ only in the two units in the base. -/
def pairCovered (test : LinearVASOracle) (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A)) (S : Finset (Fin A.stateCount))
    (i j : Fin (CanonicalProfileCount A.stateCount)) : Bool :=
  test _ _ (CanonicalProfileCount A.stateCount) (canonicalInitializedRules A f hf S)
    (readyVec (initStart (CanonicalProfileCount A.stateCount + A.stateCount)))
    (readyVec (initSelected (unitMarking (tagPlace (q := A.stateCount) i) +
      unitMarking (tagPlace (q := A.stateCount) j))))
    (fun t => selectedPeriod (eligiblePeriod (q := A.stateCount)
      (eligibleACTags A f available) t))

theorem pairCovered_iff (test : LinearVASOracle) (ok : LinearVASOracleCorrect test)
    (A : SourceAutomaton) (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true) (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount))
    (i j : Fin (CanonicalProfileCount A.stateCount)) :
    pairCovered test A f hf available S i j = true ↔
      ∀ counts : Fin (CanonicalProfileCount A.stateCount) → Nat,
        canonicalInitializedVASReach A f hf S
          (unitMarking (tagPlace (q := A.stateCount) i) +
            unitMarking (tagPlace (q := A.stateCount) j) +
            tagCoefficientMarking (eligibleACTags A f available) counts) := by
  unfold pairCovered
  rw [ok]
  apply forall_congr'
  intro counts
  rw [selectedPeriod_sum, eligiblePeriod_sum]
  rfl

/-- A flag exists when *some* eligible pair has a missing point. The two
indices may coincide. An empty eligible set therefore yields false. -/
def acTestViaLinearVAS (test : LinearVASOracle) (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A)) (S : Finset (Fin A.stateCount)) : Bool :=
  let tags := eligibleACTags A f available
  !(decide (∀ i ∈ tags, ∀ j ∈ tags, pairCovered test A f hf available S i j = true))

theorem acTestViaLinearVAS_correct (test : LinearVASOracle)
    (ok : LinearVASOracleCorrect test) (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A)) (S : Finset (Fin A.stateCount)) :
    acTestViaLinearVAS test A f hf available S = true ↔
      ACCanonicalFlagCandidate A f hf available S := by
  rw [acCanonicalFlagCandidate_iff_not_coefficientCoverage]
  simp only [acTestViaLinearVAS, Bool.not_eq_true', decide_eq_false_iff_not,
    ACCoefficientCoverage, pairCovered_iff test ok]

/-- This is a relative decision procedure. The parameter is exactly the
generic containment operation, with all AC-specific work implemented here. -/
def universalViaLinearVAS (test : LinearVASOracle) (A : SourceAutomaton) : Bool :=
  flaggedUniversalBool A
    (saturationRound (sourceFlagTransferWithAC A (acTestViaLinearVAS test A))
      (A.signature.symbolCount * 2 ^ A.stateCount))

theorem universalViaLinearVAS_correct (test : LinearVASOracle)
    (ok : LinearVASOracleCorrect test) (A : SourceAutomaton) :
    universalViaLinearVAS test A = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t :=
  sourceSaturationWithAC_decides_original A (acTestViaLinearVAS test A)
    (acTestViaLinearVAS_correct test ok A)

#print axioms selectedPeriod_sum
#print axioms eligiblePeriod_sum
#print axioms pairCovered_iff
#print axioms acTestViaLinearVAS_correct
#print axioms universalViaLinearVAS_correct

end RTA101
