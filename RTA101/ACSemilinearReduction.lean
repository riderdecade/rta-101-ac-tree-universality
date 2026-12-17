import RTA101.ACTransferAssembly
import RTA101.ReverseInitPetri

/-! Exact semilinear-domain reduction for the original AC transfer candidate.
This module does not decide unbounded VAS reachability containment. -/

namespace RTA101

def eligibleACTag (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A))
    (tag : Fin (CanonicalProfileCount A.stateCount)) : Prop :=
  ∃ g : Fin A.signature.symbolCount,
    g ≠ f ∧ (g, canonicalProfileDecode A.stateCount tag) ∈ available

def eligibleACTags (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A)) :
    Finset (Fin (CanonicalProfileCount A.stateCount)) := by
  letI : DecidableEq (SourceFlag A) := inferInstance
  letI : DecidablePred (eligibleACTag A f available) := by
    intro tag
    unfold eligibleACTag
    infer_instance
  exact Finset.univ.filter (eligibleACTag A f available)

theorem mem_eligibleACTags (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A))
    (tag : Fin (CanonicalProfileCount A.stateCount)) :
    tag ∈ eligibleACTags A f available ↔
      eligibleACTag A f available tag := by
  simp [eligibleACTags]

def EligiblePureTagMarking (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    Prop :=
  ∃ tags : List (Fin (CanonicalProfileCount A.stateCount)),
    2 ≤ tags.length ∧
    (∀ tag ∈ tags, tag ∈ eligibleACTags A f available) ∧
    m = tagListMarking tags

def EligibleTagPairLinearUnion (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    Prop :=
  ∃ i ∈ eligibleACTags A f available,
    ∃ j ∈ eligibleACTags A f available,
      ∃ rest : List (Fin (CanonicalProfileCount A.stateCount)),
        (∀ tag ∈ rest, tag ∈ eligibleACTags A f available) ∧
        m = unitMarking (tagPlace (q := A.stateCount) i) +
          unitMarking (tagPlace (q := A.stateCount) j) +
          tagListMarking rest

theorem eligiblePureTagMarking_iff_pairLinearUnion (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    EligiblePureTagMarking A f available m ↔
      EligibleTagPairLinearUnion A f available m := by
  constructor
  · rintro ⟨tags, hlength, heligible, rfl⟩
    cases tags with
    | nil => simp at hlength
    | cons i tail =>
        cases tail with
        | nil => simp at hlength
        | cons j rest =>
            refine ⟨i, heligible i (by simp), j,
              heligible j (by simp), rest, ?_, ?_⟩
            · intro tag htag
              exact heligible tag (by simp [htag])
            · rw [tagListMarking_cons, tagListMarking_cons, add_assoc]
  · rintro ⟨i, hi, j, hj, rest, hrest, hm⟩
    refine ⟨i :: j :: rest, by simp, ?_, ?_⟩
    · intro tag htag
      simp only [List.mem_cons] at htag
      rcases htag with rfl | rfl | htag
      · exact hi
      · exact hj
      · exact hrest tag htag
    · rw [tagListMarking_cons, tagListMarking_cons]
      simpa only [add_assoc] using hm

def canonicalBadPreStar (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (S : Finset (Fin A.stateCount))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    Prop :=
  ∃ q : Fin A.stateCount, q ∉ S ∧
    Reach (ACPetriStep (A.canonicalACRuleBoolCode f hf).toRules) m
      (unitMarking (statePlace (a := CanonicalProfileCount A.stateCount) q))

theorem acCanonicalFlagCandidate_iff_not_semilinear_subset (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount)) :
    ACCanonicalFlagCandidate A f hf available S ↔
      ¬ {m | EligibleTagPairLinearUnion A f available m} ⊆
        {m | canonicalBadPreStar A f hf S m} := by
  simp only [Set.not_subset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨tags, hlength, hflags, hno⟩
    refine ⟨tagListMarking tags, ?_, ?_⟩
    · apply (eligiblePureTagMarking_iff_pairLinearUnion A f available _).mp
      refine ⟨tags, hlength, ?_, rfl⟩
      intro tag htag
      exact (mem_eligibleACTags A f available tag).mpr (hflags tag htag)
    · rintro ⟨q, hq, hreach⟩
      exact hno q hq hreach
  · rintro ⟨m, hm, hnot⟩
    obtain ⟨tags, hlength, heligible, heq⟩ :=
      (eligiblePureTagMarking_iff_pairLinearUnion A f available m).mpr hm
    subst m
    refine ⟨tags, hlength, ?_, ?_⟩
    · intro tag htag
      exact (mem_eligibleACTags A f available tag).mp
        (heligible tag htag)
    · intro q hq hreach
      exact hnot ⟨q, hq, hreach⟩

def canonicalBadStatesList (A : SourceAutomaton)
    (S : Finset (Fin A.stateCount)) : List (Fin A.stateCount) :=
  (List.finRange A.stateCount).filter fun q => q ∉ S

theorem mem_canonicalBadStatesList (A : SourceAutomaton)
    (S : Finset (Fin A.stateCount)) (q : Fin A.stateCount) :
    q ∈ canonicalBadStatesList A S ↔ q ∉ S := by
  simp [canonicalBadStatesList]

def canonicalBadTarget (A : SourceAutomaton)
    (S : Finset (Fin A.stateCount))
    (j : Fin (canonicalBadStatesList A S).length) :
    Marking (CanonicalProfileCount A.stateCount + A.stateCount) :=
  unitMarking (statePlace (a := CanonicalProfileCount A.stateCount)
    ((canonicalBadStatesList A S).get j))

theorem canonicalBadPreStar_iff_reversePetri (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (S : Finset (Fin A.stateCount))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    canonicalBadPreStar A f hf S m ↔
      ∃ q : Fin A.stateCount, q ∉ S ∧
        Reach (PetriStep (fun i => reverseRule
            ((A.canonicalACRuleBoolCode f hf).ruleAt i)))
          (unitMarking (statePlace
            (a := CanonicalProfileCount A.stateCount) q)) m := by
  let c := A.canonicalACRuleBoolCode f hf
  constructor
  · rintro ⟨q, hq, hreach⟩
    refine ⟨q, hq, ?_⟩
    exact (petriReach_reverse_iff c.ruleAt m _).mp
      ((c.petriReach_iff_acPetriReach m _).mpr hreach)
  · rintro ⟨q, hq, hreach⟩
    refine ⟨q, hq, ?_⟩
    exact (c.petriReach_iff_acPetriReach m _).mp
      ((petriReach_reverse_iff c.ruleAt m _).mpr hreach)

theorem canonicalReverseRule_positive (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (i : Fin (A.canonicalACRuleBoolCode f hf).ruleList.length) :
    ∃ p : Fin (CanonicalProfileCount A.stateCount + A.stateCount),
      0 < (reverseRule ((A.canonicalACRuleBoolCode f hf).ruleAt i)).input p := by
  let c := A.canonicalACRuleBoolCode f hf
  have hmem : c.ruleAt i ∈ c.ruleList :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  obtain ⟨kind, _, heq⟩ := (c.mem_ruleList_iff_exists_kind _).mp hmem
  rw [← heq]
  cases kind with
  | atom tag q =>
      refine ⟨statePlace (a := CanonicalProfileCount A.stateCount) q, ?_⟩
      simp [reverseRule, ACRuleKind.asPetri, atomRule, unitMarking]
  | epsilon q s =>
      refine ⟨statePlace (a := CanonicalProfileCount A.stateCount) s, ?_⟩
      simp [reverseRule, ACRuleKind.asPetri, epsilonRule, unitMarking]
  | contract q s out =>
      refine ⟨statePlace (a := CanonicalProfileCount A.stateCount) out, ?_⟩
      simp [reverseRule, ACRuleKind.asPetri, contractRule, unitMarking]
  | relabel q s out₁ out₂ =>
      refine ⟨statePlace (a := CanonicalProfileCount A.stateCount) out₁, ?_⟩
      simp [reverseRule, ACRuleKind.asPetri, relabelRule,
        unitMarking, Pi.add_apply]

theorem canonicalBadPreStar_iff_initializedVAS (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (S : Finset (Fin A.stateCount))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    canonicalBadPreStar A f hf S m ↔
      Reach (DStep
        (initRuleAt
          (fun i => reverseRule
            ((A.canonicalACRuleBoolCode f hf).ruleAt i))
          (canonicalBadTarget A S)))
        (readyVec (initStart
          (CanonicalProfileCount A.stateCount + A.stateCount)))
        (readyVec (initSelected m)) := by
  rw [canonicalBadPreStar_iff_reversePetri]
  rw [initDisplacementReach_selected_iff
    (fun i => reverseRule ((A.canonicalACRuleBoolCode f hf).ruleAt i))
    (canonicalBadTarget A S) (canonicalReverseRule_positive A f hf)]
  constructor
  · rintro ⟨q, hq, hreach⟩
    have hmem : q ∈ canonicalBadStatesList A S :=
      (mem_canonicalBadStatesList A S q).mpr hq
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
    refine ⟨idx, ?_⟩
    simpa only [canonicalBadTarget, hidx] using hreach
  · rintro ⟨idx, hreach⟩
    let q := (canonicalBadStatesList A S).get idx
    refine ⟨q, (mem_canonicalBadStatesList A S q).mp ?_, ?_⟩
    · exact List.mem_iff_get.mpr ⟨idx, rfl⟩
    · exact hreach

def canonicalInitializedVASReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (S : Finset (Fin A.stateCount))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    Prop :=
  Reach (DStep
    (initRuleAt
      (fun i => reverseRule
        ((A.canonicalACRuleBoolCode f hf).ruleAt i))
      (canonicalBadTarget A S)))
    (readyVec (initStart
      (CanonicalProfileCount A.stateCount + A.stateCount)))
    (readyVec (initSelected m))

theorem acCanonicalFlagCandidate_iff_not_initializedVAS_semilinear_subset
    (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount)) :
    ACCanonicalFlagCandidate A f hf available S ↔
      ¬ {m | EligibleTagPairLinearUnion A f available m} ⊆
        {m | canonicalInitializedVASReach A f hf S m} := by
  rw [acCanonicalFlagCandidate_iff_not_semilinear_subset]
  constructor
  · intro h hsubset
    apply h
    intro m hm
    exact (canonicalBadPreStar_iff_initializedVAS A f hf S m).mpr
      (hsubset hm)
  · intro h hsubset
    apply h
    intro m hm
    exact (canonicalBadPreStar_iff_initializedVAS A f hf S m).mp
      (hsubset hm)

#print axioms eligiblePureTagMarking_iff_pairLinearUnion
#print axioms acCanonicalFlagCandidate_iff_not_semilinear_subset
#print axioms canonicalBadPreStar_iff_initializedVAS
#print axioms acCanonicalFlagCandidate_iff_not_initializedVAS_semilinear_subset

end RTA101
