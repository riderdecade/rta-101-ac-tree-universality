import RTA101.FlatEndpoint
import RTA101.ACSemilinearReduction

/-! A finite family of flat VAS path schemes over a finite union of linear sets.
This is an exact arithmetic coverage certificate, with no completeness claim
that such a certificate exists for every reachable semilinear set. -/

namespace RTA101

structure LinearVASComponent (d k : Nat) where
  base : VMarking d k
  periods : List (VMarking d k)

def linearVASPeriodSum {d k : Nat}
    (periods : List (VMarking d k))
    (counts : Fin periods.length → Nat) : VMarking d k :=
  ∑ i, counts i • periods.get i

def LinearVASComponent.Member {d k : Nat}
    (c : LinearVASComponent d k) (x : VMarking d k) : Prop :=
  ∃ counts : Fin c.periods.length → Nat,
    x = c.base + linearVASPeriodSum c.periods counts

def SemilinearVASTarget {d k : Nat}
    (components : List (LinearVASComponent d k))
    (x : VMarking d k) : Prop :=
  ∃ c ∈ components, c.Member x

def FlatSchemeFamilyCoverage {d k : Nat}
    (rules : Fin k → PetriRule d)
    (start : VMarking d k)
    (components : List (LinearVASComponent d k))
    (schemes : List (List (List (SplitAction k)))) : Prop :=
  ∀ x, SemilinearVASTarget components x →
    ∃ ws ∈ schemes, FlatSchemeRun rules ws start x

def EndpointCoverageArithmetic {d k : Nat}
    (rules : Fin k → PetriRule d)
    (start : VMarking d k)
    (components : List (LinearVASComponent d k))
    (schemes : List (List (List (SplitAction k)))) : Prop :=
  ∀ c ∈ components,
    ∀ counts : Fin c.periods.length → Nat,
      ∃ ws ∈ schemes,
        EndpointScheme rules ws start
          (c.base + linearVASPeriodSum c.periods counts)

theorem flatSchemeFamilyCoverage_iff_endpointArithmetic {d k : Nat}
    (rules : Fin k → PetriRule d)
    (start : VMarking d k)
    (components : List (LinearVASComponent d k))
    (schemes : List (List (List (SplitAction k)))) :
    FlatSchemeFamilyCoverage rules start components schemes ↔
      EndpointCoverageArithmetic rules start components schemes := by
  constructor
  · intro h c hc counts
    obtain ⟨ws, hws, hrun⟩ := h _
      ⟨c, hc, counts, rfl⟩
    exact ⟨ws, hws,
      (flatSchemeRun_iff_endpointScheme rules ws _ _).mp hrun⟩
  · intro h x ⟨c, hc, counts, hx⟩
    subst x
    obtain ⟨ws, hws, harith⟩ := h c hc counts
    exact ⟨ws, hws,
      (flatSchemeRun_iff_endpointScheme rules ws _ _).mpr harith⟩

theorem endpointArithmetic_sound_reach {d k : Nat}
    (rules : Fin k → PetriRule d)
    (start : VMarking d k)
    (components : List (LinearVASComponent d k))
    (schemes : List (List (List (SplitAction k))))
    (h : EndpointCoverageArithmetic rules start components schemes) :
    ∀ x, SemilinearVASTarget components x →
      Reach (DStep rules) start x := by
  intro x hx
  obtain ⟨ws, _, hrun⟩ :=
    (flatSchemeFamilyCoverage_iff_endpointArithmetic rules start
      components schemes).mpr h x hx
  exact flatSchemeRun_reach rules hrun

def tagCoefficientMarking {a q : Nat}
    (eligible : Finset (Fin a)) (counts : Fin a → Nat) :
    Marking (a + q) :=
  ∑ tag ∈ eligible, counts tag •
    unitMarking (tagPlace (q := q) tag)

theorem tagCoefficientMarking_tag {a q : Nat}
    (eligible : Finset (Fin a)) (counts : Fin a → Nat)
    (tag : Fin a) :
    tagCoefficientMarking (q := q) eligible counts (tagPlace tag) =
      if tag ∈ eligible then counts tag else 0 := by
  simp [tagCoefficientMarking, Finset.sum_apply,
    unitMarking, tagPlace, Fin.castAdd_inj]

theorem tagCoefficientMarking_state {a q : Nat}
    (eligible : Finset (Fin a)) (counts : Fin a → Nat)
    (state : Fin q) :
    tagCoefficientMarking eligible counts (statePlace state) = 0 := by
  have hdisj (i : Fin a) :
      statePlace (a := a) state ≠ tagPlace (q := q) i := by
    intro h
    have hv := congrArg Fin.val h
    simp [statePlace, tagPlace] at hv
    omega
  simp [tagCoefficientMarking, Finset.sum_apply,
    unitMarking, hdisj]

theorem tagListMarking_eq_coefficientMarking {a q : Nat}
    (eligible : Finset (Fin a)) (tags : List (Fin a))
    (hvalid : ∀ tag ∈ tags, tag ∈ eligible) :
    tagListMarking (q := q) tags =
      tagCoefficientMarking eligible (fun tag => tags.count tag) := by
  funext p
  obtain ⟨z, rfl⟩ :=
    (finSumFinEquiv : Fin a ⊕ Fin q ≃ Fin (a + q)).surjective p
  cases z with
  | inl tag =>
      change tagListMarking tags (tagPlace tag) =
        tagCoefficientMarking eligible (fun i => tags.count i)
          (tagPlace tag)
      rw [tagListMarking_tag_count, tagCoefficientMarking_tag]
      by_cases htag : tag ∈ eligible
      · simp [htag]
      · have hnot : tag ∉ tags := by
          intro ht
          exact htag (hvalid tag ht)
        simp [htag, List.count_eq_zero_of_not_mem hnot]
  | inr state =>
      change tagListMarking tags (statePlace state) =
        tagCoefficientMarking eligible (fun i => tags.count i)
          (statePlace state)
      rw [tagListMarking_state_zero, tagCoefficientMarking_state]

theorem coefficientMarking_has_eligible_occurrences {a q : Nat}
    (eligible : Finset (Fin a)) (counts : Fin a → Nat) :
    ∃ tags : List (Fin a),
      (∀ tag ∈ tags, tag ∈ eligible) ∧
      tagCoefficientMarking (q := q) eligible counts =
        tagListMarking tags := by
  let m : Marking (a + q) := tagCoefficientMarking eligible counts
  let tags := tagOccurrenceList m
  have hstate : ∀ state : Fin q, m (statePlace state) = 0 := by
    intro state
    exact tagCoefficientMarking_state eligible counts state
  have heq : m = tagListMarking tags :=
    pure_tag_marking_eq_occurrence_list m hstate
  refine ⟨tags, ?_, heq⟩
  intro tag htag
  by_contra hnot
  have hpos : 0 < tags.count tag := List.count_pos_iff.mpr htag
  rw [tagOccurrenceList_count] at hpos
  change 0 < tagCoefficientMarking eligible counts (tagPlace tag) at hpos
  rw [tagCoefficientMarking_tag] at hpos
  simp [hnot] at hpos

def EligibleTagPairCoefficient (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    Prop :=
  ∃ i ∈ eligibleACTags A f available,
    ∃ j ∈ eligibleACTags A f available,
      ∃ counts : Fin (CanonicalProfileCount A.stateCount) → Nat,
        m = unitMarking (tagPlace (q := A.stateCount) i) +
          unitMarking (tagPlace (q := A.stateCount) j) +
          tagCoefficientMarking (eligibleACTags A f available) counts

theorem eligibleTagPairLinearUnion_iff_coefficients (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (available : Finset (SourceFlag A))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) :
    EligibleTagPairLinearUnion A f available m ↔
      EligibleTagPairCoefficient A f available m := by
  constructor
  · rintro ⟨i, hi, j, hj, rest, hrest, hm⟩
    refine ⟨i, hi, j, hj, (fun tag => rest.count tag), ?_⟩
    rw [← tagListMarking_eq_coefficientMarking
      (eligibleACTags A f available) rest hrest]
    exact hm
  · rintro ⟨i, hi, j, hj, counts, hm⟩
    obtain ⟨rest, hrest, hmark⟩ :=
      coefficientMarking_has_eligible_occurrences
        (eligibleACTags A f available) counts
    refine ⟨i, hi, j, hj, rest, hrest, ?_⟩
    rw [← hmark]
    exact hm

def ACCoefficientCoverage (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount)) : Prop :=
  ∀ i ∈ eligibleACTags A f available,
    ∀ j ∈ eligibleACTags A f available,
      ∀ counts : Fin (CanonicalProfileCount A.stateCount) → Nat,
        canonicalInitializedVASReach A f hf S
          (unitMarking (tagPlace (q := A.stateCount) i) +
            unitMarking (tagPlace (q := A.stateCount) j) +
            tagCoefficientMarking (eligibleACTags A f available) counts)

theorem acCanonicalFlagCandidate_iff_not_coefficientCoverage
    (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount)) :
    ACCanonicalFlagCandidate A f hf available S ↔
      ¬ ACCoefficientCoverage A f hf available S := by
  rw [acCanonicalFlagCandidate_iff_not_initializedVAS_semilinear_subset]
  constructor
  · intro h hcover
    apply h
    intro m hm
    obtain ⟨i, hi, j, hj, counts, rfl⟩ :=
      (eligibleTagPairLinearUnion_iff_coefficients A f available m).mp hm
    exact hcover i hi j hj counts
  · intro h hcover
    apply h
    intro i hi j hj counts
    apply hcover
    exact (eligibleTagPairLinearUnion_iff_coefficients A f available _).mpr
      ⟨i, hi, j, hj, counts, rfl⟩

def canonicalInitializedRules (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (S : Finset (Fin A.stateCount)) :
    Fin ((A.canonicalACRuleBoolCode f hf).ruleList.length +
      (canonicalBadStatesList A S).length) →
      PetriRule ((CanonicalProfileCount A.stateCount + A.stateCount) + 1) :=
  initRuleAt
    (fun i => reverseRule ((A.canonicalACRuleBoolCode f hf).ruleAt i))
    (canonicalBadTarget A S)

abbrev CanonicalACSchemeFamily (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (S : Finset (Fin A.stateCount)) :=
  List (List (List (SplitAction
    ((A.canonicalACRuleBoolCode f hf).ruleList.length +
      (canonicalBadStatesList A S).length))))

def ACFlatEndpointCoverage (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount))
    (schemes : CanonicalACSchemeFamily A f hf S) : Prop :=
  ∀ i ∈ eligibleACTags A f available,
    ∀ j ∈ eligibleACTags A f available,
      ∀ counts : Fin (CanonicalProfileCount A.stateCount) → Nat,
        ∃ ws ∈ schemes,
          EndpointScheme (canonicalInitializedRules A f hf S) ws
            (readyVec (initStart
              (CanonicalProfileCount A.stateCount + A.stateCount)))
            (readyVec (initSelected
              (unitMarking (tagPlace (q := A.stateCount) i) +
                unitMarking (tagPlace (q := A.stateCount) j) +
                tagCoefficientMarking
                  (eligibleACTags A f available) counts)))

theorem acFlatEndpointCoverage_sound (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount))
    (schemes : CanonicalACSchemeFamily A f hf S)
    (hcoverage : ACFlatEndpointCoverage A f hf available S schemes) :
    ACCoefficientCoverage A f hf available S := by
  intro i hi j hj counts
  obtain ⟨ws, _, hendpoint⟩ := hcoverage i hi j hj counts
  have hrun := (flatSchemeRun_iff_endpointScheme
    (canonicalInitializedRules A f hf S) ws _ _).mpr hendpoint
  have hreach := flatSchemeRun_reach
    (canonicalInitializedRules A f hf S) hrun
  simpa [canonicalInitializedVASReach, canonicalInitializedRules] using hreach

theorem acFlatEndpointCoverage_implies_no_candidate (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount))
    (schemes : CanonicalACSchemeFamily A f hf S)
    (hcoverage : ACFlatEndpointCoverage A f hf available S schemes) :
    ¬ ACCanonicalFlagCandidate A f hf available S := by
  intro hc
  exact (acCanonicalFlagCandidate_iff_not_coefficientCoverage
    A f hf available S).mp hc
      (acFlatEndpointCoverage_sound A f hf available S schemes hcoverage)

#print axioms flatSchemeFamilyCoverage_iff_endpointArithmetic
#print axioms endpointArithmetic_sound_reach
#print axioms tagListMarking_eq_coefficientMarking
#print axioms coefficientMarking_has_eligible_occurrences
#print axioms eligibleTagPairLinearUnion_iff_coefficients
#print axioms acCanonicalFlagCandidate_iff_not_coefficientCoverage
#print axioms acFlatEndpointCoverage_sound
#print axioms acFlatEndpointCoverage_implies_no_candidate

end RTA101
