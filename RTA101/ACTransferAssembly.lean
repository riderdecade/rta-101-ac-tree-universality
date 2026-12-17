import RTA101.ACFlagSoundness
import RTA101.ACFlagCompleteness
import RTA101.OrdinaryTransferStep
import RTA101.FlagFixedPoint

/-! AC transfer and finite saturation interfaces over the original source model. -/

namespace RTA101

def ACCanonicalFlagCandidate (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (S : Finset (Fin A.stateCount)) : Prop :=
  ∃ tags : List (Fin (CanonicalProfileCount A.stateCount)),
    2 ≤ tags.length ∧
    (∀ tag ∈ tags, ∃ g : Fin A.signature.symbolCount,
      g ≠ f ∧ (g, canonicalProfileDecode A.stateCount tag) ∈ available) ∧
    ACNoBadSingleton A f hf S (tagListMarking tags)

theorem acCanonicalFlagCandidate_complete (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (t : GroundTerm A.signature) (ht : groundRoot t = f)
    (available : Finset (SourceFlag A))
    (hsmaller : ∀ u : GroundTerm A.signature,
      groundHeight u < groundHeight t →
        (groundRoot u, exactGroundProfile A u) ∈ available)
    (S : Finset (Fin A.stateCount))
    (hbound : ∀ q, SourceOut A t q → q ∈ S) :
    ACCanonicalFlagCandidate A f hf available S := by
  obtain ⟨tags, hlen, hflags, _, hno⟩ :=
    ac_flag_complete_ground A f hf t ht available hsmaller S hbound
  exact ⟨tags, hlen, hflags, hno⟩

theorem acRuleReach_map_tags (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a b : Nat}
    (small : Fin a → Finset (Fin A.stateCount))
    (large : Fin b → Finset (Fin A.stateCount))
    (encode : Fin a → Fin b)
    (hsub : ∀ i, small i ⊆ large (encode i))
    (m n : Multiset (Fin a ⊕ Fin A.stateCount))
    (h : Reach (ACPetriStep (A.acRuleBoolCode f hf small).toRules)
      (countMarking m) (countMarking n)) :
    Reach (ACPetriStep (A.acRuleBoolCode f hf large).toRules)
      (countMarking (m.map (mapAtomToken encode)))
      (countMarking (n.map (mapAtomToken encode))) := by
  have hm := (multisetReach_iff_petriReach
    (A.acRuleBoolCode f hf small).toRules m n).mpr h
  have hatom : ∀ i q,
      (A.acRuleBoolCode f hf small).toRules.atomOut i q →
      (A.acRuleBoolCode f hf large).toRules.atomOut (encode i) q := by
    intro i q hi
    exact (A.acRuleBoolCode_atom_iff f hf large (encode i) q).mpr
      (hsub i ((A.acRuleBoolCode_atom_iff f hf small i q).mp hi))
  have hepsilon : ∀ i j,
      (A.acRuleBoolCode f hf small).toRules.epsilon i j →
      (A.acRuleBoolCode f hf large).toRules.epsilon i j := by
    intro i j hi
    exact (A.acRuleBoolCode_epsilon_iff f hf large i j).mpr
      ((A.acRuleBoolCode_epsilon_iff f hf small i j).mp hi)
  have hcontract : ∀ i j out,
      (A.acRuleBoolCode f hf small).toRules.contract i j out →
      (A.acRuleBoolCode f hf large).toRules.contract i j out := by
    intro i j out hi
    exact (A.acRuleBoolCode_contract_iff f hf large i j out).mpr
      ((A.acRuleBoolCode_contract_iff f hf small i j out).mp hi)
  have hrelabel : ∀ i j out₁ out₂,
      (A.acRuleBoolCode f hf small).toRules.relabel i j out₁ out₂ →
      (A.acRuleBoolCode f hf large).toRules.relabel i j out₁ out₂ := by
    intro i j out₁ out₂ hi
    exact (A.acRuleBoolCode_relabel_iff f hf large i j out₁ out₂).mpr
      ((A.acRuleBoolCode_relabel_iff f hf small i j out₁ out₂).mp hi)
  exact multisetReach_to_petriReach _
    (acMultisetReach_map encode hatom hepsilon hcontract hrelabel hm)

theorem acCanonicalFlagCandidate_sound (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (havailable : ∀ flag ∈ available, SourceFlagTrue A flag.1 flag.2)
    (S : Finset (Fin A.stateCount))
    (hcandidate : ACCanonicalFlagCandidate A f hf available S) :
    SourceFlagTrue A f S := by
  classical
  obtain ⟨tags, hlen, hflags, hno⟩ := hcandidate
  have hs (i : Fin tags.length) :
      ∃ g : Fin A.signature.symbolCount,
        g ≠ f ∧ (g, canonicalProfileDecode A.stateCount (tags.get i)) ∈
          available :=
    hflags (tags.get i) (List.get_mem tags i)
  choose g hg using hs
  let selected : Fin tags.length → ACUpperFlag A f := fun i =>
    { root := g i
      bound := canonicalProfileDecode A.stateCount (tags.get i)
      root_ne := (hg i).1
      semantic := havailable _ (hg i).2 }
  have htest : ACFlagTestProp A f hf
      (fun i => (selected i).bound) S := by
    refine ⟨List.finRange tags.length, by simpa using hlen, ?_⟩
    intro q hq hr
    have hr' : Reach (ACPetriStep
        (A.acRuleBoolCode f hf (fun i => (selected i).bound)).toRules)
        (countMarking (occurrenceStart (n := tags.length)
          (q := A.stateCount)))
        (countMarking ({Sum.inr q} : Multiset
          (Fin tags.length ⊕ Fin A.stateCount))) := by
      simpa [occurrenceStart, tagListMarking,
        countMarking_singleton, tokenPlace, statePlace] using hr
    have hmap := acRuleReach_map_tags A f hf
      (fun i => (selected i).bound)
      (canonicalProfileDecode A.stateCount)
      tags.get (by intro i; exact Finset.Subset.rfl)
      (occurrenceStart (n := tags.length) (q := A.stateCount))
      ({Sum.inr q} : Multiset (Fin tags.length ⊕ Fin A.stateCount)) hr'
    rw [occurrenceStart_map_chosen] at hmap
    have hmap' : Reach (ACPetriStep
        (A.canonicalACRuleBoolCode f hf).toRules)
        (tagListMarking tags)
        (unitMarking (statePlace
          (a := CanonicalProfileCount A.stateCount) q)) := by
      simpa [SourceAutomaton.canonicalACRuleBoolCode, mapAtomToken,
        countMarking_singleton, tokenPlace, statePlace] using hmap
    exact hno q hq hmap'
  exact ACFlagTestProp.sound A f hf selected S htest

theorem acCanonicalFlagCandidate_iff_sourceFlag (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A))
    (havailable : ∀ flag ∈ available, SourceFlagTrue A flag.1 flag.2)
    (hexact : ∀ t : GroundTerm A.signature,
      (groundRoot t, exactGroundProfile A t) ∈ available)
    (S : Finset (Fin A.stateCount)) :
    ACCanonicalFlagCandidate A f hf available S ↔ SourceFlagTrue A f S := by
  constructor
  · exact acCanonicalFlagCandidate_sound A f hf available havailable S
  · rintro ⟨args, hbound⟩
    apply acCanonicalFlagCandidate_complete A f hf (.node f args) rfl
      available
    · intro u _
      exact hexact u
    · exact hbound

def sourceFlagTransferWithAC (A : SourceAutomaton)
    (acTest : (f : Fin A.signature.symbolCount) →
      A.signature.isAC f = true →
      Finset (SourceFlag A) → Finset (Fin A.stateCount) → Bool)
    (available : Finset (SourceFlag A)) : Finset (SourceFlag A) :=
  available ∪ Finset.univ.filter (fun flag =>
    if hf : A.signature.isAC flag.1 = true then
      acTest flag.1 hf available flag.2 = true
    else ordinaryTransferBool A flag.1 available flag.2 = true)

theorem sourceFlagTransferWithAC_extensive (A : SourceAutomaton)
    (acTest : (f : Fin A.signature.symbolCount) →
      A.signature.isAC f = true →
      Finset (SourceFlag A) → Finset (Fin A.stateCount) → Bool)
    (available : Finset (SourceFlag A)) :
    available ⊆ sourceFlagTransferWithAC A acTest available := by
  intro flag hflag
  exact Finset.mem_union.mpr (Or.inl hflag)

theorem sourceFlagTransferWithAC_sound (A : SourceAutomaton)
    (acTest : (f : Fin A.signature.symbolCount) →
      A.signature.isAC f = true →
      Finset (SourceFlag A) → Finset (Fin A.stateCount) → Bool)
    (hcorrect : ∀ f hf available S,
      acTest f hf available S = true ↔
        ACCanonicalFlagCandidate A f hf available S)
    (available : Finset (SourceFlag A))
    (havailable : available ⊆ semanticFlags A) :
    sourceFlagTransferWithAC A acTest available ⊆ semanticFlags A := by
  intro flag hflag
  rcases (Finset.mem_union.mp hflag) with hold | hnew
  · exact havailable hold
  have hnew' := (Finset.mem_filter.mp hnew).2
  rcases flag with ⟨f, S⟩
  apply (mem_semanticFlags A f S).mpr
  split at hnew'
  · rename_i hf
    apply acCanonicalFlagCandidate_sound A f hf available
    · intro pair hpair
      exact (mem_semanticFlags A pair.1 pair.2).mp (havailable hpair)
    · exact (hcorrect f hf available S).mp hnew'
  · rename_i hf
    apply ordinaryTransferBool_sound A f (Bool.eq_false_of_ne_true hf)
      available S
    · intro pair hpair
      exact (mem_semanticFlags A pair.1 pair.2).mp (havailable hpair)
    · exact hnew'

theorem sourceFlagTransferWithAC_fixed_complete (A : SourceAutomaton)
    (acTest : (f : Fin A.signature.symbolCount) →
      A.signature.isAC f = true →
      Finset (SourceFlag A) → Finset (Fin A.stateCount) → Bool)
    (hcorrect : ∀ f hf available S,
      acTest f hf available S = true ↔
        ACCanonicalFlagCandidate A f hf available S)
    (available : Finset (SourceFlag A))
    (hfixed : sourceFlagTransferWithAC A acTest available = available) :
    semanticFlags A ⊆ available := by
  have hterm : ∀ n : Nat, ∀ t : GroundTerm A.signature,
      groundHeight t = n →
      ∀ S : Finset (Fin A.stateCount),
        (∀ q, SourceOut A t q → q ∈ S) →
        (groundRoot t, S) ∈ available := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro t ht S hbound
        cases t with
        | node f args =>
            have hnew : (f, S) ∈ sourceFlagTransferWithAC A acTest
                available := by
              apply Finset.mem_union.mpr
              right
              apply Finset.mem_filter.mpr
              refine ⟨Finset.mem_univ _, ?_⟩
              by_cases hf : A.signature.isAC f = true
              · have hsmaller : ∀ u : GroundTerm A.signature,
                    groundHeight u < groundHeight (.node f args) →
                      (groundRoot u, exactGroundProfile A u) ∈ available := by
                  intro u hu
                  apply ih (groundHeight u) (by omega) u rfl
                    (exactGroundProfile A u)
                  intro q hq
                  exact (mem_exactGroundProfile A u q).mpr hq
                have hc := acCanonicalFlagCandidate_complete A f hf
                  (.node f args) rfl available hsmaller S hbound
                simpa [hf] using (hcorrect f hf available S).mpr hc
              · have hchild (i : Fin (A.signature.arity f)) :
                    (groundRoot (args i), exactGroundProfile A (args i)) ∈
                      available := by
                  have hlt := groundHeight_child_lt f args i
                  apply ih (groundHeight (args i)) (by omega) (args i) rfl
                    (exactGroundProfile A (args i))
                  intro q hq
                  exact (mem_exactGroundProfile A (args i) q).mpr hq
                have ho := ordinaryTransferBool_complete A f
                  (Bool.eq_false_of_ne_true hf) available args
                  (fun i => exactGroundProfile A (args i))
                  (by intro i p; exact mem_exactGroundProfile A (args i) p)
                  (by intro i; exact ⟨groundRoot (args i), hchild i⟩)
                  S hbound
                simpa [hf] using ho
            change (f, S) ∈ available
            simpa only [hfixed] using hnew
  intro flag hflag
  rcases flag with ⟨f, S⟩
  obtain ⟨args, hbound⟩ := (mem_semanticFlags A f S).mp hflag
  exact hterm (groundHeight (.node f args)) (.node f args) rfl S hbound

theorem sourceSaturationWithAC_exact (A : SourceAutomaton)
    (acTest : (f : Fin A.signature.symbolCount) →
      A.signature.isAC f = true →
      Finset (SourceFlag A) → Finset (Fin A.stateCount) → Bool)
    (hcorrect : ∀ f hf available S,
      acTest f hf available S = true ↔
        ACCanonicalFlagCandidate A f hf available S) :
    saturationRound (sourceFlagTransferWithAC A acTest)
        (A.signature.symbolCount * 2 ^ A.stateCount) =
      semanticFlags A := by
  apply saturation_exact_of_transfer A
    (sourceFlagTransferWithAC A acTest)
  · exact sourceFlagTransferWithAC_extensive A acTest
  · intro s hs
    exact sourceFlagTransferWithAC_sound A acTest hcorrect s hs
  · intro s hfixed
    exact sourceFlagTransferWithAC_fixed_complete A acTest hcorrect s hfixed

theorem sourceSaturationWithAC_decides_original (A : SourceAutomaton)
    (acTest : (f : Fin A.signature.symbolCount) →
      A.signature.isAC f = true →
      Finset (SourceFlag A) → Finset (Fin A.stateCount) → Bool)
    (hcorrect : ∀ f hf available S,
      acTest f hf available S = true ↔
        ACCanonicalFlagCandidate A f hf available S) :
    flaggedUniversalBool A
        (saturationRound (sourceFlagTransferWithAC A acTest)
          (A.signature.symbolCount * 2 ^ A.stateCount)) = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t := by
  rw [sourceSaturationWithAC_exact A acTest hcorrect]
  exact flaggedUniversalBool_correct_of_exact A (semanticFlags A)
    (by intro f B; exact mem_semanticFlags A f B)

#print axioms acRuleReach_map_tags
#print axioms acCanonicalFlagCandidate_sound
#print axioms acCanonicalFlagCandidate_iff_sourceFlag
#print axioms sourceFlagTransferWithAC_sound
#print axioms sourceFlagTransferWithAC_fixed_complete
#print axioms sourceSaturationWithAC_exact
#print axioms sourceSaturationWithAC_decides_original

end RTA101
