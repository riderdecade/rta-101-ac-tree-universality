import RTA101.ProjectedCycle

/-!
For two selected runs related by an embedding, each gap in the longer run
projects to a closed walk.  The successive effects of these walks transport
the difference between the initial markings to the difference between the
final markings.  We never assume that an arbitrary graph walk can be lifted
to a VAS run with the same word.
-/

namespace RTA101

theorem boundedProject_eq_of_comparable {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {q q' : VMarking d k}
    (hq : q ∈ IntermediateSet rules anchor P)
    (hq' : q' ∈ IntermediateSet rules anchor P) (hle : q ≤ q') :
    boundedProject rules anchor P q = boundedProject rules anchor P q' := by
  obtain ⟨h, hh, hub⟩ :=
    intraproduction_dominates_comparable rules anchor P hq hq' hle
  funext i
  apply Fin.ext
  rw [boundedProject_val_of_mem rules anchor P hq,
      boundedProject_val_of_mem rules anchor P hq']
  exact Nat.le_antisymm (hle i.1) (by
    simpa only [Pi.add_apply,
      intraproduction_zero_on_bounded rules anchor P i.1 i.property hh,
      Nat.add_zero] using hub i.1)

/-- When both ends of a selected fragment dominate the same intermediate
marking, the fragment acts by a projected cycle on their nonnegative offsets. -/
theorem selectedGap_projectedCycleStep {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {x y s m n : VMarking d k} {gap : List (RunLabel d k)}
    (hP : (x, y) ∈ P) (hs : s ∈ IntermediateSet rules anchor P)
    (hpre : Reach (DStep rules) (anchor + x) m)
    (hgap : VASRunTrace rules m gap n)
    (hpost : Reach (DStep rules) n (anchor + y))
    (hm : s ≤ m) (hn : s ≤ n) :
    ProjectedCycleStep rules anchor P (m - s) (n - s) := by
  have hmn := fixedWordRun_reach rules (vasRunTrace_fixedWordRun rules hgap)
  have hm' : m ∈ IntermediateSet rules anchor P :=
    ⟨x, y, hP, hpre, Reach.trans hmn hpost⟩
  have hn' : n ∈ IntermediateSet rules anchor P :=
    ⟨x, y, hP, Reach.trans hpre hmn, hpost⟩
  refine ⟨s, hs, gap, ?_, ?_⟩
  · have hw := selectedTrace_boundedGraphWalk rules anchor P x y hP hgap hpre hpost
    rw [← boundedProject_eq_of_comparable rules anchor P hs hm' hm,
        ← boundedProject_eq_of_comparable rules anchor P hs hn' hn] at hw
    exact hw
  · intro z
    have hmz : s z ≤ m z := hm z
    have hnz : s z ≤ n z := hn z
    have he := vasRunTrace_netEffect rules hgap z
    simp only [Pi.sub_apply]
    omega

/-- In a matched pair of selected fragments, matched actions preserve the
offset and intervening gaps contribute one projected cycle apiece. -/
theorem matchedTrace_projectedCyclePath {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {x₁ y₁ x₂ y₂ : VMarking d k}
    (hP₁ : (x₁, y₁) ∈ P) (hP₂ : (x₂, y₂) ∈ P)
    {short long : List (RunLabel d k)}
    {s t s' t' : VMarking d k}
    (hmatch : MatchedTrace short long)
    (hshort : VASRunTrace rules s short t)
    (hlong : VASRunTrace rules s' long t')
    (hsrc : s ≤ s') (htgt : t ≤ t')
    (hpre₁ : Reach (DStep rules) (anchor + x₁) s)
    (hpre₂ : Reach (DStep rules) (anchor + x₂) s')
    (hpost₁ : Reach (DStep rules) t (anchor + y₁))
    (hpost₂ : Reach (DStep rules) t' (anchor + y₂)) :
    Reach (ProjectedCycleStep rules anchor P) (s' - s) (t' - t) := by
  induction hmatch generalizing s t s' t' with
  | nil long =>
      cases hshort
      exact Reach.single (selectedGap_projectedCycleStep rules anchor P hP₂
        ⟨x₁, y₁, hP₁, hpre₁, hpost₁⟩ hpre₂ hlong hpost₂ hsrc htgt)
  | cons shortLabel longLabel gap hlabel _ ih =>
      rcases shortLabel with ⟨a, shortMid⟩
      rcases longLabel with ⟨b, longMid⟩
      have hab : a = b := hlabel.1
      subst b
      have hs : s ∈ IntermediateSet rules anchor P :=
        ⟨x₁, y₁, hP₁, hpre₁, Reach.trans
          (fixedWordRun_reach rules (vasRunTrace_fixedWordRun rules hshort)) hpost₁⟩
      obtain ⟨longPre, hgap, hlongSuffix⟩ :=
        vasRunTrace_append_split rules gap ((a, longMid) :: _) hlong
      have hsuffix := Reach.trans
        (fixedWordRun_reach rules (vasRunTrace_fixedWordRun rules hlongSuffix)) hpost₂
      cases hshort with
      | cons _ hshortStep hshortRest =>
          cases hlongSuffix with
          | cons _ hlongStep hlongRest =>
              have hmid : shortMid ≤ longMid := hlabel.2
              have hpre := matched_step_pre_le rules a hshortStep hlongStep hmid
              have hcycle := selectedGap_projectedCycleStep rules anchor P hP₂
                hs hpre₂ hgap hsuffix hsrc hpre
              rw [matched_step_offset_eq rules a hshortStep hlongStep hmid] at hcycle
              have hp₁ : Reach (DStep rules) (anchor + x₁) shortMid :=
                .tail hpre₁ ((dStep_iff_splitAction rules _ _).mpr ⟨a, hshortStep⟩)
              have hp₂ : Reach (DStep rules) (anchor + x₂) longMid :=
                .tail (Reach.trans hpre₂
                  (fixedWordRun_reach rules (vasRunTrace_fixedWordRun rules hgap)))
                  ((dStep_iff_splitAction rules _ _).mpr ⟨a, hlongStep⟩)
              exact Reach.trans (Reach.single hcycle)
                (ih hshortRest hlongRest hmid htgt hp₁ hp₂ hpost₁ hpost₂)

theorem runEmbedding_projectedCyclePath {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {x₁ y₁ x₂ y₂ : VMarking d k} {trace₁ trace₂ : List (RunLabel d k)}
    (hP₁ : (x₁, y₁) ∈ P) (hP₂ : (x₂, y₂) ∈ P)
    (h₁ : VASRunTrace rules (anchor + x₁) trace₁ (anchor + y₁))
    (h₂ : VASRunTrace rules (anchor + x₂) trace₂ (anchor + y₂))
    (hemb : RunEmbedding (anchor + x₁) (anchor + y₁) trace₁
      (anchor + x₂) (anchor + y₂) trace₂) :
    Reach (ProjectedCycleStep rules anchor P) (x₂ - x₁) (y₂ - y₁) := by
  have h := matchedTrace_projectedCyclePath rules anchor P hP₁ hP₂
    (sublistForall₂_to_matchedTrace hemb.2.1) h₁ h₂ hemb.1 hemb.2.2
    (.refl _) (.refl _) (.refl _) (.refl _)
  simpa only [add_tsub_add_eq_tsub_left] using h

#print axioms boundedProject_eq_of_comparable
#print axioms selectedGap_projectedCycleStep
#print axioms matchedTrace_projectedCyclePath
#print axioms runEmbedding_projectedCyclePath

end RTA101
