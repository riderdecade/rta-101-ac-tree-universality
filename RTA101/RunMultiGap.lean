import RTA101.RunInterpolation

/-!
Decompose a Higman embedding of two actual literal-VAS traces into intervening
gap words and matching transitions.  Each gap is pumped at the lower anchor;
each matching transition remains enabled at the interpolated marking.
-/

namespace RTA101

inductive MatchedTrace {d k : Nat} :
    List (RunLabel d k) → List (RunLabel d k) → Prop
  | nil (long : List (RunLabel d k)) : MatchedTrace [] long
  | cons (shortLabel longLabel : RunLabel d k)
      (gap : List (RunLabel d k))
      {shortRest longRest : List (RunLabel d k)} :
      runLabelLE shortLabel longLabel →
      MatchedTrace shortRest longRest →
      MatchedTrace (shortLabel :: shortRest)
        (gap ++ longLabel :: longRest)

theorem sublistForall₂_to_matchedTrace {d k : Nat}
    {short long : List (RunLabel d k)}
    (h : List.SublistForall₂ runLabelLE short long) :
    MatchedTrace short long := by
  induction h with
  | nil => exact .nil _
  | @cons a b xs ys hab htail ih =>
      exact .cons a b [] hab ih
  | @cons_right b xs ys htail ih =>
      cases ih with
      | nil long => exact .nil _
      | @cons a c gap shortRest longRest hac hrest =>
          simpa only [List.cons_append] using
            (MatchedTrace.cons a c (b :: gap) hac hrest)

theorem vasRunTrace_append_split {d k : Nat}
    (rules : Fin k → PetriRule d)
    (pre tail : List (RunLabel d k))
    {m n : VMarking d k}
    (h : VASRunTrace rules m (pre ++ tail) n) :
    ∃ mid : VMarking d k,
      VASRunTrace rules m pre mid ∧
        VASRunTrace rules mid tail n := by
  induction pre generalizing m with
  | nil => exact ⟨m, .nil m, h⟩
  | cons label pre ih =>
      rcases label with ⟨a, mark⟩
      cases h with
      | cons _ hstep htail =>
          obtain ⟨mid, hpre, hsuffix⟩ := ih htail
          exact ⟨mid, .cons a hstep hpre, hsuffix⟩

theorem matched_step_pre_le {d k : Nat}
    (rules : Fin k → PetriRule d) (a : SplitAction k)
    {shortPre shortPost longPre longPost : VMarking d k}
    (hshort : DisplacementStep (splitActionRule rules a) shortPre shortPost)
    (hlong : DisplacementStep (splitActionRule rules a) longPre longPost)
    (hpost : shortPost ≤ longPost) :
    shortPre ≤ longPre := by
  intro z
  have hs := hshort z
  have hl := hlong z
  have hp : shortPost z ≤ longPost z := hpost z
  have hpi : (shortPost z : Int) ≤ (longPost z : Int) := by exact_mod_cast hp
  have hprei : (shortPre z : Int) ≤ (longPre z : Int) := by omega
  exact_mod_cast hprei

theorem matched_step_offset_eq {d k : Nat}
    (rules : Fin k → PetriRule d) (a : SplitAction k)
    {shortPre shortPost longPre longPost : VMarking d k}
    (hshort : DisplacementStep (splitActionRule rules a) shortPre shortPost)
    (hlong : DisplacementStep (splitActionRule rules a) longPre longPost)
    (hpost : shortPost ≤ longPost) :
    longPre - shortPre = longPost - shortPost := by
  have hpre := matched_step_pre_le rules a hshort hlong hpost
  funext z
  have hs := hshort z
  have hl := hlong z
  have hp : shortPost z ≤ longPost z := hpost z
  have hq : shortPre z ≤ longPre z := hpre z
  simp only [Pi.sub_apply]
  omega

theorem matchedTrace_flat_scheme {d k : Nat}
    (rules : Fin k → PetriRule d)
    {short long : List (RunLabel d k)}
    {s t s' t' : VMarking d k}
    (hmatch : MatchedTrace short long)
    (hshort : VASRunTrace rules s short t)
    (hlong : VASRunTrace rules s' long t')
    (hsrc : s ≤ s') (htgt : t ≤ t') :
    ∃ scheme : List (List (SplitAction k)),
      ∀ count : Nat,
        FlatSchemeRun rules scheme
          (s + count • (s' - s))
          (t + count • (t' - t)) := by
  induction hmatch generalizing s t s' t' with
  | nil long =>
      cases hshort
      refine ⟨[long.map Prod.fst], ?_⟩
      intro count
      exact emptyRunEmbedding_gap_pump rules s s' t' long hlong
        ⟨hsrc, List.SublistForall₂.nil, htgt⟩ count
  | cons shortLabel longLabel gap hlabel hrest ih =>
      rcases shortLabel with ⟨a, shortMid⟩
      rcases longLabel with ⟨b, longMid⟩
      have hab : a = b := hlabel.1
      subst b
      cases hshort with
      | cons _ hshortStep hshortRest =>
          obtain ⟨longPre, hgap, hlongSuffix⟩ :=
            vasRunTrace_append_split rules gap ((a, longMid) :: _) hlong
          cases hlongSuffix with
          | cons _ hlongStep hlongRest =>
              have hmid : shortMid ≤ longMid := hlabel.2
              have hpre : s ≤ longPre :=
                matched_step_pre_le rules a hshortStep hlongStep hmid
              have hoffset : longPre - s = longMid - shortMid :=
                matched_step_offset_eq rules a hshortStep hlongStep hmid
              obtain ⟨restScheme, hrestScheme⟩ :=
                ih hshortRest hlongRest hmid htgt
              let gapWord : List (SplitAction k) := gap.map Prod.fst
              refine ⟨gapWord :: [a] :: restScheme, ?_⟩
              intro count
              have hgapRepeat : RepeatedWordRun rules gapWord count
                  (s + count • (s' - s))
                  (s + count • (longPre - s)) :=
                repeatedWordRun_gap_pump_tsub rules gapWord s s' longPre
                  hsrc hpre (vasRunTrace_fixedWordRun rules hgap) count
              have hmatchStep : DisplacementStep (splitActionRule rules a)
                  (s + count • (longPre - s))
                  (shortMid + count • (longMid - shortMid)) := by
                simpa only [hoffset] using
                  (displacementStep_add (splitActionRule rules a)
                    hshortStep (count • (longPre - s)))
              have hmatchOnce : RepeatedWordRun rules [a] 1
                  (s + count • (longPre - s))
                  (shortMid + count • (longMid - shortMid)) := by
                simpa [RepeatedWordRun] using
                  (FixedWordRun.cons a hmatchStep (FixedWordRun.nil
                    (rules := rules) _))
              exact .cons gapWord count hgapRepeat
                (.cons [a] 1 hmatchOnce (hrestScheme count))

theorem runEmbedding_flat_scheme {d k : Nat}
    (rules : Fin k → PetriRule d)
    {short long : List (RunLabel d k)}
    {s t s' t' : VMarking d k}
    (hshort : VASRunTrace rules s short t)
    (hlong : VASRunTrace rules s' long t')
    (hemb : RunEmbedding s t short s' t' long) :
    ∃ scheme : List (List (SplitAction k)),
      ∀ count : Nat,
        FlatSchemeRun rules scheme
          (s + count • (s' - s))
          (t + count • (t' - t)) := by
  exact matchedTrace_flat_scheme rules
    (sublistForall₂_to_matchedTrace hemb.2.1)
    hshort hlong hemb.1 hemb.2.2

#print axioms sublistForall₂_to_matchedTrace
#print axioms vasRunTrace_append_split
#print axioms matched_step_pre_le
#print axioms matched_step_offset_eq
#print axioms matchedTrace_flat_scheme
#print axioms runEmbedding_flat_scheme

end RTA101
