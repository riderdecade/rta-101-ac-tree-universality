import RTA101.CycleDirections

/-!
Simultaneous interpolation above one fixed trace. Each gap carries its own
scheme, so that adding two offset pairs preserves the original matched
steps exactly once. This is the additive closure needed for flatness of
finitely generated components.
-/

namespace RTA101

variable {d k : Nat} (rules : Fin k → PetriRule d)

abbrev GapPlan (k : Nat) := Nat → List (List (SplitAction k))

/-- The positions used are exactly 0 through the trace length. Position
zero is the gap before the first matched transition, or the sole gap on
an empty trace. -/
def AlignedGaps : VMarking d k → List (RunLabel d k) →
    GapPlan k → VMarking d k → VMarking d k → Prop
  | s, [], W, x, y => FlatSchemeRun rules (W 0) (s + x) (s + y)
  | s, (_, t) :: tr, W, x, y =>
      ∃ z, FlatSchemeRun rules (W 0) (s + x) (s + z) ∧
        AlignedGaps t tr (fun i => W (i+1)) z y

def interleaveGaps : List (RunLabel d k) → GapPlan k → List (List (SplitAction k))
  | [], W => W 0
  | (a, _) :: tr, W => W 0 ++ [a] :: interleaveGaps tr (fun i => W (i+1))

theorem alignedGaps_flat {s t x y : VMarking d k}
    {tr : List (RunLabel d k)} {W : GapPlan k}
    (ht : VASRunTrace rules s tr t)
    (h : AlignedGaps rules s tr W x y) :
    FlatSchemeRun rules (interleaveGaps tr W) (s + x) (t + y) := by
  induction ht generalizing W x with
  | nil => exact h
  | cons a step _ ih =>
    rw [AlignedGaps] at h
    obtain ⟨z, head, rest⟩ := h
    rw [interleaveGaps]
    apply flatSchemeRun_append rules head
    refine .cons [a] 1 ?_ (ih rest)
    simpa [RepeatedWordRun] using
      (FixedWordRun.cons a (displacementStep_add _ step z)
        (FixedWordRun.nil (rules := rules) _))

theorem alignedGaps_zero (s : VMarking d k) (tr : List (RunLabel d k)) :
    AlignedGaps rules s tr (fun _ => []) 0 0 := by
  induction tr generalizing s with
  | nil => exact .nil _
  | cons l tr ih =>
    obtain ⟨a, t⟩ := l
    exact ⟨0, .nil _, ih t⟩

private theorem flat_sum_at {s x y u v : VMarking d k}
    {ws zs : List (List (SplitAction k))}
    (a : FlatSchemeRun rules ws (s + x) (s + y))
    (b : FlatSchemeRun rules zs (s + u) (s + v)) :
    FlatSchemeRun rules (ws ++ zs) (s + (x + u)) (s + (y + v)) := by
  apply flatSchemeRun_append rules (b := s + (y + u))
  · simpa only [add_assoc] using flatSchemeRun_add rules a u
  · simpa only [add_assoc, add_comm u y, add_comm v y] using flatSchemeRun_add rules b y

theorem alignedGaps_add {s x y u v : VMarking d k}
    {tr : List (RunLabel d k)} {W V : GapPlan k}
    (a : AlignedGaps rules s tr W x y)
    (b : AlignedGaps rules s tr V u v) :
    AlignedGaps rules s tr (fun i => W i ++ V i) (x + u) (y + v) := by
  induction tr generalizing s x u W V with
  | nil => exact flat_sum_at rules a b
  | cons l tr ih =>
    obtain ⟨act, t⟩ := l
    rw [AlignedGaps] at a b ⊢
    obtain ⟨p, left, left'⟩ := a
    obtain ⟨q, right, right'⟩ := b
    exact ⟨p + q, flat_sum_at rules left right, ih left' right'⟩

/-- A whole ray, expressed in the gaps of a fixed skeleton. The gap plan
can be combined with further plans obtained from other larger runs. -/
theorem matchedTrace_aligned {short long : List (RunLabel d k)}
    {s t s' t' : VMarking d k}
    (hmatch : MatchedTrace short long)
    (hshort : VASRunTrace rules s short t)
    (hlong : VASRunTrace rules s' long t')
    (hsrc : s ≤ s') (htgt : t ≤ t') :
    ∃ W : GapPlan k, ∀ n : Nat,
      AlignedGaps rules s short W (n • (s' - s)) (n • (t' - t)) := by
  induction hmatch generalizing s t s' t' with
  | nil long =>
    cases hshort
    exact ⟨fun _ => [long.map Prod.fst], emptyRunEmbedding_gap_pump rules s s' t' long
      hlong ⟨hsrc, List.SublistForall₂.nil, htgt⟩⟩
  | cons shortLabel longLabel gap hlabel _ ih =>
    obtain ⟨a, mid⟩ := shortLabel
    obtain ⟨b, mid'⟩ := longLabel
    have hab : a = b := hlabel.1
    subst b
    cases hshort with
    | cons _ st tail =>
      obtain ⟨pre, prefixRun, suffixRun⟩ :=
        vasRunTrace_append_split rules gap ((a, mid') :: _) hlong
      cases suffixRun with
      | cons _ st' tail' =>
        have hm : mid ≤ mid' := hlabel.2
        have hp := matched_step_pre_le rules a st st' hm
        have eq := matched_step_offset_eq rules a st st' hm
        obtain ⟨V, hv⟩ := ih tail tail' hm htgt
        refine ⟨fun i => Nat.casesOn i [gap.map Prod.fst] V, fun n => ?_⟩
        rw [AlignedGaps]
        refine ⟨n • (mid' - mid), ?_, hv n⟩
        rw [← eq]
        exact emptyRunEmbedding_gap_pump rules s s' pre gap prefixRun
          ⟨hsrc, List.SublistForall₂.nil, hp⟩ n

/-- All offset pairs realized by some expansion of a trace form an
additive submonoid. -/
def gapOffsets (s : VMarking d k) (tr : List (RunLabel d k)) :
    AddSubmonoid (VMarking d k × VMarking d k) where
  carrier := {z | ∃ W : GapPlan k, AlignedGaps rules s tr W z.1 z.2}
  zero_mem' := ⟨_, alignedGaps_zero rules s tr⟩
  add_mem' := by
    rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩
    exact ⟨_, alignedGaps_add rules hx hy⟩

/-- A fixed gap expansion can be repeated uniformly: take one concrete
enabled word in each gap, then pump that word at the corresponding base
marking. -/
theorem alignedGaps_pump {s x y : VMarking d k} {tr : List (RunLabel d k)}
    {W : GapPlan k} (h : AlignedGaps rules s tr W x y) :
    ∃ V : GapPlan k, ∀ n : Nat, AlignedGaps rules s tr V (n • x) (n • y) := by
  induction tr generalizing s x W with
  | nil =>
    obtain ⟨word, run⟩ := reach_has_fixedWordRun rules (flatSchemeRun_reach rules h)
    exact ⟨fun _ => [word], flatSchemeRun_gap_pump rules word s x y run⟩
  | cons l tr ih =>
    obtain ⟨act, t⟩ := l
    rw [AlignedGaps] at h
    obtain ⟨z, head, rest⟩ := h
    obtain ⟨word, run⟩ := reach_has_fixedWordRun rules (flatSchemeRun_reach rules head)
    obtain ⟨V, hv⟩ := ih rest
    refine ⟨fun i => Nat.casesOn i [word] V, fun n => ?_⟩
    rw [AlignedGaps]
    exact ⟨n • z, flatSchemeRun_gap_pump rules word s x z run n, hv n⟩

#print axioms matchedTrace_aligned
#print axioms alignedGaps_add
#print axioms alignedGaps_flat
#print axioms alignedGaps_pump

end RTA101
