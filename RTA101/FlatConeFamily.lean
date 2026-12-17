import RTA101.FlatCone

/-!
One finite scheme covers all linear combinations of aligned increments.
A well quasi-order yields finitely many skeletons, without making any
finite generation assumption. In one coefficient dimension every
submonoid is finitely generated.
-/

namespace RTA101

variable {d k : Nat} (rules : Fin k → PetriRule d)
variable {M : Type} [AddCommMonoid M]

/-- Coefficients whose marking increments can be inserted along a fixed
trace, with the initial marking unchanged. -/
def tracePeriods (s : VMarking d k) (tr : List (RunLabel d k))
    (f : M →+ VMarking d k) : AddSubmonoid M :=
  (gapOffsets rules s tr).comap ((0 : M →+ VMarking d k).prod f)

theorem tracePeriods_iff (s : VMarking d k) (tr : List (RunLabel d k))
    (f : M →+ VMarking d k) (x : M) :
    x ∈ tracePeriods rules s tr f ↔
      ∃ W : GapPlan k, AlignedGaps rules s tr W 0 (f x) := Iff.rfl

theorem alignedGaps_finite_sums (s : VMarking d k) (tr : List (RunLabel d k))
    (f : M →+ VMarking d k) (S : Finset M)
    (allowed : ∀ x ∈ S, x ∈ tracePeriods rules s tr f) :
    ∃ W : GapPlan k, ∀ c : M → Nat,
      AlignedGaps rules s tr W 0 (f (∑ x ∈ S, c x • x)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => [], fun _ => ?_⟩
    simpa using alignedGaps_zero rules s tr
  | @insert x S hx ih =>
    obtain ⟨V, hv⟩ := (tracePeriods_iff rules s tr f x).mp
      (allowed x (Finset.mem_insert_self _ _))
    obtain ⟨Z, hz⟩ := alignedGaps_pump rules hv
    obtain ⟨W, hw⟩ := ih (fun i hi => allowed i (Finset.mem_insert_of_mem hi))
    refine ⟨fun i => Z i ++ W i, fun c => ?_⟩
    rw [Finset.sum_insert hx, map_add, map_nsmul]
    simpa only [smul_zero, zero_add] using alignedGaps_add rules (hz (c x)) (hw c)

/-- Finitely generated submonoids of admissible periods are uniformly
covered, even when different generators need different gap words. -/
theorem flatScheme_of_fg_tracePeriods {s t : VMarking d k}
    {tr : List (RunLabel d k)} (ht : VASRunTrace rules s tr t)
    (f : M →+ VMarking d k) (P : AddSubmonoid M)
    (hP : P ≤ tracePeriods rules s tr f) (fg : P.FG) :
    ∃ ws, ∀ x ∈ P, FlatSchemeRun rules ws s (t + f x) := by
  obtain ⟨S, gen⟩ := AddSubmonoid.isAddFG_iff.mp fg
  have allowed : ∀ x ∈ S, x ∈ tracePeriods rules s tr f := by
    intro x hx
    apply hP
    rw [← gen]
    exact AddSubmonoid.subset_closure hx
  obtain ⟨W, hw⟩ := alignedGaps_finite_sums rules s tr f S allowed
  refine ⟨interleaveGaps tr W, fun x hx => ?_⟩
  rw [← gen] at hx
  obtain ⟨c, _, eq⟩ := AddSubmonoid.mem_closure_finset.mp hx
  rw [← eq]
  simpa only [add_zero] using alignedGaps_flat rules ht (hw c)

theorem embedding_mem_tracePeriods {s base : VMarking d k}
    {short long : List (RunLabel d k)}
    (f : M →+ VMarking d k) (a b c : M) (hc : a + c = b)
    (hs : VASRunTrace rules s short (base + f a))
    (hl : VASRunTrace rules s long (base + f b))
    (he : RunEmbedding s (base + f a) short s (base + f b) long) :
    c ∈ tracePeriods rules s short f := by
  obtain ⟨W, hw⟩ := matchedTrace_aligned rules
    (sublistForall₂_to_matchedTrace he.2.1) hs hl he.1 he.2.2
  refine ⟨W, ?_⟩
  have ht : base + f b - (base + f a) = f c := by
    rw [← hc, map_add, ← add_assoc, add_tsub_cancel_left]
  change AlignedGaps rules s short W 0 (f c)
  simpa only [one_smul, tsub_self, ht] using hw 1

/-- Every well quasi-order admits a finite dominating subset.
No effectiveness of the resulting bound is required. -/
theorem finite_wqo_cover {X : Type} {r : X → X → Prop} (h : WellQuasiOrdered r) :
    ∃ F : Finset X, ∀ x, ∃ y ∈ F, r y x := by
  classical
  by_contra! bad
  choose miss avoids using bad
  let A : Nat → Finset X := Nat.rec ∅ (fun _ B => insert (miss B) B)
  have grows : Monotone A := monotone_nat_of_le_succ fun i => Finset.subset_insert _ _
  obtain ⟨i, j, hij, hr⟩ := h (fun n => miss (A n))
  have inside : miss (A i) ∈ A (i+1) := Finset.mem_insert_self _ _
  exact avoids (A j) _ (grows (Nat.succ_le_of_lt hij) inside) hr

/-- The parameter set need not itself be reachable by any one skeleton.
We select finitely many smaller runs by ordering coefficients and traces
simultaneously. -/
theorem finite_trace_period_cover [PartialOrder M] [WellQuasiOrderedLE M]
    [CanonicallyOrderedAdd M] (s base : VMarking d k)
    (f : M →+ VMarking d k) (T : Set M)
    (trace : M → List (RunLabel d k))
    (ht : ∀ x ∈ T, VASRunTrace rules s (trace x) (base + f x)) :
    ∃ F : Finset M, (∀ a ∈ F, a ∈ T) ∧ ∀ b ∈ T, ∃ a ∈ F,
      ∃ c ∈ tracePeriods rules s (trace a) f, a + c = b := by
  classical
  let code : T → ValidRunCode rules :=
    fun x => ⟨s, trace x, base + f x, ht x x.property⟩
  let r : T → T → Prop := fun a b =>
    a.val ≤ b.val ∧ RunEmbedding s (base + f a.val) (trace a.val)
      s (base + f b.val) (trace b.val)
  have h : WellQuasiOrdered r := by
    intro seq
    have prod := (wellQuasiOrdered_le (α := M)).prod (validRunCode_wqo rules)
    exact prod (fun i => ((seq i).val, code (seq i)))
  obtain ⟨F, hf⟩ := finite_wqo_cover h
  refine ⟨F.image Subtype.val, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact x.property
  · intro b hb
    obtain ⟨a, ha, le, emb⟩ := hf ⟨b, hb⟩
    obtain ⟨c, hc⟩ := exists_add_of_le le
    exact ⟨a.val, Finset.mem_image_of_mem _ ha, c,
      embedding_mem_tracePeriods rules f a.val b c hc.symm
        (ht _ a.property) (ht b hb) emb, hc.symm⟩

/-- Concatenating schemes suffices for finite unions, since an unused
block can take exponent zero. -/
theorem flatSchemeRun_skip (ws : List (List (SplitAction k))) (s : VMarking d k) :
    FlatSchemeRun rules ws s s := by
  induction ws with
  | nil => exact .nil _
  | cons w _ ih => exact .cons w 0 (.nil _) ih

theorem flatSchemeRun_finset {X : Type} (F : Finset X)
    (members : X → VMarking d k → Prop) (s : VMarking d k)
    (h : ∀ a ∈ F, ∃ ws, ∀ t, members a t → FlatSchemeRun rules ws s t) :
    ∃ ws, ∀ a ∈ F, ∀ t, members a t → FlatSchemeRun rules ws s t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert x F _ ih =>
    obtain ⟨ws, hw⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨zs, hz⟩ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    refine ⟨ws ++ zs, fun a ha t ht => ?_⟩
    rcases Finset.mem_insert.mp ha with eq | ha
    · subst a
      exact flatSchemeRun_append rules (hw t ht) (flatSchemeRun_skip rules zs t)
    · exact flatSchemeRun_append rules (flatSchemeRun_skip rules ws s) (hz a ha t ht)

#print axioms flatScheme_of_fg_tracePeriods
#print axioms finite_trace_period_cover

end RTA101
