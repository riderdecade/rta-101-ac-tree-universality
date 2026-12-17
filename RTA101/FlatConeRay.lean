import RTA101.FlatConeFamily

/-!
Flatness of all reachable points on any prescribed affine ray.
This is unconditional, and the ambient dimension and the Petri rules
are arbitrary. We do not need the ray itself to be reachable.
-/

namespace RTA101

variable {d k : Nat} (rules : Fin k → PetriRule d)

/-- General finite-generation criterion with a filter on the target
parameters. The hypotheses concern individual gap monoids, not the
global reachable set. -/
theorem affine_subset_flat_of_fg
    {M : Type} [AddCommMonoid M] [PartialOrder M] [WellQuasiOrderedLE M]
    [CanonicallyOrderedAdd M] (s base : VMarking d k)
    (f : M →+ VMarking d k) (T : Set M)
    (reach : ∀ x ∈ T, Reach (DStep rules) s (base + f x))
    (fg : ∀ a ∈ T, ∀ tr, VASRunTrace rules s tr (base + f a) →
      (tracePeriods rules s tr f).FG) :
    ∃ ws, ∀ x ∈ T, FlatSchemeRun rules ws s (base + f x) := by
  classical
  choose! tr ht using fun x (hx : x ∈ T) => reach_has_trace rules (reach x hx)
  obtain ⟨F, belongs, covers⟩ := finite_trace_period_cover rules s base f T tr ht
  let members : M → VMarking d k → Prop := fun a t =>
    ∃ c ∈ tracePeriods rules s (tr a) f, t = base + f a + f c
  have one : ∀ a ∈ F, ∃ ws, ∀ t, members a t → FlatSchemeRun rules ws s t := by
    intro a ha
    have ha' := belongs a ha
    obtain ⟨ws, runs⟩ := flatScheme_of_fg_tracePeriods rules
      (ht a ha') f _ le_rfl (fg a ha' _ (ht a ha'))
    refine ⟨ws, ?_⟩
    rintro t ⟨c, hc, rfl⟩
    exact runs c hc
  obtain ⟨ws, all⟩ := flatSchemeRun_finset rules F members s one
  refine ⟨ws, fun x hx => ?_⟩
  obtain ⟨a, ha, c, hc, eq⟩ := covers x hx
  exact all a ha _ ⟨c, hc, by rw [← eq, map_add, add_assoc]⟩

/-- In rank one every additive submonoid of coefficients is finitely
generated, including the trivial and the non-saturated cases. -/
theorem reachable_ray_flat (s base v : VMarking d k) :
    ∃ ws, ∀ n : Nat, Reach (DStep rules) s (base + n • v) ↔
      FlatSchemeRun rules ws s (base + n • v) := by
  let f : Nat →+ VMarking d k :=
    ⟨⟨fun n => n • v, zero_smul _ v⟩, fun a b => add_smul a b v⟩
  let T := {n : Nat | Reach (DStep rules) s (base + n • v)}
  obtain ⟨ws, all⟩ := affine_subset_flat_of_fg rules s base f T (fun _ h => h)
    (fun _ _ _ _ => Nat.addSubmonoid_fg _)
  exact ⟨ws, fun n => ⟨all n, flatSchemeRun_reach rules⟩⟩

/-- A finite family of period vectors pointing along a single ray,
including repetitions and zero periods. -/
theorem linearSubsetFlat_collinear (s base v : VMarking d k)
    {r : Nat} (period : Fin r → VMarking d k)
    (parallel : ∀ i, ∃ n : Nat, period i = n • v)
    (reach : ∀ coeff : Fin r → Nat,
      Reach (DStep rules) s (base + ∑ i, coeff i • period i)) :
    ∃ ws, ∀ coeff : Fin r → Nat,
      FlatSchemeRun rules ws s (base + ∑ i, coeff i • period i) := by
  choose c hc using parallel
  obtain ⟨ws, hw⟩ := reachable_ray_flat rules s base v
  refine ⟨ws, fun coeff => ?_⟩
  have h := reach coeff
  have eq : ∑ i, coeff i • period i = (∑ i, coeff i * c i) • v := by
    simp only [hc, smul_smul, Finset.sum_smul]
  rw [eq] at h ⊢
  exact (hw _).mp h

/-- A direct specialization of the structural premise to dimension
zero or one of the coefficient space, not of the VAS. -/
theorem linearSubsetFlat_one_period (s base : VMarking d k)
    {r : Nat} (hr : r ≤ 1) (period : Fin r → VMarking d k)
    (reach : ∀ coeff : Fin r → Nat,
      Reach (DStep rules) s (base + ∑ i, coeff i • period i)) :
    ∃ ws, ∀ coeff : Fin r → Nat,
      FlatSchemeRun rules ws s (base + ∑ i, coeff i • period i) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · apply linearSubsetFlat_collinear rules s base 0 period _ reach
    subst r
    exact fun i => Fin.elim0 i
  · apply linearSubsetFlat_collinear rules s base (period ⟨0, h⟩) period _ reach
    intro i
    exact ⟨1, by rw [one_smul, show i = ⟨0, h⟩ by ext; simp; omega]⟩

#print axioms affine_subset_flat_of_fg
#print axioms reachable_ray_flat
#print axioms linearSubsetFlat_collinear
#print axioms linearSubsetFlat_one_period

end RTA101
