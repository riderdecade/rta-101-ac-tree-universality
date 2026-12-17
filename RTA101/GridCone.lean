import RTA101.GridConductor

/-!
A finite positive hull contains a relative neighborhood of a prescribed
vector when every relevant supporting functional sees a negative generator.
The dual unit sphere gives a uniform margin. We then separate from a finite
convex hull after rescaling the test point, without requiring a closedness
theorem for positive hulls.
-/

namespace RTA101.Grid

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {I : Type}

omit [FiniteDimensional ℝ X] in
private theorem negative_value (f : X →L[ℝ] ℝ) (hn : ‖f‖ = 1) :
    ∃ w : X, f w < 0 := by
  by_contra! no
  have zero : f = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have hneg := no (-w)
    rw [map_neg] at hneg
    change f w = 0
    linarith [no w]
  rw [zero, norm_zero] at hn
  exact zero_ne_one hn

private theorem finite_margin (v : X) (t : I → X)
    (rich : ∀ f : X →L[ℝ] ℝ, ‖f‖ = 1 → f v ≤ 0 → ∃ i, f (t i) < 0) :
    ∃ S : Finset I, ∃ δ : ℝ, 0 < δ ∧
      ∀ f : X →L[ℝ] ℝ, ‖f‖ = 1 → f v > δ ∨ ∃ i ∈ S, f (t i) < -δ := by
  classical
  let z : Option I → X := fun i => i.elim (-v) t
  let U : Option I × Nat → Set (X →L[ℝ] ℝ) :=
    fun p => {f | f (z p.1) < -(1 / ((p.2 : ℝ) + 1))}
  have ho (p) : IsOpen (U p) := by
    exact isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ (z p.1)).continuous) continuous_const
  have cover : Metric.sphere (0 : X →L[ℝ] ℝ) 1 ⊆ ⋃ p, U p := by
    intro f hf
    have hnorm : ‖f‖ = 1 := by simpa [Metric.mem_sphere] using hf
    have neg : ∃ i, f (z i) < 0 := by
      by_cases hv : f v ≤ 0
      · obtain ⟨i, hi⟩ := rich f hnorm hv
        exact ⟨some i, hi⟩
      · refine ⟨none, ?_⟩
        change f (-v) < 0
        rw [map_neg]
        exact neg_neg_of_pos (lt_of_not_ge hv)
    obtain ⟨i, hi⟩ := neg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hi)
    exact Set.mem_iUnion.mpr ⟨(i, n), by
      change f (z i) < -(1 / ((n : ℝ) + 1))
      linarith⟩
  obtain ⟨F, hF⟩ := (isCompact_sphere (0 : X →L[ℝ] ℝ) 1).elim_finite_subcover U ho cover
  let N := F.sup Prod.snd
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  refine ⟨Finset.eraseNone (F.image Prod.fst), δ, by unfold δ; positivity, ?_⟩
  intro f hf
  have mem : f ∈ Metric.sphere (0 : X →L[ℝ] ℝ) 1 := by simpa [Metric.mem_sphere] using hf
  obtain ⟨⟨i,n⟩, hin, hi⟩ := Set.mem_iUnion₂.mp (hF mem)
  have hn : n ≤ N := Finset.le_sup (f := Prod.snd) hin
  have hδ : δ ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hi' : f (z i) < -δ := lt_of_lt_of_le hi (neg_le_neg hδ)
  cases i with
  | none =>
    change f (-v) < -δ at hi'
    rw [map_neg] at hi'
    exact Or.inl (neg_lt_neg_iff.mp hi')
  | some i =>
    exact Or.inr ⟨i, Finset.mem_eraseNone.mpr (Finset.mem_image_of_mem Prod.fst hin), hi'⟩

omit [FiniteDimensional ℝ X] in
private theorem small_hull (v : X) (t : I → X) (S : Finset I)
    (δ : ℝ) (hδ : 0 < δ)
    (margin : ∀ f : X →L[ℝ] ℝ, ‖f‖ = 1 → f v > δ ∨ ∃ i ∈ S, f (t i) < -δ)
    (x : X) (close : ‖x - v‖ < δ) :
    ∃ c : ℝ, 0 < c ∧ c • x ∈ convexHull ℝ (insert 0 (t '' (S : Set I))) := by
  let c := δ / (‖x‖ + 1)
  have hc : 0 < c := by unfold c; positivity
  have short : ‖c • x‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      c * ‖x‖ < c * (‖x‖ + 1) := by nlinarith
      _ = δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨c, hc, ?_⟩
  let K := insert (0 : X) (t '' (S : Set I))
  have fin : K.Finite := (S.finite_toSet.image t).insert 0
  by_contra bad
  obtain ⟨f, b, less, more⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ K) (fin.isClosed_convexHull ℝ) bad
  have hb : b < 0 := by
    simpa using more 0 (subset_convexHull ℝ K (Set.mem_insert _ _))
  have neg : f (c • x) < 0 := less.trans hb
  have ne : f ≠ 0 := by
    intro eq
    simp [eq] at neg
  let g : X →L[ℝ] ℝ := ‖f‖⁻¹ • f
  have invpos : 0 < ‖f‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr ne)
  have norm : ‖g‖ = 1 := by
    rw [show g = ‖f‖⁻¹ • f from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos invpos,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  have negx : g x < 0 := by
    have ng : g (c • x) < 0 := mul_neg_of_pos_of_neg invpos neg
    rw [map_smul, smul_eq_mul] at ng
    exact neg_of_mul_neg_right ng hc.le
  rcases margin g norm with hv | ⟨i, hi, hgi⟩
  · have gt : -δ < g (x - v) := by
      have h := g.le_opNorm (x - v)
      rw [norm, one_mul, Real.norm_eq_abs] at h
      exact (abs_lt.mp (h.trans_lt close)).1
    rw [map_sub] at gt
    linarith
  · have gt : -δ < g (c • x) := by
      have h := g.le_opNorm (c • x)
      rw [norm, one_mul, Real.norm_eq_abs] at h
      exact (abs_lt.mp (h.trans_lt short)).1
    have hi' := more (t i) (subset_convexHull ℝ K
      (Set.mem_insert_of_mem _ (Set.mem_image_of_mem t hi)))
    have comp : g (c • x) < g (t i) :=
      mul_lt_mul_of_pos_left (less.trans hi') invpos
    exact (lt_irrefl _) (comp.trans (hgi.trans gt))

end

variable {r : Nat}

private theorem posHull_scale (S : Finset (Z r)) {x : E r} (hx : x ∈ posHull S)
    (a : ℝ) (ha : 0 ≤ a) : a • x ∈ posHull S := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine ⟨fun z => a * f z, fun z hz => mul_nonneg ha (hf z hz), ?_⟩
  simp only [Finset.smul_sum, smul_smul]

private theorem posHull_plus (S : Finset (Z r)) {x y : E r}
    (hx : x ∈ posHull S) (hy : y ∈ posHull S) : x + y ∈ posHull S := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  refine ⟨fun z => f z + g z, fun z hz => add_nonneg (hf z hz) (hg z hz), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib]

theorem finite_cone (H : Submodule ℝ (E r)) (v : E r) (hv : v ∈ H)
    (D : Set (Z r)) (inH : ∀ z ∈ D, realVec z ∈ H)
    (rich : ∀ f : E r →L[ℝ] ℝ, f v ≤ 0 → (∃ w ∈ H, f w < 0) →
      ∃ z ∈ D, f (realVec z) < 0) :
    ∃ S : Finset (Z r), ↑S ⊆ D ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ H, ‖x - v‖ < ε → x ∈ posHull S := by
  classical
  let v' : H := ⟨v, hv⟩
  let t : D → H := fun z => ⟨realVec z.val, inH z z.property⟩
  have rich' (f : H →L[ℝ] ℝ) (hn : ‖f‖ = 1) (h : f v' ≤ 0) : ∃ i, f (t i) < 0 := by
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq H f
    obtain ⟨w, hw⟩ := negative_value f hn
    have hv' : g v ≤ 0 := (hg v').trans_le h
    obtain ⟨z, hz, hgz⟩ := rich g hv' ⟨w, w.property, (hg w).trans_lt hw⟩
    exact ⟨⟨z, hz⟩, (hg (t ⟨z,hz⟩)).symm.trans_lt hgz⟩
  obtain ⟨F, δ, hδ, margin⟩ := finite_margin v' t rich'
  let S := F.image Subtype.val
  refine ⟨S, ?_, δ, hδ, ?_⟩
  · intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    exact a.property
  intro x hx close
  let y : H := ⟨x,hx⟩
  obtain ⟨c, hc, mem⟩ := small_hull v' t F δ hδ margin y close
  let C : Set H := {u | u.val ∈ posHull S}
  have cv : Convex ℝ C := by
    intro u hu w hw a b ha hb _
    exact posHull_plus S (posHull_scale S hu a ha) (posHull_scale S hw b hb)
  have sub : insert 0 (t '' (F : Set D)) ⊆ C := by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with eq | hu
    · subst u
      exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨z, hz, rfl⟩ := hu
    have hS : z.val ∈ S := Finset.mem_image_of_mem _ hz
    change realVec z.val ∈ posHull S
    refine ⟨fun a => if z.val = a then 1 else 0, fun a _ => ?_, ?_⟩
    · by_cases he : z.val = a <;> simp [he]
    simp [ite_smul, hS]
  have hsmall : c • x ∈ posHull S := convexHull_min sub cv mem
  simpa only [inv_smul_smul₀ hc.ne'] using posHull_scale S hsmall c⁻¹ (by positivity)

#print axioms finite_cone

end RTA101.Grid
