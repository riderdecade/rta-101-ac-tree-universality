import RTA101.GridBridge
import RTA101.GridReturns

/-!
Subtract the maximal multiple of a limiting nonnegative ray, rounding
within its tube span. Uniform rounding error leaves one bounded coordinate.
-/

namespace RTA101.Grid
open Filter Topology
variable {α : Type} {r : ℕ}

/-- Rounding the coefficients of one fixed expression for v bounds the error
uniformly for every real multiple of v. Every generator vanishes at all
zero coordinates of v, because the tube radius is strictly below one. -/
private theorem roundAlong (v : Fin r → ℝ) (ε : ℝ) (hε : 0 < ε) (he : ε < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ∃ z : Fin r → ℤ,
      (fun i => (z i : ℝ)) ∈ tubeSpan v ε ∧
      ‖t • v - (fun i => (z i : ℝ))‖ ≤ B ∧ ∀ i, v i = 0 → z i = 0 := by
  classical
  obtain ⟨b, hb, hspan, hlin⟩ := exists_linearIndependent ℝ (tube v ε)
  let : Finite b := hlin.finite
  let : Fintype b := Fintype.ofFinite b
  let x : b → Fin r → ℝ := Subtype.val
  have hv' : v ∈ Submodule.span ℝ (Set.range x) := by
    have hxb : Set.range x = b := Subtype.range_coe
    rw [hxb, hspan]
    exact mem_tubeSpan v ε hε
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv'
  have specs (j : b) : ∃ z : Fin r → ℤ, x j = (fun i => (z i : ℝ)) ∧
      ∃ t : ℝ, 0 < t ∧ ‖x j - t • v‖ < ε := hb j.property
  choose z hz ht using specs
  have vanish (j : b) (i) (hi : v i = 0) : z j i = 0 := by
    obtain ⟨u, _, hu⟩ := ht j
    have hsmall := (norm_le_pi_norm (x j - u • v) i).trans_lt (hu.trans he)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hi, mul_zero, sub_zero, hz,
      Real.norm_eq_abs] at hsmall
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hsmall)
  refine ⟨∑ j, ‖x j‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t => ?_⟩
  let y : Fin r → ℤ := fun i => ∑ j, ⌊t * a j⌋ * z j i
  have hy : (fun i => (y i : ℝ)) = ∑ j, (⌊t * a j⌋ : ℝ) • x j := by
    funext i
    simp [y, Finset.sum_apply, hz]
  refine ⟨y, ?_, ?_, fun i hi => ?_⟩
  · rw [hy]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (s := tube v ε) (hb j.property))
  · rw [hy, ← ha, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  · simp [y, fun j => vanish j i hi]

/-- Retreat a fixed amount before rounding. On a sufficiently long ray
this produces an integer point between zero and the given multiple.
For shorter multiples the origin works with the same uniform bound. -/
private theorem roundBelow (v : Fin r → ℝ) (nn : ∀ i, 0 ≤ v i) (ε : ℝ)
    (hε : 0 < ε) (he : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∃ h : Pt r,
      castPt h ∈ tubeSpan v ε ∧ castPt h ≤ t • v ∧ ‖t • v - castPt h‖ ≤ K := by
  obtain ⟨B, hB, hround⟩ := roundAlong v ε hε he
  obtain ⟨M, hM⟩ := Finite.bddAbove_range (fun i => B / v i)
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have reach (i) (hi : 0 < v i) : B ≤ C * v i :=
    (div_le_iff₀ hi).mp ((hM (Set.mem_range_self i)).trans (le_max_left _ _))
  refine ⟨(C + C) * ‖v‖ + B, by positivity, fun t ht => ?_⟩
  by_cases le : C + C ≤ t
  · obtain ⟨z, hz, hclose, hzero⟩ := hround (t - C)
    have bound (i : Fin r) : 0 ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ t * v i := by
      rcases (nn i).eq_or_lt with eq | pos
      · simp [eq.symm, hzero i eq.symm]
      have h := (norm_le_pi_norm _ i).trans hclose
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at h
      obtain ⟨lo, up⟩ := abs_le.mp h
      have hr := reach i pos
      have hc := mul_le_mul_of_nonneg_right le pos.le
      constructor <;> linarith
    let u : Pt r := fun i => (z i).toNat
    have heq : castPt u = (fun i => (z i : ℝ)) := by
      ext i
      have hzi : 0 ≤ z i := by exact_mod_cast (bound i).1
      have hci := Int.toNat_of_nonneg hzi
      change ((z i).toNat : ℝ) = (z i : ℝ)
      exact_mod_cast hci
    refine ⟨u, heq.symm ▸ hz, ?_, ?_⟩
    · rw [heq]
      exact fun i => (bound i).2
    · have ident : t • v - castPt u =
          C • v + ((t - C) • v - (fun i => (z i : ℝ))) := by
        rw [heq, ← add_sub_assoc, ← add_smul, add_sub_cancel]
      rw [ident]
      refine (norm_add_le _ _).trans (add_le_add ?_ hclose)
      rw [norm_smul, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (norm_nonneg _)
  · refine ⟨0, by simp, ?_, ?_⟩
    · rw [castPt_zero]
      exact fun i => mul_nonneg ht (nn i)
    · rw [castPt_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_right (le_of_not_ge le) (norm_nonneg _)).trans
        (le_add_of_nonneg_right hB)

/-- The last multiple of the ray below a point meets a coordinate face. -/
private theorem contact (v : Fin r → ℝ) (nn : ∀ i, 0 ≤ v i) (nz : v ≠ 0)
    (x : Pt r) :
    ∃ t : ℝ, 0 ≤ t ∧ t • v ≤ castPt x ∧
      ∃ i, 0 < v i ∧ t = (x i : ℝ) / v i := by
  classical
  let s := Finset.univ.filter fun i => 0 < v i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (nn i) (Ne.symm hi)⟩⟩
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image s (fun j => (x j : ℝ) / v j) hs
  have pi := (Finset.mem_filter.mp hi).2
  refine ⟨(x i : ℝ) / v i, div_nonneg (by positivity) pi.le, ?_, i, pi, rfl⟩
  intro j
  change ((x i : ℝ) / v i) * v j ≤ (x j : ℝ)
  rcases (nn j).eq_or_lt with h | h
  · simp [h.symm]
  exact (le_div_iff₀ h).mp (least j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))

/-- The bounded difference between the rounded point and the contact point
becomes negligible after division by the scale. -/
private theorem bounded_scaled (U : Ultrafilter α) (T : α → ℝ)
    (large : Tendsto T (U : Filter α) atTop) (g : α → Fin r → ℝ)
    (K : ℝ) (bound : ∀ n, ‖g n‖ ≤ K) :
    Tendsto (fun n => (T n)⁻¹ • g n) (U : Filter α) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have lim : Tendsto (fun n => ‖(T n)⁻¹‖ * K) (U : Filter α) (𝓝 0) := by
    simpa using large.inv_tendsto_atTop.norm.mul_const K
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  exact Eventually.of_forall fun n => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (bound n) (norm_nonneg _)

/-- Split a diverging sequence into a piece in the tube span and a negligible
remainder. One coordinate of the remainder is constant on the ultrafilter. -/
theorem residual (U : Ultrafilter α) (x : α → Pt (r + 1)) (T : α → ℝ)
    (large : Tendsto T (U : Filter α) atTop)
    (v : Fin (r + 1) → ℝ) (nn : ∀ i, 0 ≤ v i) (nz : v ≠ 0)
    (lim : Tendsto (fun n => (T n)⁻¹ • castPt (x n)) (U : Filter α) (𝓝 v))
    (ε : ℝ) (hε : 0 < ε) (he : ε < 1) :
    ∃ (y h : α → Pt (r + 1)) (i : Fin (r + 1)) (b : ℕ),
      Small U T y ∧ (∀ᶠ n in U, y n i = b) ∧
      (∀ n, x n = y n + h n) ∧ ∀ n, castPt (h n) ∈ tubeSpan v ε := by
  choose t hpos hle touch using fun n => contact v nn nz (x n)
  obtain ⟨K, _, round⟩ := roundBelow v nn ε hε he
  choose h hmem hu hbound using fun n => round (t n) (hpos n)
  let y (n : α) : Pt (r + 1) := x n - h n
  have decomp (n : α) : x n = y n + h n := by
    have order : h n ≤ x n := by
      intro j
      have hj : (h n j : ℝ) ≤ (x n j : ℝ) := (hu n j).trans (hle n j)
      exact_mod_cast hj
    exact (tsub_add_cancel_of_le order).symm
  have eq (n : α) : castPt (y n) = castPt (x n) - castPt (h n) := by
    rw [eq_sub_iff_add_eq, ← castPt_add, ← decomp]
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ n in U, ∃ i, 0 < v i ∧ t n = (x n i : ℝ) / v i from Eventually.of_forall touch)
  have pi : 0 < v i := (hi.exists.choose_spec).1
  obtain ⟨N, hN⟩ := exists_nat_gt K
  have bounded : ∀ᶠ n in U, ∃ b : Fin N, y n i = b.val := by
    filter_upwards [hi] with n hn
    have contacti : (t n • v) i = castPt (x n) i := by
      simp only [Pi.smul_apply, smul_eq_mul, hn.2, castPt, div_mul_cancel₀ _ pi.ne']
    have small := (norm_le_pi_norm _ i).trans (hbound n)
    rw [Pi.sub_apply, contacti, ← Pi.sub_apply, ← eq, Real.norm_eq_abs] at small
    have lt : (y n i : ℝ) < N := ((le_abs_self _).trans small).trans_lt hN
    exact ⟨⟨y n i, by exact_mod_cast lt⟩, rfl⟩
  obtain ⟨b, hb⟩ := Ultrafilter.eventually_exists_iff.mp bounded
  refine ⟨y, h, i, b.val, ?_, hb, decomp, hmem⟩
  have tlim : Tendsto (fun n => (T n)⁻¹ * t n) (U : Filter α) (𝓝 1) := by
    have h := (tendsto_pi_nhds.mp lim i).div_const (v i)
    rw [div_self pi.ne'] at h
    refine h.congr' ?_
    filter_upwards [hi] with n hn
    simp only [Pi.smul_apply, smul_eq_mul, castPt, hn.2, mul_div_assoc]
  have main : Tendsto (fun n => ((T n)⁻¹ * t n) • v) (U : Filter α) (𝓝 v) := by
    simpa using tlim.smul (tendsto_const_nhds (x := v))
  have err := bounded_scaled U T large (fun n => t n • v - castPt (h n)) K hbound
  have sub := (lim.sub main).add err
  rw [sub_self, add_zero] at sub
  unfold Small
  refine sub.congr' (Eventually.of_forall fun n => ?_)
  simp only [eq n, smul_sub, smul_smul]
  abel

#print axioms residual

end RTA101.Grid
