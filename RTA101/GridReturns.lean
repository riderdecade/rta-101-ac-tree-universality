import Mathlib

/-!
Integer points near a ray. Differences of two members of a convergent
subsequence of fractional parts give arbitrarily late returns. The spans of
the open tubes stabilize by finite dimensionality.
-/

namespace RTA101.Grid
open Set Module
variable {r : ℕ}

/-- Simultaneous approximation by integers, with an arbitrary lower bound
on the multiplier. This includes the zero vector and dimension zero. -/
theorem large_return (v : Fin r → ℝ) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ z : Fin r → ℤ, ‖(fun i => (z i : ℝ)) - (n : ℝ) • v‖ < ε := by
  let f (m : ℕ) (i : Fin r) := Int.fract ((m : ℝ) * v i)
  have hf (m : ℕ) : f m ∈ Icc (0 : Fin r → ℝ) (fun _ => 1) :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  obtain ⟨a, _, φ, hφ, ha⟩ := isCompact_Icc.tendsto_subseq hf
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (by positivity)
  let l := φ k + N + 1
  have hkl : k ≤ l := by
    have : k ≤ φ k := hφ.id_le k
    unfold l
    omega
  have hlate : φ k + N < φ l := hφ.id_le l
  have hclose : dist (f (φ k)) (f (φ l)) < ε := by
    have left : dist (f (φ k)) a < ε / 2 := hk k le_rfl
    have right : dist (f (φ l)) a < ε / 2 := hk l hkl
    rw [dist_comm] at right
    exact (dist_triangle _ a _).trans_lt (by linarith)
  let z (i : Fin r) : ℤ := ⌊(φ l : ℝ) * v i⌋ - ⌊(φ k : ℝ) * v i⌋
  refine ⟨φ l - φ k, by omega, z, ?_⟩
  have hd : (fun i => (z i : ℝ)) - ((φ l - φ k : ℕ) : ℝ) • v =
      f (φ k) - f (φ l) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, z, f, Int.fract, Int.cast_sub,
      Nat.cast_sub (show φ k ≤ φ l by omega)]
    ring
  rwa [hd, ← dist_eq_norm]

/-- Integer points within a prescribed distance of the positive ray through v. -/
def tube (v : Fin r → ℝ) (ε : ℝ) : Set (Fin r → ℝ) :=
  {x | ∃ z : Fin r → ℤ, x = (fun i => (z i : ℝ)) ∧ ∃ t : ℝ, 0 < t ∧ ‖x - t • v‖ < ε}

noncomputable def tubeSpan (v : Fin r → ℝ) (ε : ℝ) : Submodule ℝ (Fin r → ℝ) :=
  Submodule.span ℝ (tube v ε)

theorem tubeSpan_mono (v : Fin r → ℝ) {η ε : ℝ} (h : η ≤ ε) :
    tubeSpan v η ≤ tubeSpan v ε := by
  apply Submodule.span_mono
  rintro x ⟨z, hz, t, ht, hx⟩
  exact ⟨z, hz, t, ht, hx.trans_le h⟩

theorem tubeSpan_stable (v : Fin r → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → tubeSpan v η = tubeSpan v ε := by
  classical
  let p (n : ℕ) := ∃ η : ℝ, 0 < η ∧ finrank ℝ (tubeSpan v η) = n
  have h : ∃ n, p n := ⟨_, 1, zero_lt_one, rfl⟩
  obtain ⟨ε, hε, heq⟩ := Nat.find_spec h
  refine ⟨ε, hε, fun η hη hle => Submodule.eq_of_le_of_finrank_le (tubeSpan_mono v hle) ?_⟩
  rw [heq]
  exact Nat.find_min' h ⟨η, hη, rfl⟩

theorem mem_tubeSpan (v : Fin r → ℝ) (ε : ℝ) (hε : 0 < ε) :
    v ∈ tubeSpan v ε := by
  have hc : IsClosed (tubeSpan v ε : Set (Fin r → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional _
  change v ∈ (tubeSpan v ε : Set (Fin r → ℝ))
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨n, hn, z, hz⟩ := large_return v (min ε δ) (lt_min hε hδ) 0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hn
  let y := fun i => (z i : ℝ)
  have hy : y ∈ tubeSpan v ε := Submodule.subset_span (s := tube v ε)
    ⟨z, rfl, n, hn', hz.trans_le (min_le_left _ _)⟩
  refine ⟨(n : ℝ)⁻¹ • y, (tubeSpan v ε).smul_mem _ hy, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hdist : (n : ℝ)⁻¹ • y - v = (n : ℝ)⁻¹ • (y - (n : ℝ) • v) := by
    rw [smul_sub, inv_smul_smul₀ hn'.ne']
  rw [hdist, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn')]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hone))
    (hz.trans_le (min_le_right _ _))

/-- Approximation with an unrestricted real shift. Choose a short independent
family of lattice points near the ray and round its expansion coefficients.
Each fractional remainder costs at most the tube radius, modulo a shift along v. -/
private theorem small_shift (v : Fin r → ℝ) (ε : ℝ) (hε : 0 < ε)
    (stable : ∀ η : ℝ, 0 < η → η ≤ ε → tubeSpan v η = tubeSpan v ε)
    (w : Fin r → ℝ) (hw : w ∈ tubeSpan v ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ z : Fin r → ℤ, ∃ s : ℝ, ‖(fun i => (z i : ℝ)) - s • v - w‖ < δ ∧
      (fun i => (z i : ℝ)) ∈ tubeSpan v ε := by
  classical
  let η := min ε (δ / ((r : ℝ) + 1))
  have hη : 0 < η := lt_min hε (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  obtain ⟨b, hb, hspan, hlin⟩ := exists_linearIndependent ℝ (tube v η)
  let : Finite b := hlin.finite
  let : Fintype b := Fintype.ofFinite b
  let x : b → Fin r → ℝ := Subtype.val
  have hsize : Fintype.card b ≤ r := by simpa using hlin.fintype_card_le_finrank
  have hw' : w ∈ Submodule.span ℝ (range x) := by
    have hxb : range x = b := Subtype.range_coe
    rw [hxb, hspan]
    change w ∈ tubeSpan v η
    rwa [stable η hη hηε]
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw'
  have specs (j : b) : ∃ z : Fin r → ℤ, x j = (fun i => (z i : ℝ)) ∧
      ∃ t : ℝ, 0 < t ∧ ‖x j - t • v‖ < η := hb j.property
  choose z hz ht using specs
  choose t _ht hclose using ht
  let y : Fin r → ℤ := fun i => ∑ j, ⌊a j⌋ * z j i
  let shift : ℝ := ∑ j, -(Int.fract (a j) * t j)
  have hy : (fun i => (y i : ℝ)) = ∑ j, (⌊a j⌋ : ℝ) • x j := by
    funext i
    simp [y, Finset.sum_apply, hz]
  refine ⟨y, shift, ?_, ?_⟩
  · let err : b → Fin r → ℝ := fun j => (-Int.fract (a j)) • (x j - t j • v)
    have ident : (fun i => (y i : ℝ)) - shift • v - w = ∑ j, err j := by
      unfold shift
      rw [hy, ← ha, Finset.sum_smul,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [err, Int.fract]
      module
    have bound (j : b) : ‖err j‖ ≤ η := by
      unfold err
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans (hclose j).le
    rw [ident]
    calc
      ‖∑ j, err j‖ ≤ ∑ j, ‖err j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : b, η := Finset.sum_le_sum fun j _ => bound j
      _ = (Fintype.card b : ℝ) * η := by simp
      _ < ((r : ℝ) + 1) * η := by
        apply mul_lt_mul_of_pos_right _ hη
        have : (Fintype.card b : ℝ) ≤ r := by exact_mod_cast hsize
        linarith
      _ ≤ δ := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < r + 1)).mp (min_le_right _ _)
  · rw [hy]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact tubeSpan_mono v hηε (Submodule.subset_span (s := tube v η) (hb j.property))

/-- Approximate every vector in the stable span by an integer vector minus
a multiple of the ray, retaining the span constraint and a lower bound on time. -/
theorem dense_tube (v : Fin r → ℝ) (ε : ℝ) (hε : 0 < ε)
    (stable : ∀ η : ℝ, 0 < η → η ≤ ε → tubeSpan v η = tubeSpan v ε)
    (w : Fin r → ℝ) (hw : w ∈ tubeSpan v ε) (δ : ℝ) (hδ : 0 < δ) (N : ℝ) :
    ∃ z : Fin r → ℤ, ∃ t : ℝ, N < t ∧ ‖(fun i => (z i : ℝ)) - t • v - w‖ < δ ∧
      (fun i => (z i : ℝ)) ∈ tubeSpan v ε := by
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨y, s, hy, hys⟩ := small_shift v ε hε stable w hw (δ / 2) hhalf
  obtain ⟨m, hm⟩ := exists_nat_gt (N - s)
  obtain ⟨n, hn, z, hz⟩ := large_return v (min ε (δ / 2)) (lt_min hε hhalf) m
  have hnm : (m : ℝ) < n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hnm
  have hzs : (fun i => (z i : ℝ)) ∈ tubeSpan v ε :=
    Submodule.subset_span (s := tube v ε) ⟨z, rfl, n, hn', hz.trans_le (min_le_left _ _)⟩
  refine ⟨y + z, s + (n : ℝ), by linarith, ?_, ?_⟩
  · have heq : (fun i => ((y + z) i : ℝ)) - (s + (n : ℝ)) • v - w =
        ((fun i => (y i : ℝ)) - s • v - w) + ((fun i => (z i : ℝ)) - (n : ℝ) • v) := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
      ring
    rw [heq]
    have hsmall := hz.trans_le (min_le_right _ _)
    exact (norm_add_le _ _).trans_lt (by linarith)
  · have heq : (fun i => ((y + z) i : ℝ)) = (fun i => (y i : ℝ)) + (fun i => (z i : ℝ)) := by
      funext i
      simp
    rw [heq]
    exact (tubeSpan v ε).add_mem hys hzs

#print axioms dense_tube

#print axioms large_return
#print axioms tubeSpan_stable
#print axioms mem_tubeSpan

end RTA101.Grid
