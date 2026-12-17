import RTA101.GridBridge

/-!
A coefficient on any nonzero period is bounded by a coordinate of the
small remainder. Passing to norms removes the sign of the real scale.
-/

namespace RTA101.Grid
open Filter Topology

theorem small_combination {r : Nat} {α : Type} (U : Ultrafilter α)
    (T : α → ℝ) (y : α → Pt (r + 1)) (small : Small U T y) (i : Fin (r + 1))
    (S : Finset (Pt r)) (c : α → Pt r → Nat) (a : Pt r → Pt (r + 1))
    (ha : a 0 = 0)
    (bound : ∀ᶠ n in U, ∀ d ∈ S, ∀ j : Fin r, c n d * d j ≤ y n (i.succAbove j)) :
    Small U T (fun n => ∑ d ∈ S, c n d • a d) := by
  classical
  have term (d) (hd : d ∈ S) :
      Tendsto (fun n => ((T n)⁻¹ * (c n d : ℝ)) • castPt (a d))
        (U : Filter α) (𝓝 0) := by
    by_cases h : d = 0
    · simp [h, ha]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have pos : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr hj
    have hlim := tendsto_pi_nhds.mp small (i.succAbove j)
    have scalar : Tendsto (fun n => (T n)⁻¹ * (c n d : ℝ)) (U : Filter α) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hy : Tendsto (fun n => ‖(T n)⁻¹ * (y n (i.succAbove j) : ℝ)‖)
          (U : Filter α) (𝓝 0) := by
        simpa only [Pi.smul_apply, smul_eq_mul, castPt, Pi.zero_apply, norm_zero] using hlim.norm
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hy
      filter_upwards [bound] with n hn
      have le : c n d ≤ y n (i.succAbove j) :=
        (Nat.le_mul_of_pos_right _ pos).trans (hn d hd j)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (norm_nonneg _)
    simpa using scalar.smul (tendsto_const_nhds (x := castPt (a d)))
  have cast_sum (n : α) :
      castPt (∑ d ∈ S, c n d • a d) = ∑ d ∈ S, (c n d : ℝ) • castPt (a d) := by
    funext k
    simp [castPt, Finset.sum_apply]
  unfold Small
  simpa only [cast_sum, Finset.smul_sum, smul_smul, Finset.sum_const_zero] using
    tendsto_finsetSum (a := fun _ => (0 : Fin (r + 1) → ℝ)) S term

#print axioms small_combination
end RTA101.Grid
