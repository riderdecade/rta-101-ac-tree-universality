import RTA101.GridCone

namespace RTA101.Grid

variable {r : Nat}

theorem posHull_subset_span (S : Finset (Z r)) :
    posHull S ⊆ Submodule.span ℝ (realVec '' (S : Set (Z r))) := by
  rintro x ⟨c, _, rfl⟩
  apply Submodule.sum_mem
  intro z hz
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hz))

/-- If a finite positive hull contains a relative neighborhood in H,
then its linear span contains H, even for v = 0 or H = ⊥. -/
theorem finite_cone_span (H : Submodule ℝ (E r)) (v : E r) (hv : v ∈ H)
    (S : Finset (Z r)) (ε : ℝ) (hε : 0 < ε)
    (nbd : ∀ x ∈ H, ‖x - v‖ < ε → x ∈ posHull S) :
    H ≤ Submodule.span ℝ (realVec '' (S : Set (Z r))) := by
  intro x hx
  let M := Submodule.span ℝ (realVec '' (S : Set (Z r)))
  have m : v ∈ M := posHull_subset_span S (nbd v hv (by simpa using hε))
  let a := ε / (‖x‖ + 1)
  have ha : 0 < a := by unfold a; positivity
  have small : ‖v + a • x - v‖ < ε := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc
      a * ‖x‖ < a * (‖x‖ + 1) := by nlinarith
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have m' : v + a • x ∈ M :=
    posHull_subset_span S (nbd _ (H.add_mem hv (H.smul_mem a hx)) small)
  have diff := M.smul_mem a⁻¹ (M.sub_mem m' m)
  rwa [add_sub_cancel_left, inv_smul_smul₀ ha.ne'] at diff

#print axioms finite_cone_span

end RTA101.Grid
