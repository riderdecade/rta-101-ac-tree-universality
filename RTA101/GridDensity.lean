import RTA101.GridBridge
import RTA101.GridReturns

/-!
Inside the stabilized integral tube span, arbitrarily late returns meet
every open target, even after fixing finitely many compatible residues.
-/

namespace RTA101.Grid
open Filter Topology

variable {r : Nat} {α : Type}

theorem matches_all (U : Ultrafilter α) (h : α → Pt r) (m : Nat) (hm : 0 < m) :
    ∃ n, Match U h (h n) m := by
  have ev : ∀ᶠ n in U, ∃ b : Fin r → Fin m, ∀ i, (h n i) % m = (b i).val :=
    Eventually.of_forall fun n => ⟨fun i => ⟨_, Nat.mod_lt _ hm⟩, fun _ => rfl⟩
  obtain ⟨b, hb⟩ := Ultrafilter.eventually_exists_iff.mp ev
  obtain ⟨n, hn⟩ := hb.exists
  exact ⟨n, hb.mono fun j hj i => (hn i).trans (hj i).symm⟩

private theorem zero_coord {v : Fin r → ℝ} {ε : ℝ} (he : ε < 1)
    (i : Fin r) (hi : v i = 0) (x : Fin r → ℝ) (hx : x ∈ tubeSpan v ε) : x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl, t, _, ht⟩ := hx
    have bound := (norm_le_pi_norm ((fun i => (z i : ℝ)) - t • v) i).trans_lt (ht.trans he)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hi, mul_zero, sub_zero,
      Real.norm_eq_abs] at bound
    have eq : z i = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast bound)
    simp [eq]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem dense_nat (v : Fin r → ℝ) (nn : ∀ i, 0 ≤ v i) (ε : ℝ)
    (hε : 0 < ε) (he : ε < 1)
    (stable : ∀ η : ℝ, 0 < η → η ≤ ε → tubeSpan v η = tubeSpan v ε)
    (w : Fin r → ℝ) (hw : w ∈ tubeSpan v ε) (δ : ℝ) (hδ : 0 < δ) (N : ℝ) :
    ∃ u : Pt r, castPt u ∈ tubeSpan v ε ∧ ∃ t : ℝ, N < t ∧
       ‖castPt u - t • v - w‖ < δ := by
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun i => (δ - w i) / v i)
  obtain ⟨z, t, ht, bound, inside⟩ :=
    dense_tube v ε hε stable w hw δ hδ (max N B)
  have pos (i) : 0 ≤ z i := by
    have h : (0 : ℝ) ≤ (z i : ℝ) := by
      rcases (nn i).eq_or_lt with hz | hp
      · exact (zero_coord he i hz.symm _ inside).symm.le
      have hg := (div_lt_iff₀ hp).mp
        ((hB (Set.mem_range_self i)).trans_lt (lt_of_le_of_lt (le_max_right _ _) ht))
      have close := (norm_le_pi_norm ((fun i => (z i : ℝ)) - t • v - w) i).trans_lt bound
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_lt] at close
      linarith
    exact_mod_cast h
  let u : Pt r := fun i => (z i).toNat
  have eq : castPt u = fun i => (z i : ℝ) := by
    funext i
    change ((z i).toNat : ℝ) = (z i : ℝ)
    exact_mod_cast Int.toNat_of_nonneg (pos i)
  exact ⟨u, eq.symm ▸ inside, t, lt_of_le_of_lt (le_max_left _ _) ht,
    by rwa [eq]⟩

def Congruences (U : Ultrafilter α) (h : α → Pt r) (M : Finset Nat) (x : Pt r) :=
  ∀ m ∈ M, 0 < m → Match U h x m

/-- The target set is open in the ambient space and meets the tube span. -/
theorem dense_returns (U : Ultrafilter α) (h : α → Pt r)
    (v : Fin r → ℝ) (nn : ∀ i, 0 ≤ v i) (ε : ℝ) (hε : 0 < ε) (he : ε < 1)
    (stable : ∀ η : ℝ, 0 < η → η ≤ ε → tubeSpan v η = tubeSpan v ε)
    (hh : ∀ n, castPt (h n) ∈ tubeSpan v ε)
    (O : Set (Fin r → ℝ)) (ho : IsOpen O) (meet : ∃ w ∈ tubeSpan v ε, w ∈ O)
    (N : ℝ) (M : Finset Nat) :
    ∃ x : Pt r, castPt x ∈ tubeSpan v ε ∧ Congruences U h M x ∧
      ∃ t : ℝ, N < t ∧ castPt x - t • v ∈ O := by
  classical
  let m := ∏ k ∈ M, max k 1
  have hm : 0 < m := Finset.prod_pos (fun k _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨n, hn⟩ := matches_all U h m hm
  let a := h n
  obtain ⟨w, hw, wo⟩ := meet
  obtain ⟨δ, hδ, sub⟩ := Metric.isOpen_iff.mp ho w wo
  let z := (m : ℝ)⁻¹ • (w - castPt a)
  have hz : z ∈ tubeSpan v ε := Submodule.smul_mem _ _
    (Submodule.sub_mem _ hw (hh n))
  obtain ⟨u, hu, t, ht, bound⟩ := dense_nat v nn ε hε he stable z hz
    (δ / m) (div_pos hδ mp) (N / m)
  have cast : castPt (a + m • u) = castPt a + (m : ℝ) • castPt u := by
    ext i
    simp [castPt, nsmul_eq_mul]
  refine ⟨a + m • u, ?_, ?_, m * t, ?_, ?_⟩
  · rw [cast]
    exact Submodule.add_mem _ (hh n) (Submodule.smul_mem _ _ hu)
  · intro k hk kp
    have dv : k ∣ m := by
      have dvd := Finset.dvd_prod_of_mem (fun k : ℕ => max k 1) hk
      simpa only [max_eq_left (show 1 ≤ k from kp)] using dvd
    filter_upwards [hn] with j hj
    intro i
    apply Nat.ModEq.of_dvd dv
    change (a i + m * u i) % m = (h j i) % m
    simpa [Nat.add_mod] using (show a i % m = h j i % m from hj i)
  · rw [mul_comm]
    exact (div_lt_iff₀ mp).mp ht
  · apply sub
    rw [Metric.mem_ball, dist_eq_norm, cast]
    have eq : castPt a + (m : ℝ) • castPt u - ((m : ℝ) * t) • v - w =
        (m : ℝ) • (castPt u - t • v - z) := by
      rw [smul_sub, smul_sub, smul_smul, show (m : ℝ) • z = w - castPt a from
        smul_inv_smul₀ mp.ne' _]
      abel
    rw [eq, norm_smul, Real.norm_of_nonneg mp.le, mul_comm]
    exact (lt_div_iff₀ mp).mp bound

end RTA101.Grid
