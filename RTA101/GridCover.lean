import RTA101.GridLift
import RTA101.GridRich
import RTA101.GridFiber
import RTA101.GridResidual

/-!
Induction on the number of coefficients. Along any ultrafilter we peel off
the leading direction and round inside its stable tube span. The residual
is negligible in comparison and has an eventually fixed coordinate. A
scheduled family of lattice cones permits the induction to be lifted to
the original well quasi-order. Compactness then gives a finite cover.
-/

namespace RTA101
namespace Grid
open Filter Topology

theorem local_grid (r : Nat) : Local r := by
  induction r with
  | zero => exact local_zero
  | succ r ih =>
    intro R wqo α U x
    rcases const_or_large U x with ⟨a, stable⟩ | large
    · refine ⟨a, ∅, by simp, ?_⟩
      filter_upwards [stable] with n hn
      exact ⟨0, zero_mem _, by simpa using hn⟩
    let T := fun n => (height (x n) : ℝ)
    obtain ⟨v, nn, nz, lim⟩ := limit_direction U x large
    obtain ⟨δ, δp, same⟩ := tubeSpan_stable v
    let ε := min δ (1 / 2)
    have pos : 0 < ε := lt_min δp (by norm_num)
    have lt : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have sub : ε ≤ δ := min_le_left _ _
    have stable : ∀ η : ℝ, 0 < η → η ≤ ε → tubeSpan v η = tubeSpan v ε :=
      fun η hη le => (same η hη (le.trans sub)).trans (same ε pos sub).symm
    let H := tubeSpan v ε
    obtain ⟨y, h, i, b, small, fixed, split, hh⟩ :=
      residual U x T large v nn nz lim ε pos lt
    have limitH : Tendsto (fun n => (T n)⁻¹ • castPt (h n)) (U : Filter α) (𝓝 v) := by
      have diff := lim.sub (show Tendsto (fun n => (T n)⁻¹ • castPt (y n))
        (U : Filter α) (𝓝 0) from small)
      rw [sub_zero] at diff
      apply diff.congr'
      filter_upwards with n
      change (T n)⁻¹ • castPt (x n) - (T n)⁻¹ • castPt (y n) = _
      rw [split n, castPt_add, smul_add, add_sub_cancel_left]
    apply local_lift ih R wqo U x y h T H small i b fixed split
    intro z M
    obtain ⟨a, ha, prior, rich, mods⟩ := rich_anchor U h v nn ε pos lt stable hh R wqo z M
    obtain ⟨k, fiber⟩ := fiber_of_rich U T large h H hh v (mem_tubeSpan v ε pos)
      limitH R z a ha rich mods
    exact ⟨a, k, fiber, prior⟩

end Grid

theorem gridCover : WQOGridCover := Grid.cover_of_local Grid.local_grid

/-- The single linear target case of Leroux's subreachability lemma. -/
theorem linearSubsetFlat_proved : LinearSubsetFlat :=
  linearSubsetFlat_of_gridCover gridCover

#print axioms gridCover
#print axioms linearSubsetFlat_proved

end RTA101
