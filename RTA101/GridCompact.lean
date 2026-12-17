import RTA101.FlatFromCover

/-!
A compactness formulation of the finite grid cover. All use of ultrafilters
is in proofs. No filter or choice of a run is used to evaluate the solver.
-/

namespace RTA101.Grid
open Filter Topology

abbrev Pt (r : Nat) := Fin r → Nat
variable {r : Nat} {α : Type}

def Contains (a : Pt r) (S : Finset (Pt r)) (x : Pt r) : Prop :=
  ∃ y ∈ AddSubmonoid.closure (S : Set (Pt r)), x = a + y

def Local (r : Nat) : Prop :=
  ∀ (R : Pt r → Pt r → Prop), WellQuasiOrdered R →
    ∀ (α : Type) (U : Ultrafilter α) (x : α → Pt r),
      ∃ a S, (∀ d ∈ (S : Finset (Pt r)), R a (a + d)) ∧
        ∀ᶠ n in U, Contains a S (x n)

theorem cover_of_local (h : ∀ r, Local r) : WQOGridCover := by
  classical
  intro r R wqo
  let C := {p : Pt r × Finset (Pt r) // ∀ d ∈ p.2, R p.1 (p.1 + d)}
  by_contra bad
  have avoid : ∀ B : Finset C, ∃ x, ∀ p ∈ B, ¬ Contains p.val.1 p.val.2 x := by
    intro B
    by_contra! fail
    apply bad
    refine ⟨B.image Subtype.val, ?_, ?_⟩
    · intro p hp
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      exact a.property
    · intro x
      obtain ⟨a, ha, hx⟩ := fail x
      exact ⟨a.val, Finset.mem_image_of_mem _ ha, hx⟩
  choose x hx using avoid
  let U := Ultrafilter.of (atTop : Filter (Finset C))
  obtain ⟨a, S, valid, large⟩ := h r R wqo _ U x
  let p : C := ⟨(a,S), valid⟩
  have seen : ∀ᶠ B in U, ({p} : Finset C) ⊆ B :=
    (eventually_ge_atTop ({p} : Finset C)).filter_mono (Ultrafilter.of_le _)
  obtain ⟨B, mem, cov⟩ := (seen.and large).exists
  exact hx B p (mem (Finset.mem_singleton_self p)) cov

theorem local_zero : Local 0 := by
  intro R _ α U x
  refine ⟨0, ∅, by simp, Eventually.of_forall fun n => ?_⟩
  exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩

def castPt (x : Pt r) : Fin r → ℝ := fun i => (x i : ℝ)
def liftPt (x : Pt r) : Fin r → ℤ := fun i => (x i : ℤ)

@[simp] theorem castPt_add (a b : Pt r) :
    castPt (a + b) = castPt a + castPt b := by
  ext i; simp [castPt]

@[simp] theorem castPt_zero : castPt (0 : Pt r) = 0 := by ext; simp [castPt]

@[simp] theorem liftPt_add (a b : Pt r) :
    liftPt (a + b) = liftPt a + liftPt b := by
  ext i; simp [liftPt]

@[simp] theorem liftPt_zero : liftPt (0 : Pt r) = 0 := by ext; simp [liftPt]

/-- The chosen normalization keeps all coordinates in [0,1]. -/
def height (x : Pt r) : Nat := Finset.univ.sup x

theorem height_ge (x : Pt r) (i : Fin r) : x i ≤ height x :=
  Finset.le_sup (f := x) (Finset.mem_univ i)

theorem const_or_large (U : Ultrafilter α) (x : α → Pt r) :
    (∃ b, ∀ᶠ n in U, x n = b) ∨
    Tendsto (fun n => (height (x n) : ℝ)) (U : Filter α) atTop := by
  classical
  by_cases h : Tendsto (fun n => height (x n)) (U : Filter α) atTop
  · exact .inr (tendsto_natCast_atTop_atTop.comp h)
  left
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨N, fail⟩ := h
  have small : ∀ᶠ i in U, height (x i) < N := by
    exact fail
  have bounded : ∀ᶠ i in U, ∃ b : Fin r → Fin N, x i = fun j => (b j).val := by
    filter_upwards [small] with i hi
    exact ⟨fun j => ⟨x i j, lt_of_le_of_lt (height_ge _ _) hi⟩, rfl⟩
  obtain ⟨b, hb⟩ := Ultrafilter.eventually_exists_iff.mp bounded
  exact ⟨_, hb⟩

theorem limit_direction (U : Ultrafilter α) (x : α → Pt r)
    (large : Tendsto (fun n => (height (x n) : ℝ)) (U : Filter α) atTop) :
    ∃ v : Fin r → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧
      Tendsto (fun n => (height (x n) : ℝ)⁻¹ • castPt (x n)) (U : Filter α) (𝓝 v) := by
  let y := fun n => (height (x n) : ℝ)⁻¹ • castPt (x n)
  have pos := large.eventually (eventually_gt_atTop (0 : ℝ))
  have on : ∀ᶠ n in U, ‖y n‖ = 1 := by
    filter_upwards [pos] with n hn
    have hne : Nonempty (Fin r) := by
      by_contra! hh
      simp [height] at hn
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (x n)
    have hnorm : ‖castPt (x n)‖ = (height (x n) : ℝ) := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        simpa [castPt] using height_ge (x n) j
      · have h := norm_le_pi_norm (castPt (x n)) i
        change height (x n) = x n i at hi
        rw [hi]
        simpa [castPt] using h
    dsimp only [y]
    rw [norm_smul, hnorm, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have inside : Metric.sphere (0 : Fin r → ℝ) 1 ∈ U.map y := by
    change ∀ᶠ n in U, y n ∈ Metric.sphere (0 : Fin r → ℝ) 1
    simpa [Metric.mem_sphere] using on
  obtain ⟨v, hv, lim⟩ := (isCompact_sphere (0 : Fin r → ℝ) 1).ultrafilter_le_nhds' _ inside
  have hlim : Tendsto y (U : Filter α) (𝓝 v) := lim
  refine ⟨v, fun i => ?_, ?_, hlim⟩
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pi_nhds.mp hlim i) (Eventually.of_forall fun n => by
        simp only [y, Pi.smul_apply, smul_eq_mul, castPt]; positivity)
  · intro eq
    simp [eq] at hv

end RTA101.Grid
