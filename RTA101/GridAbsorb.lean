import RTA101.GridBridge
import RTA101.GridConductor

/-!
A finite cone with a lattice conductor absorbs corrections that vanish
at the scale of the limit direction. A congruence criterion separately
ensures membership in the generated lattice. Only after subtracting the
conductor do we invoke the relative neighborhood hypothesis.
-/

namespace RTA101.Grid
open Filter Topology

variable {α : Type} {r : Nat}

private theorem fromLift {S : Finset (Pt r)} {x : Z r}
    (hx : x ∈ AddSubmonoid.closure (liftPt '' (S : Set (Pt r)))) :
    ∃ y ∈ AddSubmonoid.closure (S : Set (Pt r)), liftPt y = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, AddSubmonoid.subset_closure hy, rfl⟩
  | zero => exact ⟨0, zero_mem _, liftPt_zero⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact ⟨x + y, add_mem hx hy, liftPt_add x y⟩

private theorem realLift (x : Pt r) : realVec (liftPt x) = castPt x := by
  ext i
  simp [realVec, liftPt, castPt]

private theorem realSub (x y : Z r) : realVec (x - y) = realVec x - realVec y := by
  ext i
  simp [realVec]

private theorem liftedMem (H : Submodule ℝ (E r)) (S : Finset (Pt r))
    (hs : ∀ d ∈ S, castPt d ∈ H) {t : Z r}
    (ht : t ∈ AddSubmonoid.closure (liftPt '' (S : Set (Pt r)))) :
    realVec t ∈ H := by
  obtain ⟨y, hy, rfl⟩ := fromLift ht
  clear ht
  rw [realLift]
  induction hy using AddSubmonoid.closure_induction with
  | mem z hz => exact hs z hz
  | zero => simp
  | add a b _ _ ha hb =>
    rw [castPt_add]
    exact H.add_mem ha hb

/-- Equal residues modulo a positive lattice index give a difference in
the lattice, regardless of the signs of its coordinates. -/
theorem scaled_member (H : Submodule ℝ (E r)) (L : AddSubgroup (Z r))
    (k : Nat) (kp : 0 < k)
    (idx : ∀ z : Z r, realVec z ∈ H → k • z ∈ L)
    (u w : Pt r) (hu : castPt u ∈ H) (hw : castPt w ∈ H)
    (modEq : ∀ i, Nat.ModEq k (u i) (w i)) : liftPt u - liftPt w ∈ L := by
  choose z hz using fun i => Nat.modEq_iff_dvd.mp (modEq i).symm
  have hmul : k • z = liftPt u - liftPt w := by
    ext i
    simp [liftPt, hz i]
  have hreal : realVec (k • z) = (k : ℝ) • realVec z := by
    ext i
    simp [realVec]
  rw [← hmul]
  apply idx
  have he := H.sub_mem hu hw
  rw [← realLift, ← realLift, ← realSub, ← hmul, hreal] at he
  have hk : (k : ℝ) ≠ 0 := by positivity
  simpa only [inv_smul_smul₀ hk] using H.smul_mem (k : ℝ)⁻¹ he

private theorem rescale (S : Finset (Z r)) (x : E r) (s : ℝ)
    (hs : 0 < s) (hx : s⁻¹ • x ∈ posHull S) : x ∈ posHull S := by
  obtain ⟨c, hc, eq⟩ := hx
  refine ⟨fun z => s * c z, fun z hz => mul_nonneg hs.le (hc z hz), ?_⟩
  have h := congrArg (fun y : E r => s • y) eq
  simpa only [smul_inv_smul₀ hs.ne', Finset.smul_sum, mul_smul] using h

/-- All choices of small corrections are allowed, provided they eventually
belong to the indicated subspace and generated lattice. -/
theorem absorb (U : Ultrafilter α) (T : α → ℝ)
    (large : Tendsto T (U : Filter α) atTop) (h : α → Pt r)
    (H : Submodule ℝ (E r)) (hh : ∀ n, castPt (h n) ∈ H)
    (v : E r) (lim : Tendsto (fun n => (T n)⁻¹ • castPt (h n)) (U : Filter α) (𝓝 v))
    (a : Pt r) (ha : castPt a ∈ H) (S : Finset (Pt r))
    (hs : ∀ d ∈ S, castPt d ∈ H)
    (res : ∀ᶠ n in U, liftPt (h n) - liftPt a ∈
      AddSubgroup.closure (liftPt '' (S : Set (Pt r))))
    (cone : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ H, ‖x - v‖ < ε → x ∈ posHull (S.image liftPt)) :
    Absorbs U T h H a S := by
  intro e small corr
  obtain ⟨ε, hp, near⟩ := cone
  obtain ⟨t, ht, shift⟩ := conductor (S.image liftPt)
  rw [Finset.coe_image] at ht
  have htH := liftedMem H S hs ht
  have htG := AddSubgroup.le_closure_toAddSubmonoid _ ht
  let f := fun n => liftPt (h n) - liftPt a - liftPt (e n) - t
  have repr (n) : realVec (f n) = castPt (h n) - castPt a - castPt (e n) - realVec t := by
    simp only [f, realSub, realLift]
  have inv : Tendsto (fun n => (T n)⁻¹) (U : Filter α) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp large
  have fixed (z : E r) : Tendsto (fun n => (T n)⁻¹ • z) (U : Filter α) (𝓝 0) := by
    simpa only [zero_smul] using inv.smul (tendsto_const_nhds (x := z))
  unfold Small at small
  have dir : Tendsto (fun n => (T n)⁻¹ • realVec (f n)) (U : Filter α) (𝓝 v) := by
    simpa only [repr, smul_sub, sub_zero] using
      ((lim.sub (fixed (castPt a))).sub small).sub (fixed (realVec t))
  have close := Metric.tendsto_nhds.mp dir ε hp
  filter_upwards [corr, res, large.eventually (eventually_gt_atTop (0 : ℝ)), close]
    with n hn hr hnpos he
  have hg : f n ∈ AddSubgroup.closure (liftPt '' (S : Set (Pt r))) := by
    exact sub_mem (sub_mem hr hn.2) htG
  have hsH : realVec (f n) ∈ H := by
    rw [repr]
    exact H.sub_mem (H.sub_mem (H.sub_mem (hh n) ha) hn.1) htH
  have hc := rescale (S.image liftPt) (realVec (f n)) (T n) hnpos
    (near _ (H.smul_mem (T n)⁻¹ hsH) (by simpa only [dist_eq_norm] using he))
  have hm := shift (f n) (by simpa only [Finset.coe_image] using hg) hc
  rw [Finset.coe_image] at hm
  obtain ⟨y, hy, eqy⟩ := fromLift hm
  refine ⟨y, hy, ?_⟩
  have eq : liftPt (h n) = liftPt (a + e n + y) := by
    rw [liftPt_add, liftPt_add, eqy]
    dsimp only [f]
    abel
  funext i
  exact Int.ofNat_inj.mp (congrFun eq i)

#print axioms scaled_member
#print axioms absorb

end RTA101.Grid
