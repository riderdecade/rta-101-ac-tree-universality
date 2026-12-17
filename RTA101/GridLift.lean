import RTA101.GridBridge
import RTA101.GridSmall
import RTA101.GridSchedule

/-!
Lift the inductive cover on a coordinate slice to the whole grid.
The lift contributes one difference of fiber bases per lower-dimensional
generator. These differences stay in the requisite lattice by scheduling.
Their weighted sum is small and hence absorbed by the chosen fiber.
-/

namespace RTA101.Grid
open Filter Topology

variable {r : Nat}

private def pad (i : Fin (r+1)) (b : Nat) (z : Pt r) : Pt (r+1) :=
  i.insertNth (α := fun _ => Nat) b z

private theorem pad_add (i : Fin (r+1)) (b : Nat) (z d : Pt r) :
    pad i b (z + d) = pad i b z + pad i 0 d := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [pad]

private def padHom (i : Fin (r+1)) : Pt r →+ Pt (r+1) where
  toFun := pad i 0
  map_zero' := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [pad]
  map_add' := pad_add i 0

private theorem pad_restore (i : Fin (r+1)) (b : Nat) (p : Pt (r+1)) (h : p i = b) :
    pad i b (fun j => p (i.succAbove j)) = p := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [pad, h]

private def castHom (n : Nat) : Pt n →+ (Fin n → ℝ) :=
  ⟨⟨castPt, castPt_zero⟩, castPt_add⟩

private def liftHom (n : Nat) : Pt n →+ (Fin n → ℤ) :=
  ⟨⟨liftPt, liftPt_zero⟩, liftPt_add⟩

private theorem liftCombination {s : Nat} (S : Finset (Pt r))
    (a : Pt r → Pt s) (c : Pt r → Nat) (H : Submodule ℝ (Fin s → ℝ))
    (L : AddSubgroup (Fin s → ℤ))
    (h : ∀ d ∈ S, castPt (a d) ∈ H ∧ liftPt (a d) ∈ L) :
    castPt (∑ d ∈ S, c d • a d) ∈ H ∧ liftPt (∑ d ∈ S, c d • a d) ∈ L := by
  change castHom s _ ∈ H ∧ liftHom s _ ∈ L
  simp only [map_sum, map_nsmul]
  constructor
  · exact H.sum_mem fun d hd => H.toAddSubmonoid.nsmul_mem (h d hd).1 _
  · exact L.sum_mem fun d hd => L.nsmul_mem (h d hd).2 _

theorem local_lift (ih : Local r) (R : Pt (r+1) → Pt (r+1) → Prop)
    (wqo : WellQuasiOrdered R) {α : Type} (U : Ultrafilter α)
    (x y h : α → Pt (r+1)) (T : α → ℝ) (H : Submodule ℝ (Fin (r+1) → ℝ))
    (small : Small U T y) (i : Fin (r+1)) (b : Nat)
    (fixed : ∀ᶠ n in U, y n i = b) (split : ∀ n, x n = y n + h n)
    (avail : ∀ z : Pt (r+1), ∀ M : Finset ℕ, ∃ a k, Fiber U T h H R z a k ∧
      ∀ m ∈ M, 0 < m → Match U h a m) :
    ∃ a S, (∀ d ∈ (S : Finset (Pt (r+1))), R a (a + d)) ∧
      ∀ᶠ n in U, Contains a S (x n) := by
  classical
  obtain ⟨a, k, rank, fiber, later⟩ := scheduled
    (fun z : Pt r => Fiber U T h H R (pad i b z))
    (fun u m => 0 < m → Match U h u m)
    (fun z => avail (pad i b z))
  let g := fun z => pad i b z + a z
  let q := fun n j => y n (i.succAbove j)
  obtain ⟨z, S, valid, covered⟩ := ih _
    (wqo_lift wqo g (fun j => (a j, rank j))) α U q
  obtain ⟨ha, hk, F, good, lat, absorb⟩ := fiber z
  let offset := fun d => a (z + d) - a z
  let delta := fun d => padHom i d + offset d
  let L := AddSubgroup.closure (liftPt '' (F : Set (Pt (r+1))))
  have off (d) (hd : d ∈ S) : a z + offset d = a (z + d) :=
    add_tsub_cancel_of_le (valid d hd).1.1
  have inSpace (d) (hd : d ∈ S) : castPt (offset d) ∈ H ∧ liftPt (offset d) ∈ L := by
    have diff (f : Pt (r+1) →+ (Fin (r+1) → ℝ)) :
        f (offset d) = f (a (z+d)) - f (a z) := by
      rw [eq_sub_iff_add_eq, add_comm (f (offset d)), ← map_add, off d hd]
    constructor
    · change castHom _ _ ∈ H
      rw [diff]
      exact H.sub_mem (fiber _).1 ha
    · by_cases eq : z = z + d
      · have hzero : offset d = 0 := by unfold offset; rw [← eq, tsub_self]
        rw [hzero, liftPt_zero]
        exact L.zero_mem
      have matchd := later z (z+d) (valid d hd).1.2 eq hk
      have shift := lat _ (fiber _).1 matchd
      rw [← off d hd, liftPt_add, add_sub_cancel_left] at shift
      exact shift
  have expansion : ∀ n, Contains z S (q n) → ∃ c : Pt r → Nat,
      q n = z + ∑ d ∈ S, c d • d := by
    rintro n ⟨u, hu, eq⟩
    obtain ⟨c, _, hc⟩ := AddSubmonoid.mem_closure_finset.mp hu
    exact ⟨c, by rw [hc, eq]⟩
  choose! c hc using expansion
  have eq : ∀ᶠ n in U, q n = z + ∑ d ∈ S, c n d • d :=
    covered.mono fun n hn => hc n hn
  have bound : ∀ᶠ n in U, ∀ d ∈ S, ∀ j, c n d * d j ≤ y n (i.succAbove j) := by
    filter_upwards [eq] with n hn
    intro d hd j
    have hj := congrFun hn j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    change c n d * d j ≤ q n j
    rw [hj]
    exact (Finset.single_le_sum (f := fun l => c n l * l j) (fun _ _ => Nat.zero_le _) hd).trans
      (Nat.le_add_left _ _)
  let e := fun n => ∑ d ∈ S, c n d • offset d
  have negligible : Small U T e :=
    small_combination U T y small i S c offset (by simp [offset]) bound
  have rem := absorb e negligible (Eventually.of_forall fun n =>
    liftCombination S offset (c n) H L inSpace)
  let G := F ∪ S.image delta
  refine ⟨g z, G, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with mem | mem
    · exact good u mem
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp mem
    have matchg : g (z + d) = g z + delta d := by
      change pad i b (z + d) + a (z+d) = pad i b z + a z + (pad i 0 d + offset d)
      rw [pad_add, ← off d hd]
      abel
    rw [← matchg]
    exact (valid d hd).2
  filter_upwards [rem, fixed, eq] with n hn fix heq
  obtain ⟨u, hu, hu'⟩ := hn
  let C := AddSubmonoid.closure (G : Set (Pt (r+1)))
  have mu : u ∈ C := by
    apply AddSubmonoid.closure_mono (t := (G : Set (Pt (r+1)))) _ hu
    exact fun _ hmem => Finset.mem_union_left _ hmem
  have mg : (∑ d ∈ S, c n d • delta d) ∈ C := by
    apply C.sum_mem
    intro d hd
    exact C.nsmul_mem (AddSubmonoid.subset_closure
      (Finset.mem_union_right F (Finset.mem_image_of_mem delta hd))) _
  refine ⟨(∑ d ∈ S, c n d • delta d) + u, C.add_mem mg mu, ?_⟩
  have hy : y n = pad i b z + ∑ d ∈ S, c n d • padHom i d := by
    have restore : pad i b (q n) = y n := pad_restore i b (y n) fix
    rw [← restore, heq, pad_add]
    exact congrArg (pad i b z + ·) (by
      change padHom i (∑ d ∈ S, c n d • d) = _
      simp only [map_sum, map_nsmul])
  rw [split, hy, hu']
  simp only [e, g, delta, smul_add, Finset.sum_add_distrib]
  abel

#print axioms local_lift

end RTA101.Grid
