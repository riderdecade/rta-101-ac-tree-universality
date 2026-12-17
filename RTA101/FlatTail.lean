import RTA101.TwoSearches
import RTA101.FlatConeFamily

/-!
Recover coverage of an entire linear target from coverage of a translate
of its coefficient orthant. A missing point in the translated orthant is
never assumed reachable by a different scheme. Instead, the boundary is a
finite union of lower-rank linear sets with their own inclusion proofs.
-/

namespace RTA101

/-- A single scheme covers all coefficient vectors above a fixed threshold.
The threshold can depend on all data of the initialized linear query. -/
def LinearTailFlat : Prop :=
  ∀ (d k r : Nat) (rules : Fin k → PetriRule d)
    (start base : VMarking d k) (period : Fin r → VMarking d k),
    (∀ coeff : Fin r → Nat,
      Reach (DStep rules) start (base + ∑ i, coeff i • period i)) →
    ∃ v : Fin r → Nat, ∃ ws : List (List (SplitAction k)), ∀ coeff : Fin r → Nat,
      FlatSchemeRun rules ws start (base + ∑ i, (v i + coeff i) • period i)

/-- Fixing coefficient i to the natural number t preserves the inclusion
hypothesis. The remaining periods are numbered by i.succAbove. -/
theorem linearSlice_reachable {d k r : Nat} (rules : Fin k → PetriRule d)
    (start base : VMarking d k) (period : Fin (r + 1) → VMarking d k)
    (reach : ∀ x : Fin (r + 1) → Nat,
      Reach (DStep rules) start (base + ∑ j, x j • period j))
    (i : Fin (r + 1)) (t : Nat) :
    ∀ y : Fin r → Nat,
      Reach (DStep rules) start
        (base + t • period i + ∑ j, y j • period (i.succAbove j)) := by
  intro y
  have run := reach (i.insertNth (α := fun _ => Nat) t y)
  rw [Fin.sum_univ_succAbove _ i] at run
  simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_assoc] using run

/-- If every fully reachable linear component has a covered translate, the
whole component is covered. This argument operates on coefficients, without
assuming injective, nonzero, or independent periods. -/
theorem linearSubsetFlat_of_tail (h : LinearTailFlat) : LinearSubsetFlat := by
  intro d k r rules start base period reach
  induction r generalizing base with
  | zero =>
    obtain ⟨v, ws, tail⟩ := h d k 0 rules start base period reach
    exact ⟨ws, fun x => by simpa using tail x⟩
  | succ r ih =>
    obtain ⟨v, ws, tail⟩ := h d k (r + 1) rules start base period reach
    let boundary := (i : Fin (r + 1)) × Fin (v i)
    let member := fun (u : boundary) (m : VMarking d k) =>
      ∃ y : Fin r → Nat,
        m = base + u.2.val • period u.1 + ∑ j, y j • period (u.1.succAbove j)
    have cover : ∀ u ∈ (Finset.univ : Finset boundary),
        ∃ zs, ∀ m, member u m → FlatSchemeRun rules zs start m := by
      intro u _
      obtain ⟨zs, hz⟩ := ih (base + u.2.val • period u.1)
        (fun j => period (u.1.succAbove j))
        (linearSlice_reachable rules start base period reach u.1 u.2.val)
      refine ⟨zs, ?_⟩
      rintro m ⟨y, rfl⟩
      exact hz y
    obtain ⟨zs, hz⟩ := flatSchemeRun_finset rules Finset.univ member start cover
    refine ⟨ws ++ zs, fun x => ?_⟩
    by_cases beyond : ∀ i, v i ≤ x i
    · have agree (i) : v i + (x i - v i) = x i := Nat.add_sub_of_le (beyond i)
      have ht := tail (fun i => x i - v i)
      simp only [agree] at ht
      exact flatSchemeRun_append rules ht (flatSchemeRun_skip rules zs _)
    · push Not at beyond
      obtain ⟨i, hi⟩ := beyond
      refine flatSchemeRun_append rules (flatSchemeRun_skip rules ws start)
        (hz ⟨i, ⟨x i, hi⟩⟩ (Finset.mem_univ _) _ ?_)
      refine ⟨fun j => x (i.succAbove j), ?_⟩
      rw [Fin.sum_univ_succAbove _ i, add_assoc]

theorem linearTailFlat_iff_subsetFlat : LinearTailFlat ↔ LinearSubsetFlat := by
  refine ⟨linearSubsetFlat_of_tail, ?_⟩
  intro h d k r rules start base period reach
  obtain ⟨ws, run⟩ := h d k r rules start base period reach
  exact ⟨0, ws, fun x => by simpa using run x⟩

#print axioms linearSlice_reachable
#print axioms linearSubsetFlat_of_tail
#print axioms linearTailFlat_iff_subsetFlat

end RTA101
