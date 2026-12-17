import RTA101.DirectionToPath
import RTA101.ExactCycleLifting
import RTA101.FlatRayComposition

/-!
Cycle directions for a fixed-anchor ordinary VAS, in the spirit of
Guttenberg (2024), Appendix A.1, Lemmas 46 and 48. We represent rational
directions by integer pairs up to common positive scaling. The inclusion
and the flat witness use the same relation. Definability of that relation
is a separate obligation.
-/

namespace RTA101

section
variable {d k : Nat} (rules : Fin k → PetriRule d) (anchor : VMarking d k)
  (P : AddSubmonoid (VMarking d k × VMarking d k))

/-- A nonnegative integral representative has a positive multiple whose
endpoints are connected by a finite chain of projected cycle effects. -/
def ScaledCycleDirection (u v : VMarking d k) : Prop :=
  ∃ n : Nat, 0 < n ∧ Reach (ProjectedCycleStep rules anchor P) (n • u) (n • v)

theorem projectedCyclePath_translate {u v : VMarking d k}
    (h : Reach (ProjectedCycleStep rules anchor P) u v) (w : VMarking d k) :
    Reach (ProjectedCycleStep rules anchor P) (u + w) (v + w) := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih =>
      obtain ⟨q, hq, tr, walk, effect⟩ := step
      refine .tail ih ⟨q, hq, tr, walk, ?_⟩
      intro i
      have he := effect i
      simp only [Pi.add_apply]
      omega

theorem projectedCyclePath_add {u v x y : VMarking d k}
    (a : Reach (ProjectedCycleStep rules anchor P) u v)
    (b : Reach (ProjectedCycleStep rules anchor P) x y) :
    Reach (ProjectedCycleStep rules anchor P) (u + x) (v + y) := by
  refine Reach.trans (projectedCyclePath_translate rules anchor P a x) ?_
  simpa only [add_comm x v, add_comm y v] using
    projectedCyclePath_translate rules anchor P b v

theorem projectedCyclePath_mul {u v : VMarking d k}
    (h : Reach (ProjectedCycleStep rules anchor P) u v) (n : Nat) :
    Reach (ProjectedCycleStep rules anchor P) (n • u) (n • v) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact .refl _
  | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      exact projectedCyclePath_add rules anchor P ih h

theorem scaledCycleDirection_refl (u : VMarking d k) :
    ScaledCycleDirection rules anchor P u u :=
  ⟨1, Nat.one_pos, .refl _⟩

/-- Clearing an additional positive common denominator does not change
membership. This makes the integer representation independent of scale. -/
theorem scaledCycleDirection_mul_iff {u v : VMarking d k}
    {m : Nat} (hm : 0 < m) :
    ScaledCycleDirection rules anchor P (m • u) (m • v) ↔
      ScaledCycleDirection rules anchor P u v := by
  constructor
  · rintro ⟨n, hn, path⟩
    exact ⟨n * m, Nat.mul_pos hn hm, by simpa only [smul_smul] using path⟩
  · rintro ⟨n, hn, path⟩
    exact ⟨n, hn, by simpa only [smul_smul, Nat.mul_comm m n] using
      projectedCyclePath_mul rules anchor P path m⟩

theorem scaledCycleDirection_trans {u v w : VMarking d k}
    (a : ScaledCycleDirection rules anchor P u v)
    (b : ScaledCycleDirection rules anchor P v w) :
    ScaledCycleDirection rules anchor P u w := by
  obtain ⟨n, hn, p⟩ := a
  obtain ⟨m, hm, q⟩ := b
  refine ⟨n * m, Nat.mul_pos hn hm, Reach.trans (b := (n * m) • v) ?_ ?_⟩
  · simpa only [smul_smul, Nat.mul_comm m n] using projectedCyclePath_mul rules anchor P p m
  · simpa only [smul_smul] using projectedCyclePath_mul rules anchor P q n

theorem scaledCycleDirection_add {u v x y : VMarking d k}
    (a : ScaledCycleDirection rules anchor P u v)
    (b : ScaledCycleDirection rules anchor P x y) :
    ScaledCycleDirection rules anchor P (u + x) (v + y) := by
  obtain ⟨n, hn, p⟩ := a
  obtain ⟨m, hm, q⟩ := b
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  simpa only [smul_add, smul_smul, Nat.mul_comm m n] using
    projectedCyclePath_add rules anchor P
      (projectedCyclePath_mul rules anchor P p m)
      (projectedCyclePath_mul rules anchor P q n)

/-- Both inclusions needed for the direction argument. A direction of P is
understood up to a positive common denominator. Every direction in the
intermediate relation yields one scheme with a base inside P, valid
simultaneously for every multiplicity. -/
theorem cycleDirection_sandwich
    (hP : P ≤ transformerAddSubmonoid rules anchor) (u v : VMarking d k) :
    ((∃ m : Nat, 0 < m ∧ IsIntegralDirection P (m • u, m • v)) →
      ScaledCycleDirection rules anchor P u v) ∧
    (ScaledCycleDirection rules anchor P u v →
      ∃ n : Nat, 0 < n ∧ FlatRayFrom rules anchor P (n • u) (n • v)) := by
  constructor
  · rintro ⟨m, hm, h⟩
    exact (scaledCycleDirection_mul_iff rules anchor P hm).mp
      (integralDirection_projectedCyclePath rules anchor P hP h)
  · rintro ⟨n, hn, path⟩
    exact ⟨n, hn, projectedCyclePath_flatRay rules anchor P
      (projectedCycleStep_flatRay rules anchor P) path⟩

/-- When P is the full transformer, the intermediate relation describes
exactly its directions, with the same convention for common denominators. -/
theorem transformer_cycleDirection_iff (u v : VMarking d k) :
    ScaledCycleDirection rules anchor (transformerAddSubmonoid rules anchor) u v ↔
    ∃ m : Nat, 0 < m ∧ IsIntegralDirection (transformerAddSubmonoid rules anchor)
      (m • u, m • v) := by
  obtain ⟨back, forward⟩ := cycleDirection_sandwich rules anchor
    (transformerAddSubmonoid rules anchor) le_rfl u v
  refine ⟨fun h => ?_, back⟩
  obtain ⟨n, hn, x, y, hxy, ws, hws⟩ := forward h
  refine ⟨n, hn, flatIntegralDirection_implies_direction rules anchor
    ⟨(x, y), hxy, ws, ?_⟩⟩
  intro i
  simpa only [add_assoc] using hws i

end

#print axioms scaledCycleDirection_mul_iff
#print axioms scaledCycleDirection_trans
#print axioms scaledCycleDirection_add
#print axioms cycleDirection_sandwich
#print axioms transformer_cycleDirection_iff

end RTA101
