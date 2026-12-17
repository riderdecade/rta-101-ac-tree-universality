import RTA101.EmbeddedCyclePath

/-!
An integral direction of a transformer subrelation yields a projected path
after multiplication by a positive integer. We use the distance between the
indices of two comparable runs on the given ray.
-/

namespace RTA101

private theorem ray_marking_difference {d k : Nat} (base dir : VMarking d k)
    (i j : Nat) :
    (base + j • dir) - (base + i • dir) = (j - i) • dir := by
  funext z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.add_sub_add_left, Nat.sub_mul]

theorem integralDirection_projectedCyclePath {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (hP : P ≤ transformerAddSubmonoid rules anchor)
    {u v : VMarking d k} (h : IsIntegralDirection P (u, v)) :
    ∃ n : Nat, 0 < n ∧ Reach (ProjectedCycleStep rules anchor P) (n • u) (n • v) := by
  obtain ⟨⟨x, y⟩, _, hline⟩ := h
  have pair (i : Nat) : (x + i • u, y + i • v) ∈ P := hline i
  have runs (i : Nat) : Reach (DStep rules)
      (anchor + (x + i • u)) (anchor + (y + i • v)) := hP (pair i)
  choose trace valid using fun i => reach_has_trace rules (runs i)
  obtain ⟨i, j, hij, hemb⟩ := runCode_wqo d k
    (fun t => (anchor + (x + t • u), trace t, anchor + (y + t • v)))
  refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  have path := runEmbedding_projectedCyclePath rules anchor P
    (pair i) (pair j) (valid i) (valid j) hemb
  simpa only [ray_marking_difference] using path

#print axioms integralDirection_projectedCyclePath

end RTA101
