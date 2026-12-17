import RTA101.Intraproduction

/-!
The actual controlled-VAS instance of Guttenberg 2024, Appendix A.1,
Lemma 40, following Leroux's four-path construction in Lemma 5.6 of
"Vector Addition Systems Reachability Problem (A Simpler Solution)".
The endpoint restriction is an arbitrary additive submonoid, not an
assumed semilinear or decidable relation.
-/

namespace RTA101

/-- If one intermediate marking is coordinatewise below another, an actual
intraproduction compensates for the difference. -/
theorem intraproduction_dominates_comparable {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {q q' : VMarking d k}
    (hq : q ∈ IntermediateSet rules anchor P)
    (hq' : q' ∈ IntermediateSet rules anchor P)
    (hqq' : q ≤ q') :
    ∃ h ∈ IntraproductionSet rules anchor P, q' ≤ q + h := by
  obtain ⟨x, y, hxy, hxq, hqy⟩ := hq
  obtain ⟨x', y', hx'y', hx'q', hq'y'⟩ := hq'
  let v : VMarking d k := q' - q
  have hqv : q + v = q' := by
    ext i
    have hi : q i ≤ q' i := hqq' i
    change q i + (q' i - q i) = q' i
    omega
  let h : VMarking d k := v + x + y
  have hfirst : Reach (DStep rules)
      (anchor + (x + x')) (q' + x) := by
    convert reach_add rules hx'q' x using 1 <;> abel
  have hsecond : Reach (DStep rules)
      (q' + x) (anchor + h) := by
    convert reach_add rules hqy (v + x) using 1
    · rw [← hqv]
      abel
    · dsimp [h]
      abel
  have hthird : Reach (DStep rules)
      (anchor + h) (q' + y) := by
    convert reach_add rules hxq (v + y) using 1
    · dsimp [h]
      abel
    · rw [← hqv]
      abel
  have hfourth : Reach (DStep rules)
      (q' + y) (anchor + (y + y')) := by
    convert reach_add rules hq'y' y using 1 <;> abel
  have hh : h ∈ IntraproductionSet rules anchor P := by
    change anchor + h ∈ IntermediateSet rules anchor P
    exact ⟨x + x', y + y', P.add_mem hxy hx'y',
      Reach.trans hfirst hsecond, Reach.trans hthird hfourth⟩
  refine ⟨h, hh, ?_⟩
  intro i
  have hi := congrArg (fun z : VMarking d k => z i) hqv
  change q' i ≤ q i + ((v i + x i) + y i)
  simp only [Pi.add_apply] at hi
  omega

/-- Unboundedness of one intermediate-marking coordinate produces a real
intraproduction that increases that coordinate. The proof uses Dickson's
lemma on a sequence whose selected coordinate grows strictly. -/
theorem intraproduction_positive_of_unbounded {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (i : VPlace d k)
    (hunbounded : ¬ BoundedIntermediateCoordinate rules anchor P i) :
    ∃ h ∈ IntraproductionSet rules anchor P, 0 < h i := by
  classical
  have hAbove (b : Nat) :
      ∃ q ∈ IntermediateSet rules anchor P, b < q i := by
    by_contra hNone
    apply hunbounded
    refine ⟨b, ?_⟩
    intro q hq
    by_contra hle
    apply hNone
    exact ⟨q, hq, by omega⟩
  let above (b : Nat) : VMarking d k := Classical.choose (hAbove b)
  have above_mem (b : Nat) : above b ∈ IntermediateSet rules anchor P :=
    (Classical.choose_spec (hAbove b)).1
  have above_gt (b : Nat) : b < (above b) i :=
    (Classical.choose_spec (hAbove b)).2
  let f : Nat → VMarking d k :=
    Nat.rec (above 0) (fun _ previous => above (previous i))
  have f_mem (n : Nat) : f n ∈ IntermediateSet rules anchor P := by
    cases n with
    | zero => exact above_mem 0
    | succ n => exact above_mem ((f n) i)
  have f_step (n : Nat) : (f n) i < (f (n + 1)) i :=
    above_gt ((f n) i)
  have f_strict (a b : Nat) (hab : a < b) : (f a) i < (f b) i := by
    induction b with
    | zero => omega
    | succ b ih =>
        by_cases heq : a = b
        · subst a
          exact f_step b
        · have hlt : a < b := by omega
          exact lt_trans (ih hlt) (f_step b)
  have hwqo : WellQuasiOrdered
      (fun a b : VMarking d k => a ≤ b) := wellQuasiOrdered_le
  obtain ⟨a, b, hab, hcomp⟩ := hwqo f
  obtain ⟨h, hh, hdom⟩ :=
    intraproduction_dominates_comparable rules anchor P
      (f_mem a) (f_mem b) hcomp
  refine ⟨h, hh, ?_⟩
  have hlt := f_strict a b hab
  have hcoord := hdom i
  simp only [Pi.add_apply] at hcoord
  omega

/-- One intraproduction is positive exactly on the coordinates that are
unbounded over all selected intermediate markings. This is the ordinary-VAS
form of Guttenberg 2024, Appendix A.1, Lemma 41. -/
theorem intraproduction_simultaneous_unbounded {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    ∃ h ∈ IntraproductionSet rules anchor P,
      ∀ i : VPlace d k,
        h i = 0 ↔ BoundedIntermediateCoordinate rules anchor P i := by
  classical
  let chosen (i : VPlace d k) : VMarking d k :=
    if hi : ¬ BoundedIntermediateCoordinate rules anchor P i then
      Classical.choose (intraproduction_positive_of_unbounded rules anchor P i hi)
    else 0
  have chosen_mem (i : VPlace d k) :
      chosen i ∈ IntraproductionSet rules anchor P := by
    by_cases hi : ¬ BoundedIntermediateCoordinate rules anchor P i
    · simpa [chosen, hi] using
        (Classical.choose_spec
          (intraproduction_positive_of_unbounded rules anchor P i hi)).1
    · have hb : BoundedIntermediateCoordinate rules anchor P i :=
        not_not.mp hi
      simpa [chosen, hb] using intraproduction_zero rules anchor P
  have chosen_pos (i : VPlace d k)
      (hi : ¬ BoundedIntermediateCoordinate rules anchor P i) :
      0 < (chosen i) i := by
    simpa [chosen, hi] using
      (Classical.choose_spec
        (intraproduction_positive_of_unbounded rules anchor P i hi)).2
  have sum_mem (F : Finset (VPlace d k)) :
      F.sum chosen ∈ IntraproductionSet rules anchor P := by
    induction F using Finset.induction_on with
    | empty => simpa using intraproduction_zero rules anchor P
    | @insert j F hj ih =>
        rw [Finset.sum_insert hj]
        exact intraproduction_add rules anchor P (chosen_mem j) ih
  let h : VMarking d k := Finset.univ.sum chosen
  refine ⟨h, sum_mem Finset.univ, ?_⟩
  intro i
  constructor
  · intro hzero
    by_contra hi
    have hpos := chosen_pos i hi
    have hle : (chosen i) i ≤ h i := by
      change (chosen i) i ≤ (Finset.univ.sum chosen) i
      rw [Finset.sum_apply]
      exact Finset.single_le_sum
        (f := fun j : VPlace d k => (chosen j) i)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  · intro hi
    exact intraproduction_zero_on_bounded rules anchor P i hi
      (sum_mem Finset.univ)

#print axioms intraproduction_dominates_comparable
#print axioms intraproduction_positive_of_unbounded
#print axioms intraproduction_simultaneous_unbounded

end RTA101
