import RTA101.IntraproductionDominance

/-!
The ordinary literal-VAS instance of Guttenberg 2024 Appendix A.1 Lemma 42:
any finite ordered sequence of bounded-coordinate states occurring on selected
runs can be visited on one selected run. The witness uses genuine reachability
paths, and its endpoint offsets remain in the same periodic relation.
-/

namespace RTA101

inductive VASVisits {d k : Nat} (rules : Fin k → PetriRule d) :
    VMarking d k → List (VMarking d k) → VMarking d k → Prop
  | nil {m n} : Reach (DStep rules) m n → VASVisits rules m [] n
  | cons {m q n qs} : Reach (DStep rules) m q →
      VASVisits rules q qs n → VASVisits rules m (q :: qs) n

theorem vasVisits_reach {d k : Nat} (rules : Fin k → PetriRule d)
    {m n : VMarking d k} {qs : List (VMarking d k)}
    (h : VASVisits rules m qs n) : Reach (DStep rules) m n := by
  induction h with
  | nil hr => exact hr
  | cons hfirst _ ih => exact Reach.trans hfirst ih

theorem vasVisits_add {d k : Nat} (rules : Fin k → PetriRule d)
    {m n : VMarking d k} {qs : List (VMarking d k)}
    (h : VASVisits rules m qs n) (v : VMarking d k) :
    VASVisits rules (m + v) (qs.map (· + v)) (n + v) := by
  induction h with
  | nil hr => exact .nil (reach_add rules hr v)
  | cons hfirst _ ih => exact .cons (reach_add rules hfirst v) ih

theorem vasVisits_prepend {d k : Nat} (rules : Fin k → PetriRule d)
    {m m' n : VMarking d k} {qs : List (VMarking d k)}
    (hfirst : Reach (DStep rules) m m')
    (hrest : VASVisits rules m' qs n) : VASVisits rules m qs n := by
  cases hrest with
  | nil hr => exact .nil (Reach.trans hfirst hr)
  | cons hr htail => exact .cons (Reach.trans hfirst hr) htail

def SameBoundedProjection {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (q q' : VMarking d k) : Prop :=
  ∀ i : VPlace d k,
    BoundedIntermediateCoordinate rules anchor P i → q i = q' i

private theorem boundedProjection_forall₂_add {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {as bs : List (VMarking d k)} {v : VMarking d k}
    (h : List.Forall₂ (SameBoundedProjection rules anchor P) as bs)
    (hv : ∀ i : VPlace d k,
      BoundedIntermediateCoordinate rules anchor P i → v i = 0) :
    List.Forall₂ (SameBoundedProjection rules anchor P) as (bs.map (· + v)) := by
  induction h with
  | nil => exact .nil
  | @cons a b as bs hab _ ih =>
      apply List.Forall₂.cons
      · intro i hi
        have heq := hab i hi
        simp only [Pi.add_apply, hv i hi, add_zero]
        exact heq
      · exact ih

/-- One selected run visits representatives of any prescribed finite sequence
of bounded-coordinate projections. The original intermediate markings must
each belong to Q; the visiting markings may differ on unbounded coordinates. -/
theorem periodic_run_visits_bounded_states {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (qs : List (VMarking d k))
    (hqs : ∀ q ∈ qs, q ∈ IntermediateSet rules anchor P) :
    ∃ x y : VMarking d k, (x, y) ∈ P ∧
      ∃ visited : List (VMarking d k),
        List.Forall₂ (SameBoundedProjection rules anchor P) qs visited ∧
        VASVisits rules (anchor + x) visited (anchor + y) := by
  induction qs with
  | nil =>
      refine ⟨0, 0, ?_, [], .nil, ?_⟩
      · change (0 : VMarking d k × VMarking d k) ∈ P
        exact P.zero_mem
      · simpa using (VASVisits.nil (rules := rules)
          (show Reach (DStep rules) anchor anchor from Reach.refl _))
  | cons q qs ih =>
      obtain ⟨x₀, y₀, hxy₀, hpre₀, hpost₀⟩ := hqs q (by simp)
      obtain ⟨x₁, y₁, hxy₁, visited, hproj, hvisit⟩ := ih (by
        intro a ha
        exact hqs a (by simp [ha]))
      have hrun₀ : Reach (DStep rules) (anchor + x₀) (anchor + y₀) :=
        Reach.trans hpre₀ hpost₀
      have hrun₁ : Reach (DStep rules) (anchor + x₁) (anchor + y₁) :=
        vasVisits_reach rules hvisit
      have hx₁zero (i : VPlace d k)
          (hb : BoundedIntermediateCoordinate rules anchor P i) :
          x₁ i = 0 := by
        have heq := (periodic_run_bounded_endpoints rules anchor P i hb hxy₁ hrun₁).1
        simp only [Pi.add_apply] at heq
        omega
      have hy₀zero (i : VPlace d k)
          (hb : BoundedIntermediateCoordinate rules anchor P i) :
          y₀ i = 0 := by
        have heq := (periodic_run_bounded_endpoints rules anchor P i hb hxy₀ hrun₀).2
        simp only [Pi.add_apply] at heq
        omega
      have hfirst : Reach (DStep rules)
          (anchor + (x₀ + x₁)) (q + x₁) := by
        convert reach_add rules hpre₀ x₁ using 1 <;> abel
      have hbetween : Reach (DStep rules)
          (q + x₁) ((anchor + x₁) + y₀) := by
        convert reach_add rules hpost₀ x₁ using 1 <;> abel
      have htail : VASVisits rules ((anchor + x₁) + y₀)
          (visited.map (· + y₀)) ((anchor + y₁) + y₀) :=
        vasVisits_add rules hvisit y₀
      have hcombined : VASVisits rules (q + x₁)
          (visited.map (· + y₀)) (anchor + (y₀ + y₁)) := by
        have htail' : VASVisits rules ((anchor + x₁) + y₀)
            (visited.map (· + y₀)) (anchor + (y₀ + y₁)) := by
          convert htail using 1 <;> abel
        exact vasVisits_prepend rules hbetween htail'
      have hprojTail : List.Forall₂
          (SameBoundedProjection rules anchor P) qs
          (visited.map (· + y₀)) :=
        boundedProjection_forall₂_add rules anchor P hproj hy₀zero
      have hprojHead : SameBoundedProjection rules anchor P q (q + x₁) := by
        intro i hb
        simp [Pi.add_apply, hx₁zero i hb]
      exact ⟨x₀ + x₁, y₀ + y₁, P.add_mem hxy₀ hxy₁,
        (q + x₁) :: visited.map (· + y₀),
        .cons hprojHead hprojTail,
        .cons hfirst hcombined⟩

#print axioms periodic_run_visits_bounded_states

end RTA101
