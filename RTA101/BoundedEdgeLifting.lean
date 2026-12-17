import RTA101.BoundedGraph

/-!
Compatible lifting of a finite ordered family of actual bounded-graph edges.
Every edge witness may originate in a different P-selected run. Periodicity
and monotonicity combine them into one P-selected run with all the requested
split actions in order, preserving each bounded source/target projection.
This does not turn an arbitrary graph walk into a run with no intervening steps.
-/

namespace RTA101

abbrev ActualEdge (d k : Nat) := VMarking d k × SplitAction k × VMarking d k

def shiftActualEdge {d k : Nat} (v : VMarking d k)
    (e : ActualEdge d k) : ActualEdge d k :=
  (e.1 + v, e.2.1, e.2.2 + v)

inductive OrderedEdgeVisits {d k : Nat} (rules : Fin k → PetriRule d) :
    VMarking d k → List (ActualEdge d k) → VMarking d k → Prop
  | nil {m n} : Reach (DStep rules) m n → OrderedEdgeVisits rules m [] n
  | cons {m q q' n rest} (a : SplitAction k) :
      Reach (DStep rules) m q →
      DisplacementStep (splitActionRule rules a) q q' →
      OrderedEdgeVisits rules q' rest n →
      OrderedEdgeVisits rules m ((q, a, q') :: rest) n

theorem orderedEdgeVisits_reach {d k : Nat}
    (rules : Fin k → PetriRule d)
    {m n : VMarking d k} {edges : List (ActualEdge d k)}
    (h : OrderedEdgeVisits rules m edges n) :
    Reach (DStep rules) m n := by
  induction h with
  | nil hr => exact hr
  | cons a hpre hstep _ ih =>
      exact Reach.trans hpre
        (Reach.trans (Reach.single
          ((dStep_iff_splitAction rules _ _).mpr ⟨a, hstep⟩)) ih)

theorem orderedEdgeVisits_add {d k : Nat}
    (rules : Fin k → PetriRule d)
    {m n : VMarking d k} {edges : List (ActualEdge d k)}
    (h : OrderedEdgeVisits rules m edges n) (v : VMarking d k) :
    OrderedEdgeVisits rules (m + v)
      (edges.map (shiftActualEdge v)) (n + v) := by
  induction h with
  | nil hr => exact .nil (reach_add rules hr v)
  | cons a hpre hstep _ ih =>
      exact .cons a (reach_add rules hpre v)
        (displacementStep_add (splitActionRule rules a) hstep v) ih

theorem orderedEdgeVisits_prepend {d k : Nat}
    (rules : Fin k → PetriRule d)
    {m m' n : VMarking d k} {edges : List (ActualEdge d k)}
    (hpre : Reach (DStep rules) m m')
    (hrest : OrderedEdgeVisits rules m' edges n) :
    OrderedEdgeVisits rules m edges n := by
  cases hrest with
  | nil hr => exact .nil (Reach.trans hpre hr)
  | cons a hfirst hstep htail =>
      exact .cons a (Reach.trans hpre hfirst) hstep htail

theorem boundedProject_add_zero {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (q v : VMarking d k)
    (hv : ∀ i : VPlace d k,
      BoundedIntermediateCoordinate rules anchor P i → v i = 0) :
    boundedProject rules anchor P (q + v) =
      boundedProject rules anchor P q := by
  funext i
  apply Fin.ext
  simp [boundedProject, Pi.add_apply, hv i.1 i.2]

def SameGraphEdgeProjection {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (e : BoundedState rules anchor P × SplitAction k ×
      BoundedState rules anchor P) (f : ActualEdge d k) : Prop :=
  e.1 = boundedProject rules anchor P f.1 ∧
  e.2.1 = f.2.1 ∧
  e.2.2 = boundedProject rules anchor P f.2.2

private theorem sameGraphEdgeProjection_shift {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {es : List (BoundedState rules anchor P × SplitAction k ×
      BoundedState rules anchor P)} {fs : List (ActualEdge d k)}
    (h : List.Forall₂ (SameGraphEdgeProjection rules anchor P) es fs)
    (v : VMarking d k)
    (hv : ∀ i : VPlace d k,
      BoundedIntermediateCoordinate rules anchor P i → v i = 0) :
    List.Forall₂ (SameGraphEdgeProjection rules anchor P) es
      (fs.map (shiftActualEdge v)) := by
  induction h with
  | nil => exact .nil
  | @cons e f es fs hef _ ih =>
      apply List.Forall₂.cons
      · rcases hef with ⟨hsrc, hact, htgt⟩
        exact ⟨by simpa [shiftActualEdge, boundedProject_add_zero rules anchor P f.1 v hv]
            using hsrc,
          hact,
          by simpa [shiftActualEdge,
              boundedProject_add_zero rules anchor P f.2.2 v hv] using htgt⟩
      · exact ih

/-- All selected bounded-graph edges in a finite list have compatible actual
occurrences in one P-selected run, in the same order. -/
theorem selectedEdges_compatible_lifting {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (es : List (BoundedState rules anchor P × SplitAction k ×
      BoundedState rules anchor P))
    (hes : ∀ e ∈ es,
      SelectedBoundedEdge rules anchor P e.1 e.2.1 e.2.2) :
    ∃ x y : VMarking d k, (x, y) ∈ P ∧
      ∃ fs : List (ActualEdge d k),
        List.Forall₂ (SameGraphEdgeProjection rules anchor P) es fs ∧
        OrderedEdgeVisits rules (anchor + x) fs (anchor + y) := by
  induction es with
  | nil =>
      refine ⟨0, 0, ?_, [], .nil, ?_⟩
      · change (0 : VMarking d k × VMarking d k) ∈ P
        exact P.zero_mem
      · simpa using (OrderedEdgeVisits.nil (rules := rules)
          (show Reach (DStep rules) anchor anchor from Reach.refl _))
  | cons e es ih =>
      rcases e with ⟨s, a, t⟩
      obtain ⟨x₀, y₀, q₀, q₀', hxy₀, hpre₀, hstep₀, hpost₀,
        hsrc₀, htgt₀⟩ := hes (s, a, t) (by simp)
      obtain ⟨x₁, y₁, hxy₁, fs, hproj, hvisit⟩ := ih (by
        intro e he
        exact hes e (by simp [he]))
      have hrun₀ : Reach (DStep rules) (anchor + x₀) (anchor + y₀) :=
        Reach.trans hpre₀ (Reach.trans
          (Reach.single ((dStep_iff_splitAction rules _ _).mpr ⟨a, hstep₀⟩)) hpost₀)
      have hrun₁ : Reach (DStep rules) (anchor + x₁) (anchor + y₁) :=
        orderedEdgeVisits_reach rules hvisit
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
          (anchor + (x₀ + x₁)) (q₀ + x₁) := by
        convert reach_add rules hpre₀ x₁ using 1 <;> abel
      have hbetween : Reach (DStep rules)
          (q₀' + x₁) ((anchor + x₁) + y₀) := by
        convert reach_add rules hpost₀ x₁ using 1 <;> abel
      have htail : OrderedEdgeVisits rules ((anchor + x₁) + y₀)
          (fs.map (shiftActualEdge y₀)) ((anchor + y₁) + y₀) :=
        orderedEdgeVisits_add rules hvisit y₀
      have htail' : OrderedEdgeVisits rules ((anchor + x₁) + y₀)
          (fs.map (shiftActualEdge y₀)) (anchor + (y₀ + y₁)) := by
        convert htail using 1 <;> abel
      have hcombined : OrderedEdgeVisits rules (q₀' + x₁)
          (fs.map (shiftActualEdge y₀)) (anchor + (y₀ + y₁)) :=
        orderedEdgeVisits_prepend rules hbetween htail'
      have hhead : SameGraphEdgeProjection rules anchor P (s, a, t)
          (q₀ + x₁, a, q₀' + x₁) := by
        change s = boundedProject rules anchor P (q₀ + x₁) ∧
          a = a ∧ t = boundedProject rules anchor P (q₀' + x₁)
        exact ⟨hsrc₀.symm.trans
            (boundedProject_add_zero rules anchor P q₀ x₁ hx₁zero).symm,
          rfl,
          htgt₀.symm.trans
            (boundedProject_add_zero rules anchor P q₀' x₁ hx₁zero).symm⟩
      exact ⟨x₀ + x₁, y₀ + y₁, P.add_mem hxy₀ hxy₁,
        (q₀ + x₁, a, q₀' + x₁) :: fs.map (shiftActualEdge y₀),
        .cons hhead (sameGraphEdgeProjection_shift rules anchor P hproj y₀ hy₀zero),
        .cons a hfirst
          (displacementStep_add (splitActionRule rules a) hstep₀ x₁)
          hcombined⟩

#print axioms selectedEdges_compatible_lifting

end RTA101
