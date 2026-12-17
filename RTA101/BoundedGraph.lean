import RTA101.BoundedVisit
import RTA101.RunWQO

/-!
The bounded-coordinate graph for the literal controlled VAS. Its vertices
have a finite dependent coordinate type. An edge is present exactly when its
split action occurs in a selected run with endpoint offsets in the periodic
relation P. Finiteness is classical; this does not compute P or the graph.
-/

namespace RTA101

abbrev BoundedPlace {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :=
  {i : VPlace d k // BoundedIntermediateCoordinate rules anchor P i}

noncomputable def boundedLimit {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (i : BoundedPlace rules anchor P) : Nat :=
  Classical.choose i.property

theorem boundedLimit_spec {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (i : BoundedPlace rules anchor P)
    {q : VMarking d k} (hq : q ∈ IntermediateSet rules anchor P) :
    q i.1 ≤ boundedLimit rules anchor P i :=
  (Classical.choose_spec i.property) q hq

abbrev BoundedState {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :=
  (i : BoundedPlace rules anchor P) → Fin (boundedLimit rules anchor P i + 1)

noncomputable def boundedStateFintype {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    Fintype (BoundedState rules anchor P) := by
  classical
  exact inferInstance

noncomputable def boundedProject {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (q : VMarking d k) : BoundedState rules anchor P :=
  fun i => ⟨min (q i.1) (boundedLimit rules anchor P i),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem boundedProject_val_of_mem {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {q : VMarking d k} (hq : q ∈ IntermediateSet rules anchor P)
    (i : BoundedPlace rules anchor P) :
    (boundedProject rules anchor P q i).val = q i.1 := by
  exact min_eq_left (boundedLimit_spec rules anchor P i hq)

def SelectedBoundedEdge {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P) (a : SplitAction k)
    (t : BoundedState rules anchor P) : Prop :=
  ∃ x y q q' : VMarking d k,
    (x, y) ∈ P ∧
    Reach (DStep rules) (anchor + x) q ∧
    DisplacementStep (splitActionRule rules a) q q' ∧
    Reach (DStep rules) q' (anchor + y) ∧
    boundedProject rules anchor P q = s ∧
    boundedProject rules anchor P q' = t

noncomputable def boundedGraphEdges {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    Finset (BoundedState rules anchor P × SplitAction k ×
      BoundedState rules anchor P) := by
  classical
  exact Finset.univ.filter (fun e =>
    SelectedBoundedEdge rules anchor P e.1 e.2.1 e.2.2)

theorem boundedGraphEdges_mem_iff {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P) (a : SplitAction k)
    (t : BoundedState rules anchor P) :
    (s, a, t) ∈ boundedGraphEdges rules anchor P ↔
      SelectedBoundedEdge rules anchor P s a t := by
  classical
  simp [boundedGraphEdges]

inductive BoundedGraphWalk {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    BoundedState rules anchor P →
    List (SplitAction k × BoundedState rules anchor P) →
    BoundedState rules anchor P → Prop
  | nil (s) : BoundedGraphWalk rules anchor P s [] s
  | cons {s mid t rest} (a : SplitAction k) :
      SelectedBoundedEdge rules anchor P s a mid →
      BoundedGraphWalk rules anchor P mid rest t →
      BoundedGraphWalk rules anchor P s ((a, mid) :: rest) t

/-- Every actual selected VAS run becomes a walk in the finite bounded graph,
with each edge justified by that run's real split action and markings. -/
theorem selectedTrace_boundedGraphWalk {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (x y : VMarking d k) (hxy : (x, y) ∈ P)
    {m n : VMarking d k} {trace : List (RunLabel d k)}
    (hrun : VASRunTrace rules m trace n) :
    ∀ (hpre : Reach (DStep rules) (anchor + x) m)
      (hpost : Reach (DStep rules) n (anchor + y)),
      BoundedGraphWalk rules anchor P
        (boundedProject rules anchor P m)
        (trace.map (fun label =>
          (label.1, boundedProject rules anchor P label.2)))
        (boundedProject rules anchor P n) := by
  induction hrun with
  | nil m =>
      intro _ _
      exact .nil _
  | @cons a m mid n rest hstep htail ih =>
      intro hpre hpost
      have htailReach : Reach (DStep rules) mid n :=
        fixedWordRun_reach rules (vasRunTrace_fixedWordRun rules htail)
      have hstepReach : Reach (DStep rules) m mid :=
        Reach.single ((dStep_iff_splitAction rules m mid).mpr ⟨a, hstep⟩)
      have hedge : SelectedBoundedEdge rules anchor P
          (boundedProject rules anchor P m) a
          (boundedProject rules anchor P mid) :=
        ⟨x, y, m, mid, hxy, hpre, hstep,
          Reach.trans htailReach hpost, rfl, rfl⟩
      exact .cons a hedge
        (ih (Reach.trans hpre hstepReach) hpost)

/-- A selected actual run projects to a closed walk at the anchor vertex.
Finiteness of the vertex and edge types is built into `BoundedState` and
`boundedGraphEdges`; the closed walk retains exact split-action labels. -/
theorem selectedTrace_boundedGraphLoop {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {x y : VMarking d k} (hxy : (x, y) ∈ P)
    {trace : List (RunLabel d k)}
    (hrun : VASRunTrace rules (anchor + x) trace (anchor + y)) :
    BoundedGraphWalk rules anchor P
      (boundedProject rules anchor P anchor)
      (trace.map (fun label =>
        (label.1, boundedProject rules anchor P label.2)))
      (boundedProject rules anchor P anchor) := by
  have hreach : Reach (DStep rules) (anchor + x) (anchor + y) :=
    fixedWordRun_reach rules (vasRunTrace_fixedWordRun rules hrun)
  have hanchorQ : anchor ∈ IntermediateSet rules anchor P :=
    anchor_mem_intermediate rules anchor P
  have hsrcQ : anchor + x ∈ IntermediateSet rules anchor P :=
    ⟨x, y, hxy, Reach.refl _, hreach⟩
  have htgtQ : anchor + y ∈ IntermediateSet rules anchor P :=
    ⟨x, y, hxy, hreach, Reach.refl _⟩
  have hsrc : boundedProject rules anchor P (anchor + x) =
      boundedProject rules anchor P anchor := by
    funext i
    apply Fin.ext
    rw [boundedProject_val_of_mem rules anchor P hsrcQ i,
      boundedProject_val_of_mem rules anchor P hanchorQ i]
    exact (periodic_run_bounded_endpoints rules anchor P i.1 i.2 hxy hreach).1
  have htgt : boundedProject rules anchor P (anchor + y) =
      boundedProject rules anchor P anchor := by
    funext i
    apply Fin.ext
    rw [boundedProject_val_of_mem rules anchor P htgtQ i,
      boundedProject_val_of_mem rules anchor P hanchorQ i]
    exact (periodic_run_bounded_endpoints rules anchor P i.1 i.2 hxy hreach).2
  have hwalk := selectedTrace_boundedGraphWalk rules anchor P x y hxy hrun
      (Reach.refl _) (Reach.refl _)
  simpa only [hsrc, htgt] using hwalk

/-- A finite enumeration of graph-simple closed walks: every projected
poststate appears at most once. This lists the candidate elementary cycles;
decomposing arbitrary closed walks into them remains a separate theorem. -/
noncomputable def boundedSimpleCycles {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P) :
    Finset {w : List (SplitAction k × BoundedState rules anchor P) // w.Nodup} := by
  classical
  exact Finset.univ.filter (fun w =>
    w.val ≠ [] ∧ (w.val.map Prod.snd).Nodup ∧
      BoundedGraphWalk rules anchor P s w.val s)

theorem mem_boundedSimpleCycles_iff {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P)
    (w : {w : List (SplitAction k × BoundedState rules anchor P) // w.Nodup}) :
    w ∈ boundedSimpleCycles rules anchor P s ↔
      w.val ≠ [] ∧ (w.val.map Prod.snd).Nodup ∧
        BoundedGraphWalk rules anchor P s w.val s := by
  classical
  simp [boundedSimpleCycles]

theorem boundedSimpleCycle_length_le {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P)
    (w : {w : List (SplitAction k × BoundedState rules anchor P) // w.Nodup})
    (hw : w ∈ boundedSimpleCycles rules anchor P s) :
    w.val.length ≤
      @Fintype.card (BoundedState rules anchor P)
        (boundedStateFintype rules anchor P) := by
  classical
  letI : Fintype (BoundedState rules anchor P) :=
    boundedStateFintype rules anchor P
  have hnodup := ((mem_boundedSimpleCycles_iff rules anchor P s w).mp hw).2.1
  have hlen := List.Nodup.length_le_card hnodup
  simpa only [List.length_map] using hlen

#print axioms boundedGraphEdges_mem_iff
#print axioms selectedTrace_boundedGraphWalk
#print axioms selectedTrace_boundedGraphLoop
#print axioms boundedSimpleCycle_length_le

end RTA101
