import RTA101.TransformerPeriodicity

/-!
Finite traces of the actual literal controlled VAS carry the split action and
the complete post-step marking at every position.  Dickson's lemma for the
finite marking coordinates and Higman's lemma for lists yield a concrete WQO
of these trace codes.  This is the run-order ingredient used before Leroux's
well-directed transformer and flattability arguments; the latter are not
proved here.
-/

namespace RTA101

abbrev RunLabel (d k : Nat) := SplitAction k × VMarking d k

def runLabelLE {d k : Nat} (x y : RunLabel d k) : Prop :=
  x.1 = y.1 ∧ x.2 ≤ y.2

theorem runLabelLE_refl {d k : Nat} (x : RunLabel d k) :
    runLabelLE x x := ⟨rfl, le_refl _⟩

theorem runLabelLE_trans {d k : Nat} {x y z : RunLabel d k}
    (hxy : runLabelLE x y) (hyz : runLabelLE y z) :
    runLabelLE x z :=
  ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

instance runLabelLE_isPreorder (d k : Nat) :
    IsPreorder (RunLabel d k) runLabelLE where
  refl := runLabelLE_refl
  trans := fun _ _ _ => runLabelLE_trans

theorem runLabelLE_wqo (d k : Nat) :
    WellQuasiOrdered (runLabelLE (d := d) (k := k)) := by
  have hAction : WellQuasiOrdered
      (fun a b : SplitAction k => a = b) :=
    Finite.wellQuasiOrdered _
  have hMark : WellQuasiOrdered
      (fun m n : VMarking d k => m ≤ n) :=
    wellQuasiOrdered_le
  exact hAction.prod hMark

theorem runLabels_wqo (d k : Nat) :
    WellQuasiOrdered
      (List.SublistForall₂ (runLabelLE (d := d) (k := k))) := by
  have hLabel : (Set.univ : Set (RunLabel d k)).PartiallyWellOrderedOn
      (runLabelLE (d := d) (k := k)) :=
    Set.partiallyWellOrderedOn_univ_iff.mpr (runLabelLE_wqo d k)
  have hLists :=
    Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
      (runLabelLE (d := d) (k := k)) hLabel
  apply Set.partiallyWellOrderedOn_univ_iff.mp
  simpa using hLists

inductive VASRunTrace {d k : Nat} (rules : Fin k → PetriRule d) :
    VMarking d k → List (RunLabel d k) → VMarking d k → Prop
  | nil (m : VMarking d k) : VASRunTrace rules m [] m
  | cons (a : SplitAction k) {m mid n : VMarking d k}
      {rest : List (RunLabel d k)} :
      DisplacementStep (splitActionRule rules a) m mid →
      VASRunTrace rules mid rest n →
      VASRunTrace rules m ((a, mid) :: rest) n

theorem fixedWordRun_has_trace {d k : Nat}
    (rules : Fin k → PetriRule d)
    {w : List (SplitAction k)} {m n : VMarking d k}
    (h : FixedWordRun rules w m n) :
    ∃ trace : List (RunLabel d k),
      trace.map Prod.fst = w ∧ VASRunTrace rules m trace n := by
  induction h with
  | nil m => exact ⟨[], rfl, .nil m⟩
  | cons a hstep htail ih =>
      obtain ⟨trace, hword, hrun⟩ := ih
      exact ⟨(a, _) :: trace, by simp [hword], .cons a hstep hrun⟩

theorem vasRunTrace_fixedWordRun {d k : Nat}
    (rules : Fin k → PetriRule d)
    {m n : VMarking d k} {trace : List (RunLabel d k)}
    (h : VASRunTrace rules m trace n) :
    FixedWordRun rules (trace.map Prod.fst) m n := by
  induction h with
  | nil m => exact .nil m
  | cons a hstep hrest ih =>
      exact .cons a hstep ih

def RunEmbedding {d k : Nat}
    (src₁ tgt₁ : VMarking d k) (trace₁ : List (RunLabel d k))
    (src₂ tgt₂ : VMarking d k) (trace₂ : List (RunLabel d k)) : Prop :=
  src₁ ≤ src₂ ∧ List.SublistForall₂ runLabelLE trace₁ trace₂ ∧
    tgt₁ ≤ tgt₂

theorem runCode_wqo (d k : Nat) :
    WellQuasiOrdered
      (fun x y : VMarking d k × List (RunLabel d k) × VMarking d k =>
        RunEmbedding x.1 x.2.2 x.2.1 y.1 y.2.2 y.2.1) := by
  have hm : WellQuasiOrdered
      (fun x y : VMarking d k => x ≤ y) := wellQuasiOrdered_le
  have hl := runLabels_wqo d k
  letI : IsPreorder (List (RunLabel d k))
      (List.SublistForall₂ (runLabelLE (d := d) (k := k))) :=
    { refl := by intro xs; exact refl xs
      trans := by intro xs ys zs hxy hyz; exact _root_.trans hxy hyz }
  have hpair := hm.prod (hl.prod hm)
  exact hpair

structure ValidRunCode {d k : Nat} (rules : Fin k → PetriRule d) where
  src : VMarking d k
  trace : List (RunLabel d k)
  tgt : VMarking d k
  valid : VASRunTrace rules src trace tgt

theorem validRunCode_wqo {d k : Nat} (rules : Fin k → PetriRule d) :
    WellQuasiOrdered
      (fun x y : ValidRunCode rules =>
        RunEmbedding x.src x.tgt x.trace y.src y.tgt y.trace) := by
  intro f
  have hcode := runCode_wqo d k
    (fun n => ((f n).src, (f n).trace, (f n).tgt))
  exact hcode

#print axioms runLabelLE_wqo
#print axioms runLabels_wqo
#print axioms fixedWordRun_has_trace
#print axioms vasRunTrace_fixedWordRun
#print axioms runCode_wqo
#print axioms validRunCode_wqo

end RTA101
