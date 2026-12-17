import RTA101.RunMultiGap

/-!
Well-directedness of the fixed-anchor transformer relation for the actual
controlled literal VAS.  Every infinite sequence of reachable endpoint
offsets has a common increasing subsequence such that every line between an
earlier and a later point is covered by a fixed finite word scheme.  This is
the ordinary-VAS run-order step behind Leroux IX.1; smoothness and the
semilinear-subrelation decomposition are separate, still-open dependencies.
-/

namespace RTA101

theorem reach_has_fixedWordRun {d k : Nat}
    (rules : Fin k → PetriRule d)
    {m n : VMarking d k}
    (h : Reach (DStep rules) m n) :
    ∃ word : List (SplitAction k), FixedWordRun rules word m n := by
  induction h with
  | refl => exact ⟨[], .nil _⟩
  | tail hprev hstep ih =>
      obtain ⟨word, hword⟩ := ih
      obtain ⟨a, ha⟩ := (dStep_iff_splitAction rules _ _).mp hstep
      exact ⟨word ++ [a], fixedWordRun_append rules hword
        (.cons a ha (.nil _))⟩

theorem reach_has_trace {d k : Nat}
    (rules : Fin k → PetriRule d)
    {m n : VMarking d k}
    (h : Reach (DStep rules) m n) :
    ∃ trace : List (RunLabel d k), VASRunTrace rules m trace n := by
  obtain ⟨word, hword⟩ := reach_has_fixedWordRun rules h
  obtain ⟨trace, _, htrace⟩ := fixedWordRun_has_trace rules hword
  exact ⟨trace, htrace⟩

instance validRunCodeEmbedding_preorder {d k : Nat}
    (rules : Fin k → PetriRule d) :
    IsPreorder (ValidRunCode rules)
      (fun x y => RunEmbedding x.src x.tgt x.trace y.src y.tgt y.trace) where
  refl x := by
    refine ⟨le_refl _, ?_, le_refl _⟩
    exact refl _
  trans x y z hxy hyz := by
    exact ⟨hxy.1.trans hyz.1,
      _root_.trans hxy.2.1 hyz.2.1,
      hxy.2.2.trans hyz.2.2⟩

theorem anchor_add_cancel_le {d k : Nat}
    (anchor u v : VMarking d k)
    (h : anchor + u ≤ anchor + v) : u ≤ v := by
  intro z
  have hz : (anchor + u) z ≤ (anchor + v) z := h z
  simp only [Pi.add_apply] at hz
  exact Nat.add_le_add_iff_left.mp hz

theorem anchor_add_sub_cancel {d k : Nat}
    (anchor u v : VMarking d k)
    (_h : u ≤ v) :
    (anchor + v) - (anchor + u) = v - u := by
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, Nat.add_sub_add_left]

theorem runEmbedding_anchor_line {d k : Nat}
    (rules : Fin k → PetriRule d)
    (anchor u₁ v₁ u₂ v₂ : VMarking d k)
    {trace₁ trace₂ : List (RunLabel d k)}
    (h₁ : VASRunTrace rules (anchor + u₁) trace₁ (anchor + v₁))
    (h₂ : VASRunTrace rules (anchor + u₂) trace₂ (anchor + v₂))
    (hemb : RunEmbedding (anchor + u₁) (anchor + v₁) trace₁
      (anchor + u₂) (anchor + v₂) trace₂) :
    ∃ scheme : List (List (SplitAction k)),
      ∀ count : Nat,
        FlatSchemeRun rules scheme
          (anchor + (u₁ + count • (u₂ - u₁)))
          (anchor + (v₁ + count • (v₂ - v₁))) := by
  obtain ⟨scheme, hscheme⟩ := runEmbedding_flat_scheme rules h₁ h₂ hemb
  have hu : u₁ ≤ u₂ := anchor_add_cancel_le anchor u₁ u₂ hemb.1
  have hv : v₁ ≤ v₂ := anchor_add_cancel_le anchor v₁ v₂ hemb.2.2
  have hsu := anchor_add_sub_cancel anchor u₁ u₂ hu
  have hsv := anchor_add_sub_cancel anchor v₁ v₂ hv
  refine ⟨scheme, ?_⟩
  intro count
  have h := hscheme count
  rw [hsu, hsv] at h
  convert h using 1 <;> abel

def TransformerWellDirected {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k) : Prop :=
  ∀ sequence : Nat → VMarking d k × VMarking d k,
    (∀ i, TransformerRelation rules anchor
      (sequence i).1 (sequence i).2) →
    ∃ subseq : Nat ↪o Nat,
      ∀ i j : Nat, i ≤ j →
        ((sequence (subseq i)).1 ≤ (sequence (subseq j)).1 ∧
          (sequence (subseq i)).2 ≤ (sequence (subseq j)).2) ∧
          ∃ scheme : List (List (SplitAction k)),
            ∀ count : Nat,
              FlatSchemeRun rules scheme
                (anchor + ((sequence (subseq i)).1 +
                  count • ((sequence (subseq j)).1 -
                    (sequence (subseq i)).1)))
                (anchor + ((sequence (subseq i)).2 +
                  count • ((sequence (subseq j)).2 -
                    (sequence (subseq i)).2)))

theorem transformer_wellDirected {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k) :
    TransformerWellDirected rules anchor := by
  intro sequence hsequence
  classical
  have htrace (i : Nat) : ∃ trace : List (RunLabel d k),
      VASRunTrace rules (anchor + (sequence i).1) trace
        (anchor + (sequence i).2) :=
    reach_has_trace rules (hsequence i)
  let codes (i : Nat) : ValidRunCode rules :=
    { src := anchor + (sequence i).1
      trace := Classical.choose (htrace i)
      tgt := anchor + (sequence i).2
      valid := Classical.choose_spec (htrace i) }
  obtain ⟨subseq, hmono⟩ :=
    (validRunCode_wqo rules).exists_monotone_subseq codes
  refine ⟨subseq, ?_⟩
  intro i j hij
  have hemb := hmono i j hij
  have hu := anchor_add_cancel_le anchor
    (sequence (subseq i)).1 (sequence (subseq j)).1 hemb.1
  have hv := anchor_add_cancel_le anchor
    (sequence (subseq i)).2 (sequence (subseq j)).2 hemb.2.2
  refine ⟨⟨hu, hv⟩, ?_⟩
  exact runEmbedding_anchor_line rules anchor
    (sequence (subseq i)).1 (sequence (subseq i)).2
    (sequence (subseq j)).1 (sequence (subseq j)).2
    (codes (subseq i)).valid (codes (subseq j)).valid
    hemb

theorem transformer_wellDirected_mem {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (sequence : Nat → VMarking d k × VMarking d k)
    (hsequence : ∀ i, TransformerRelation rules anchor
      (sequence i).1 (sequence i).2) :
    ∃ subseq : Nat ↪o Nat,
      ∀ i j : Nat, i ≤ j →
        ((sequence (subseq i)).1 ≤ (sequence (subseq j)).1 ∧
          (sequence (subseq i)).2 ≤ (sequence (subseq j)).2) ∧
          ∀ count : Nat,
            TransformerRelation rules anchor
              ((sequence (subseq i)).1 +
                count • ((sequence (subseq j)).1 -
                  (sequence (subseq i)).1))
              ((sequence (subseq i)).2 +
                count • ((sequence (subseq j)).2 -
                  (sequence (subseq i)).2)) := by
  obtain ⟨subseq, hsubseq⟩ :=
    transformer_wellDirected rules anchor sequence hsequence
  refine ⟨subseq, ?_⟩
  intro i j hij
  obtain ⟨hle, scheme, hscheme⟩ := hsubseq i j hij
  refine ⟨hle, ?_⟩
  intro count
  exact flatSchemeRun_reach rules (hscheme count)

#print axioms reach_has_fixedWordRun
#print axioms reach_has_trace
#print axioms runEmbedding_anchor_line
#print axioms transformer_wellDirected
#print axioms transformer_wellDirected_mem

end RTA101
