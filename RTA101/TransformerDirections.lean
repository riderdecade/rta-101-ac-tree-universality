import RTA101.TransformerDirected

/-!
Integral direction structure for periodic relations.  A direction `v` has a
ray `b + ℕ•v` inside the relation.  For any additive submonoid, these
directions form another additive submonoid.  A comparable pair of actual VAS
runs supplies one such direction together with a fixed finite flat scheme.
This is a necessary ingredient of the smoothness/property-2' argument, not
the definability of the rational direction cone or full flattability.
-/

namespace RTA101

def IsIntegralDirection {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) (v : M) : Prop :=
  ∃ base : M, base ∈ P ∧ ∀ n : Nat, base + n • v ∈ P

theorem integralDirection_zero {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) : IsIntegralDirection P 0 := by
  refine ⟨0, P.zero_mem, ?_⟩
  intro n
  simpa using P.zero_mem

theorem integralDirection_add {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) {u v : M}
    (hu : IsIntegralDirection P u)
    (hv : IsIntegralDirection P v) :
    IsIntegralDirection P (u + v) := by
  obtain ⟨bu, hbu, hlineu⟩ := hu
  obtain ⟨bv, hbv, hlinev⟩ := hv
  refine ⟨bu + bv, P.add_mem hbu hbv, ?_⟩
  intro n
  have hsum := P.add_mem (hlineu n) (hlinev n)
  convert hsum using 1 <;> simp [smul_add] <;> abel

theorem integralDirection_nsmul {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) {v : M}
    (hv : IsIntegralDirection P v) (k : Nat) :
    IsIntegralDirection P (k • v) := by
  obtain ⟨base, hbase, hline⟩ := hv
  refine ⟨base, hbase, ?_⟩
  intro n
  simpa only [smul_smul] using hline (n * k)

theorem integralDirection_of_mem {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) {v : M} (hv : v ∈ P) :
    IsIntegralDirection P v := by
  refine ⟨0, P.zero_mem, ?_⟩
  intro n
  have hn : n • v ∈ P := by
    induction n with
    | zero => simpa using P.zero_mem
    | succ n ih =>
        simpa [succ_nsmul] using P.add_mem ih hv
  simpa using hn

def integralDirectionSubmonoid {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) : AddSubmonoid M where
  carrier := {v | IsIntegralDirection P v}
  zero_mem' := integralDirection_zero P
  add_mem' := by
    intro u v hu hv
    exact integralDirection_add P hu hv

def IsFlatIntegralDirection {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (direction : VMarking d k × VMarking d k) : Prop :=
  ∃ base : VMarking d k × VMarking d k,
    base ∈ transformerAddSubmonoid rules anchor ∧
      ∃ scheme : List (List (SplitAction k)),
        ∀ count : Nat,
          FlatSchemeRun rules scheme
            (anchor + (base.1 + count • direction.1))
            (anchor + (base.2 + count • direction.2))

theorem flatIntegralDirection_implies_direction {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    {direction : VMarking d k × VMarking d k}
    (h : IsFlatIntegralDirection rules anchor direction) :
    IsIntegralDirection (transformerAddSubmonoid rules anchor)
      direction := by
  obtain ⟨base, hbase, scheme, hscheme⟩ := h
  refine ⟨base, hbase, ?_⟩
  intro count
  change TransformerRelation rules anchor
    (base.1 + count • direction.1)
    (base.2 + count • direction.2)
  exact flatSchemeRun_reach rules (hscheme count)

theorem runEmbedding_integralDirection {d k : Nat}
    (rules : Fin k → PetriRule d)
    (anchor u₁ v₁ u₂ v₂ : VMarking d k)
    {trace₁ trace₂ : List (RunLabel d k)}
    (h₁ : VASRunTrace rules (anchor + u₁) trace₁ (anchor + v₁))
    (h₂ : VASRunTrace rules (anchor + u₂) trace₂ (anchor + v₂))
    (hemb : RunEmbedding (anchor + u₁) (anchor + v₁) trace₁
      (anchor + u₂) (anchor + v₂) trace₂) :
    IsIntegralDirection (transformerAddSubmonoid rules anchor)
      (u₂ - u₁, v₂ - v₁) := by
  obtain ⟨scheme, hscheme⟩ :=
    runEmbedding_anchor_line rules anchor u₁ v₁ u₂ v₂ h₁ h₂ hemb
  refine ⟨(u₁, v₁), ?_, ?_⟩
  · change TransformerRelation rules anchor u₁ v₁
    exact fixedWordRun_reach rules (vasRunTrace_fixedWordRun rules h₁)
  · intro n
    change TransformerRelation rules anchor
      (u₁ + n • (u₂ - u₁)) (v₁ + n • (v₂ - v₁))
    exact flatSchemeRun_reach rules (hscheme n)

theorem runEmbedding_flatIntegralDirection {d k : Nat}
    (rules : Fin k → PetriRule d)
    (anchor u₁ v₁ u₂ v₂ : VMarking d k)
    {trace₁ trace₂ : List (RunLabel d k)}
    (h₁ : VASRunTrace rules (anchor + u₁) trace₁ (anchor + v₁))
    (h₂ : VASRunTrace rules (anchor + u₂) trace₂ (anchor + v₂))
    (hemb : RunEmbedding (anchor + u₁) (anchor + v₁) trace₁
      (anchor + u₂) (anchor + v₂) trace₂) :
    IsFlatIntegralDirection rules anchor (u₂ - u₁, v₂ - v₁) := by
  obtain ⟨scheme, hscheme⟩ :=
    runEmbedding_anchor_line rules anchor u₁ v₁ u₂ v₂ h₁ h₂ hemb
  refine ⟨(u₁, v₁), ?_, scheme, ?_⟩
  · change TransformerRelation rules anchor u₁ v₁
    exact fixedWordRun_reach rules (vasRunTrace_fixedWordRun rules h₁)
  · exact hscheme

theorem transformer_subseq_flatDirections {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (sequence : Nat → VMarking d k × VMarking d k)
    (hsequence : ∀ i, TransformerRelation rules anchor
      (sequence i).1 (sequence i).2) :
    ∃ subseq : Nat ↪o Nat,
      ∀ i j : Nat, i ≤ j →
        ((sequence (subseq i)).1 ≤ (sequence (subseq j)).1 ∧
          (sequence (subseq i)).2 ≤ (sequence (subseq j)).2) ∧
          IsFlatIntegralDirection rules anchor
            ((sequence (subseq j)).1 - (sequence (subseq i)).1,
              (sequence (subseq j)).2 - (sequence (subseq i)).2) := by
  obtain ⟨subseq, hsubseq⟩ :=
    transformer_wellDirected rules anchor sequence hsequence
  refine ⟨subseq, ?_⟩
  intro i j hij
  obtain ⟨hle, scheme, hscheme⟩ := hsubseq i j hij
  refine ⟨hle, (sequence (subseq i)), ?_, scheme, ?_⟩
  · exact hsequence (subseq i)
  · exact hscheme

#print axioms integralDirection_zero
#print axioms integralDirection_add
#print axioms integralDirection_nsmul
#print axioms integralDirection_of_mem
#print axioms runEmbedding_integralDirection
#print axioms flatIntegralDirection_implies_direction
#print axioms runEmbedding_flatIntegralDirection
#print axioms transformer_subseq_flatDirections

end RTA101
