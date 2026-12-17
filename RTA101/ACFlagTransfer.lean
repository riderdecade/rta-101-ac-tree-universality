import RTA101.ACSourceBoolBridge
import RTA101.FlagSemantics

/-! Semantic AC-flag transfer, with the root test kept as an exact proposition. -/

namespace RTA101

theorem acPetriStep_mono_rules {a q : Nat}
    {r s : ACRules (Fin a) (Fin q)}
    (hatom : ∀ i j, r.atomOut i j → s.atomOut i j)
    (hepsilon : ∀ i j, r.epsilon i j → s.epsilon i j)
    (hcontract : ∀ i j out, r.contract i j out → s.contract i j out)
    (hrelabel : ∀ i j out₁ out₂,
      r.relabel i j out₁ out₂ → s.relabel i j out₁ out₂)
    {m n : Marking (a + q)} (h : ACPetriStep r m n) : ACPetriStep s m n := by
  cases h with
  | atom i j hij hf => exact .atom i j (hatom i j hij) hf
  | epsilon i j hij hf => exact .epsilon i j (hepsilon i j hij) hf
  | contract i j out hij hf => exact .contract i j out (hcontract i j out hij) hf
  | relabel i j out₁ out₂ hij hf =>
      exact .relabel i j out₁ out₂ (hrelabel i j out₁ out₂ hij) hf

theorem acPetriReach_mono_rules {a q : Nat}
    {r s : ACRules (Fin a) (Fin q)}
    (hatom : ∀ i j, r.atomOut i j → s.atomOut i j)
    (hepsilon : ∀ i j, r.epsilon i j → s.epsilon i j)
    (hcontract : ∀ i j out, r.contract i j out → s.contract i j out)
    (hrelabel : ∀ i j out₁ out₂,
      r.relabel i j out₁ out₂ → s.relabel i j out₁ out₂)
    {m n : Marking (a + q)} (h : Reach (ACPetriStep r) m n) :
    Reach (ACPetriStep s) m n := by
  induction h with
  | refl => exact Reach.refl _
  | tail hprev hstep ih =>
      exact Reach.tail ih
        (acPetriStep_mono_rules hatom hepsilon hcontract hrelabel hstep)

def ACNoBadSingleton (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (B : Finset (Fin A.stateCount))
    (m : Marking (CanonicalProfileCount A.stateCount + A.stateCount)) : Prop :=
  ∀ q : Fin A.stateCount, q ∉ B →
    ¬ Reach (ACPetriStep (A.canonicalACRuleBoolCode f hf).toRules) m
        (unitMarking (statePlace (a := CanonicalProfileCount A.stateCount) q))

theorem acNoBadSingleton_sourceOut_subset (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (B : Finset (Fin A.stateCount))
    (t : GroundTerm A.signature)
    (tokens : List (ClusterToken A.stateCount f))
    (labels : List (Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hflatten : (↑tokens : Multiset (ClusterToken A.stateCount f)) =
      clusterFlatten f (A.signature.ac_binary f hf) t.toMixed)
    (hlabels : List.Forall₂ (CorrectClusterLabel A f) tokens labels)
    (hgood : ACNoBadSingleton A f hf B
      (canonicalClusterMarking A.stateCount labels)) :
    ∀ q, SourceOut A t q → q ∈ B := by
  intro q hout
  by_contra hnot
  have hreach :=
    (A.canonicalClusterReachBool_iff_sourceOut f hf t q tokens labels
      hflatten hlabels).mpr hout
  have hreach' := ((A.canonicalACRuleBoolCode f hf).reachBool_correct
    (canonicalClusterMarking A.stateCount labels)
    (unitMarking (statePlace (a := CanonicalProfileCount A.stateCount) q))).mp hreach
  exact hgood q hnot hreach'

theorem acNoBadSingleton_iff_sourceOut_subset (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (B : Finset (Fin A.stateCount))
    (t : GroundTerm A.signature)
    (tokens : List (ClusterToken A.stateCount f))
    (labels : List (Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hflatten : (↑tokens : Multiset (ClusterToken A.stateCount f)) =
      clusterFlatten f (A.signature.ac_binary f hf) t.toMixed)
    (hlabels : List.Forall₂ (CorrectClusterLabel A f) tokens labels) :
    ACNoBadSingleton A f hf B (canonicalClusterMarking A.stateCount labels) ↔
      ∀ q, SourceOut A t q → q ∈ B := by
  constructor
  · exact acNoBadSingleton_sourceOut_subset A f hf B t tokens labels
      hflatten hlabels
  · intro hbound q hnot hreach
    have hbool := ((A.canonicalACRuleBoolCode f hf).reachBool_correct
      (canonicalClusterMarking A.stateCount labels)
      (unitMarking (statePlace (a := CanonicalProfileCount A.stateCount) q))).mpr hreach
    have hout := (A.canonicalClusterReachBool_iff_sourceOut f hf t q
      tokens labels hflatten hlabels).mp hbool
    exact hnot (hbound q hout)

theorem SourceAutomaton.ac_exact_profile_completeness (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (B : Finset (Fin A.stateCount)) (t : GroundTerm A.signature)
    (hbound : ∀ q, SourceOut A t q → q ∈ B) :
    ∃ tokens : List (ClusterToken A.stateCount f),
      ∃ labels : List
        (Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount),
        (↑tokens : Multiset (ClusterToken A.stateCount f)) =
          clusterFlatten f (A.signature.ac_binary f hf) t.toMixed ∧
        List.Forall₂ (CorrectClusterLabel A f) tokens labels ∧
        ACNoBadSingleton A f hf B
          (canonicalClusterMarking A.stateCount labels) := by
  obtain ⟨tokens, labels, hflatten, hlabels⟩ :=
    A.canonicalClusterLabels_exist f hf t
  exact ⟨tokens, labels, hflatten, hlabels,
    (acNoBadSingleton_iff_sourceOut_subset A f hf B t tokens labels
      hflatten hlabels).mpr hbound⟩

#print axioms acPetriReach_mono_rules
#print axioms acNoBadSingleton_sourceOut_subset
#print axioms SourceAutomaton.ac_exact_profile_completeness

end RTA101
