import RTA101.ACReindexReach
import RTA101.SourceOutProfile

/-! Relating a finite canonical AC-cluster label list to source output. -/

namespace RTA101

def canonicalClusterMarking (q : Nat)
    (labels : List (Fin (CanonicalProfileCount q) ⊕ Fin q)) :
    Marking (CanonicalProfileCount q + q) :=
  countMarking (labels : Multiset _)

def reindexToken {a b q : Nat} (e : Fin a ≃ Fin b) :
    (Fin a ⊕ Fin q) → (Fin b ⊕ Fin q)
  | .inl i => .inl (e i)
  | .inr j => .inr j

theorem acPlaceReindex_tokenPlace {a b q : Nat} (e : Fin a ≃ Fin b)
    (z : Fin a ⊕ Fin q) :
    acPlaceReindex e (tokenPlace z) = tokenPlace (reindexToken e z) := by
  cases z with
  | inl i => exact acPlaceReindex_tag e i
  | inr j => exact acPlaceReindex_state e j

theorem acTransport_countMarking_list {a b q : Nat} (e : Fin a ≃ Fin b)
    (labels : List (Fin a ⊕ Fin q)) :
    acTransportMarking e (countMarking (labels : Multiset _)) =
      countMarking (a := b) (q := q)
        (↑(labels.map (reindexToken e)) : Multiset (Fin b ⊕ Fin q)) := by
  induction labels with
  | nil =>
      funext p
      simp [acTransportMarking, countMarking]
  | cons z rest ih =>
      have hcons : ((z :: rest : List _) : Multiset _) =
          ({z} : Multiset _) + (rest : Multiset _) := rfl
      simp only [hcons, List.map_cons, countMarking_add,
        acTransportMarking_add, ih, countMarking_singleton,
        acTransportMarking_unit, acPlaceReindex_tokenPlace]
      have hcons' :
          (↑(reindexToken e z :: rest.map (reindexToken e)) : Multiset _) =
            ({reindexToken e z} : Multiset _) +
              (↑(rest.map (reindexToken e)) : Multiset _) := rfl
      rw [hcons', countMarking_add, countMarking_singleton]

def CorrectClusterLabel (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (token : ClusterToken A.stateCount f)
    (label : Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount) : Prop :=
  match token, label with
  | .inl atom, .inl tag =>
      canonicalProfileDecode A.stateCount tag = outputProfile A f atom
  | .inr state, .inr labelState => state = labelState
  | _, _ => False

theorem CorrectClusterLabel.reindex_eq_profileToken (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {token : ClusterToken A.stateCount f}
    {label : Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount}
    (h : CorrectClusterLabel A f token label) :
    reindexToken (canonicalToLegacyProfile A.stateCount) label =
      profileToken A f token := by
  cases token <;> cases label
  case inl.inl atom tag =>
    change canonicalProfileDecode A.stateCount tag = outputProfile A f atom at h
    change Sum.inl (canonicalToLegacyProfile A.stateCount tag) =
      Sum.inl (profileTag A f atom)
    congr 1
    simp [canonicalToLegacyProfile, profileTag, h]
  case inr.inr state labelState =>
    change state = labelState at h
    subst labelState
    rfl
  all_goals exact False.elim h

theorem correctClusterLabels_map_eq (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {tokens : List (ClusterToken A.stateCount f)}
    {labels : List (Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount)}
    (h : List.Forall₂ (CorrectClusterLabel A f) tokens labels) :
    labels.map (reindexToken (canonicalToLegacyProfile A.stateCount)) =
      tokens.map (profileToken A f) := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
      simp [CorrectClusterLabel.reindex_eq_profileToken A f h, ih]

theorem canonicalClusterMarking_transport_eq (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (t : GroundTerm A.signature)
    (tokens : List (ClusterToken A.stateCount f))
    (labels : List (Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hflatten : (↑tokens : Multiset (ClusterToken A.stateCount f)) =
      clusterFlatten f (A.signature.ac_binary f hf) t.toMixed)
    (hlabels : List.Forall₂ (CorrectClusterLabel A f) tokens labels) :
    acTransportMarking (canonicalToLegacyProfile A.stateCount)
      (canonicalClusterMarking A.stateCount labels) =
        countMarking ((clusterFlatten f (A.signature.ac_binary f hf)
          t.toMixed).map (profileToken A f)) := by
  rw [canonicalClusterMarking, acTransport_countMarking_list]
  rw [correctClusterLabels_map_eq A f hlabels]
  rw [← hflatten]
  simp

theorem SourceAutomaton.canonicalClusterReachBool_iff_sourceOut
    (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (t : GroundTerm A.signature) (q : Fin A.stateCount)
    (tokens : List (ClusterToken A.stateCount f))
    (labels : List (Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hflatten : (↑tokens : Multiset (ClusterToken A.stateCount f)) =
      clusterFlatten f (A.signature.ac_binary f hf) t.toMixed)
    (hlabels : List.Forall₂ (CorrectClusterLabel A f) tokens labels) :
    (A.canonicalACRuleBoolCode f hf).reachBool
      (canonicalClusterMarking A.stateCount labels)
      (unitMarking (statePlace (a := CanonicalProfileCount A.stateCount) q)) = true ↔
        SourceOut A t q := by
  rw [A.canonicalACSingletonReachBool_iff_legacy f hf]
  rw [canonicalClusterMarking_transport_eq A f hf t tokens labels hflatten hlabels]
  have htarget :
      countMarking ({Sum.inr q} : Multiset
        (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)) =
        unitMarking (statePlace (a := ProfileCount A.stateCount) q) := by
    exact countMarking_singleton (Sum.inr q)
  have hsource := sourceOut_iff_profilePetriReach A f hf t q
  rw [htarget] at hsource
  exact hsource.symm

theorem SourceAutomaton.canonicalClusterLabels_exist (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (t : GroundTerm A.signature) :
    ∃ tokens : List (ClusterToken A.stateCount f),
      ∃ labels : List
        (Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount),
        (↑tokens : Multiset (ClusterToken A.stateCount f)) =
          clusterFlatten f (A.signature.ac_binary f hf) t.toMixed ∧
        List.Forall₂ (CorrectClusterLabel A f) tokens labels := by
  classical
  let tokens : List (ClusterToken A.stateCount f) :=
    (clusterFlatten f (A.signature.ac_binary f hf)
      (GroundTerm.toMixed (stateCount := A.stateCount) t)).toList
  let labelOf : ClusterToken A.stateCount f →
      Fin (CanonicalProfileCount A.stateCount) ⊕ Fin A.stateCount
    | .inl atom => .inl (Classical.choose
        ((canonicalProfileDecode_bijective A.stateCount).2 (outputProfile A f atom)))
    | .inr state => .inr state
  refine ⟨tokens, tokens.map labelOf, ?_, ?_⟩
  · simp [tokens]
  · induction tokens with
    | nil => exact .nil
    | cons z rest ih =>
        apply List.Forall₂.cons
        · cases z with
          | inl atom =>
              exact (Classical.choose_spec
                ((canonicalProfileDecode_bijective A.stateCount).2
                  (outputProfile A f atom)))
          | inr state => rfl
        · exact ih

#print axioms canonicalClusterMarking
#print axioms SourceAutomaton.canonicalClusterReachBool_iff_sourceOut
#print axioms SourceAutomaton.canonicalClusterLabels_exist

#eval (List.finRange (CanonicalProfileCount 1 + 1)).map
  (canonicalClusterMarking 1
    ((List.finRange (CanonicalProfileCount 1)).map Sum.inl))

end RTA101
