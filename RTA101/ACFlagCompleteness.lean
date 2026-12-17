import RTA101.ACFlagTransfer
import RTA101.ACFiniteTestConverse
import RTA101.ACGroundJoin

/-! Source-faithful AC-root flag completeness. -/

namespace RTA101

noncomputable def groundHeight {S : SourceSignature} : GroundTerm S → Nat :=
  GroundTerm.rec (motive := fun _ => Nat)
    (fun _ _ ih => 1 + Finset.univ.sup ih)

abbrev GroundAtom {S : SourceSignature} (f : Fin S.symbolCount) :=
  NonFGroundAtom S f

noncomputable def groundAtoms {S : SourceSignature}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2) :
    GroundTerm S → List (GroundAtom f) :=
  GroundTerm.rec (motive := fun _ => List (GroundAtom f))
    (fun g args ih =>
      if hgf : g = f then by
        subst g
        exact ih (Fin.cast hbin.symm 0) ++ ih (Fin.cast hbin.symm 1)
      else [⟨.node g args, hgf⟩])

theorem groundHeight_child_lt {S : SourceSignature}
    (g : Fin S.symbolCount) (args : Fin (S.arity g) → GroundTerm S)
    (i : Fin (S.arity g)) :
    groundHeight (args i) < groundHeight (.node g args) := by
  change groundHeight (args i) <
    1 + Finset.univ.sup (fun j => groundHeight (args j))
  have h := Finset.le_sup (f := fun j => groundHeight (args j))
    (Finset.mem_univ i)
  omega

theorem groundAtoms_node_f {S : SourceSignature}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (args : Fin (S.arity f) → GroundTerm S) :
    groundAtoms f hbin (.node f args) =
      groundAtoms f hbin (args (Fin.cast hbin.symm 0)) ++
      groundAtoms f hbin (args (Fin.cast hbin.symm 1)) := by
  simp [groundAtoms]

theorem groundAtoms_node_nonF {S : SourceSignature}
    (f g : Fin S.symbolCount) (hbin : S.arity f = 2)
    (hgf : g ≠ f) (args : Fin (S.arity g) → GroundTerm S) :
    groundAtoms f hbin (.node g args) = [⟨.node g args, hgf⟩] := by
  simp [groundAtoms, hgf]

theorem groundAtoms_ne_nil {S : SourceSignature}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (t : GroundTerm S) : groundAtoms f hbin t ≠ [] := by
  induction t with
  | node g args ih =>
      by_cases hgf : g = f
      · subst g
        rw [groundAtoms_node_f]
        intro h
        have hleft : groundAtoms f hbin (args (Fin.cast hbin.symm 0)) = [] :=
          (List.append_eq_nil_iff.mp h).1
        exact ih (Fin.cast hbin.symm 0) hleft
      · rw [groundAtoms_node_nonF f g hbin hgf]
        simp

theorem groundAtoms_height_le {S : SourceSignature}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (t : GroundTerm S) :
    ∀ atom ∈ groundAtoms f hbin t,
      groundHeight atom.val ≤ groundHeight t := by
  induction t with
  | node g args ih =>
      by_cases hgf : g = f
      · subst g
        rw [groundAtoms_node_f]
        intro atom hatom
        rcases List.mem_append.mp hatom with hleft | hright
        · have ha := ih (Fin.cast hbin.symm 0) atom hleft
          have hc := groundHeight_child_lt f args (Fin.cast hbin.symm 0)
          omega
        · have ha := ih (Fin.cast hbin.symm 1) atom hright
          have hc := groundHeight_child_lt f args (Fin.cast hbin.symm 1)
          omega
      · rw [groundAtoms_node_nonF f g hbin hgf]
        intro atom hatom
        simp only [List.mem_singleton] at hatom
        subst atom
        exact le_refl _

theorem groundAtoms_ac_root_length {S : SourceSignature}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (args : Fin (S.arity f) → GroundTerm S) :
    2 ≤ (groundAtoms f hbin (.node f args)).length := by
  rw [groundAtoms_node_f, List.length_append]
  have hl : 0 < (groundAtoms f hbin (args (Fin.cast hbin.symm 0))).length := by
    cases h : groundAtoms f hbin (args (Fin.cast hbin.symm 0)) with
    | nil => exact False.elim (groundAtoms_ne_nil f hbin _ h)
    | cons a rest => simp [h]
  have hr : 0 < (groundAtoms f hbin (args (Fin.cast hbin.symm 1))).length := by
    cases h : groundAtoms f hbin (args (Fin.cast hbin.symm 1)) with
    | nil => exact False.elim (groundAtoms_ne_nil f hbin _ h)
    | cons a rest => simp [h]
  omega

theorem groundAtoms_ac_root_height_lt {S : SourceSignature}
    (f : Fin S.symbolCount) (hbin : S.arity f = 2)
    (args : Fin (S.arity f) → GroundTerm S) :
    ∀ atom ∈ groundAtoms f hbin (.node f args),
      groundHeight atom.val < groundHeight (.node f args) := by
  rw [groundAtoms_node_f]
  intro atom hatom
  rcases List.mem_append.mp hatom with hleft | hright
  · exact lt_of_le_of_lt
      (groundAtoms_height_le f hbin _ atom hleft)
      (groundHeight_child_lt f args (Fin.cast hbin.symm 0))
  · exact lt_of_le_of_lt
      (groundAtoms_height_le f hbin _ atom hright)
      (groundHeight_child_lt f args (Fin.cast hbin.symm 1))

def groundAtomNonF (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (atom : GroundAtom f) :
    NonFNodeTerm A.stateCount f :=
  ⟨atom.val.toMixed, by
    cases atom with
    | mk t ht =>
        cases t with
        | node g args => exact ht⟩

def groundAtomToken (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (atom : GroundAtom f) :
    ClusterToken A.stateCount f :=
  .inl (groundAtomNonF A f atom)

theorem groundAtoms_flatten (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (t : GroundTerm A.signature) :
    (↑((groundAtoms f (A.signature.ac_binary f hf) t).map
      (groundAtomToken A f)) : Multiset (ClusterToken A.stateCount f)) =
      clusterFlatten f (A.signature.ac_binary f hf) t.toMixed := by
  induction t with
  | node g args ih =>
      by_cases hgf : g = f
      · subst g
        rw [groundAtoms_node_f, List.map_append]
        rw [← Multiset.coe_add]
        rw [ih (Fin.cast (A.signature.ac_binary f hf).symm 0),
          ih (Fin.cast (A.signature.ac_binary f hf).symm 1)]
        simp [GroundTerm.toMixed, clusterFlatten]
      · rw [groundAtoms_node_nonF f g (A.signature.ac_binary f hf) hgf]
        simp [groundAtomToken, GroundTerm.toMixed,
          clusterFlatten_nonF_node, hgf]
        rfl

noncomputable def exactGroundProfile (A : SourceAutomaton)
    (t : GroundTerm A.signature) : Finset (Fin A.stateCount) := by
  classical
  exact Finset.univ.filter (fun q => SourceOut A t q)

theorem mem_exactGroundProfile (A : SourceAutomaton)
    (t : GroundTerm A.signature) (q : Fin A.stateCount) :
    q ∈ exactGroundProfile A t ↔ SourceOut A t q := by
  classical
  simp [exactGroundProfile]

theorem groundAtom_outputProfile (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (atom : GroundAtom f) :
    outputProfile A f (groundAtomNonF A f atom) =
      exactGroundProfile A atom.val := by
  ext q
  rw [mem_outputProfile, mem_exactGroundProfile]
  rfl

noncomputable def groundAtomLabel (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (atom : GroundAtom f) :
    Fin (CanonicalProfileCount A.stateCount) :=
  Classical.choose
    ((canonicalProfileDecode_bijective A.stateCount).2
      (outputProfile A f (groundAtomNonF A f atom)))

theorem groundAtomLabel_decode (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (atom : GroundAtom f) :
    canonicalProfileDecode A.stateCount (groundAtomLabel A f atom) =
      exactGroundProfile A atom.val := by
  unfold groundAtomLabel
  exact (Classical.choose_spec
    ((canonicalProfileDecode_bijective A.stateCount).2
      (outputProfile A f (groundAtomNonF A f atom)))).trans
        (groundAtom_outputProfile A f atom)

theorem groundAtomLabel_correct (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (atom : GroundAtom f) :
    CorrectClusterLabel A f (groundAtomToken A f atom)
      (.inl (groundAtomLabel A f atom)) := by
  change canonicalProfileDecode A.stateCount (groundAtomLabel A f atom) =
    outputProfile A f (groundAtomNonF A f atom)
  exact Classical.choose_spec
    ((canonicalProfileDecode_bijective A.stateCount).2
      (outputProfile A f (groundAtomNonF A f atom)))

theorem groundAtomLabels_correct (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atoms : List (GroundAtom f)) :
    List.Forall₂ (CorrectClusterLabel A f)
      (atoms.map (groundAtomToken A f))
      (atoms.map (fun atom => Sum.inl (groundAtomLabel A f atom))) := by
  induction atoms with
  | nil => exact .nil
  | cons atom rest ih =>
      exact .cons (groundAtomLabel_correct A f atom) ih

theorem groundAtomLabels_marking (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atoms : List (GroundAtom f)) :
    canonicalClusterMarking A.stateCount
        (atoms.map (fun atom => Sum.inl (groundAtomLabel A f atom))) =
      tagListMarking (atoms.map (groundAtomLabel A f)) := by
  simp [canonicalClusterMarking, tagListMarking, List.map_map, Function.comp_def]

theorem ac_flag_complete_from_smaller (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (args : Fin (A.signature.arity f) → GroundTerm A.signature)
    (available : Finset (SourceFlag A))
    (hsmaller : ∀ u : GroundTerm A.signature,
      groundHeight u < groundHeight (.node f args) →
        (groundRoot u, exactGroundProfile A u) ∈ available)
    (S : Finset (Fin A.stateCount))
    (hbound : ∀ q, SourceOut A (.node f args) q → q ∈ S) :
    ∃ tags : List (Fin (CanonicalProfileCount A.stateCount)),
      2 ≤ tags.length ∧
      (∀ tag ∈ tags, ∃ g : Fin A.signature.symbolCount,
        g ≠ f ∧ (g, canonicalProfileDecode A.stateCount tag) ∈ available) ∧
      PureTagsAtLeastTwo (tagListMarking (q := A.stateCount) tags) ∧
      ACNoBadSingleton A f hf S (tagListMarking tags) := by
  let atoms := groundAtoms f (A.signature.ac_binary f hf) (.node f args)
  let tags := atoms.map (groundAtomLabel A f)
  have hlength : 2 ≤ tags.length := by
    simpa [tags, atoms] using
      groundAtoms_ac_root_length f (A.signature.ac_binary f hf) args
  have hflags : ∀ tag ∈ tags, ∃ g : Fin A.signature.symbolCount,
      g ≠ f ∧ (g, canonicalProfileDecode A.stateCount tag) ∈ available := by
    intro tag htag
    obtain ⟨atom, hatom, rfl⟩ := List.mem_map.mp htag
    refine ⟨groundRoot atom.val, atom.property, ?_⟩
    rw [groundAtomLabel_decode]
    exact hsmaller atom.val
      (groundAtoms_ac_root_height_lt f (A.signature.ac_binary f hf)
        args atom hatom)
  have hpure : PureTagsAtLeastTwo (tagListMarking (q := A.stateCount) tags) :=
    (pureTagsAtLeastTwo_iff_tagOnlyAtLeastTwo _).mpr
      ⟨tags, hlength, rfl⟩
  have hflatten :
      (↑(atoms.map (groundAtomToken A f)) :
        Multiset (ClusterToken A.stateCount f)) =
      clusterFlatten f (A.signature.ac_binary f hf)
        (GroundTerm.toMixed (stateCount := A.stateCount) (.node f args)) := by
    exact groundAtoms_flatten A f hf (.node f args)
  have hlabels : List.Forall₂ (CorrectClusterLabel A f)
      (atoms.map (groundAtomToken A f))
      (atoms.map (fun atom => Sum.inl (groundAtomLabel A f atom))) :=
    groundAtomLabels_correct A f atoms
  have hno :=
    (acNoBadSingleton_iff_sourceOut_subset A f hf S (.node f args)
      (atoms.map (groundAtomToken A f))
      (atoms.map (fun atom => Sum.inl (groundAtomLabel A f atom)))
      hflatten hlabels).mpr hbound
  rw [groundAtomLabels_marking] at hno
  exact ⟨tags, hlength, hflags, hpure, hno⟩

theorem ac_flag_complete_ground (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (t : GroundTerm A.signature) (ht : groundRoot t = f)
    (available : Finset (SourceFlag A))
    (hsmaller : ∀ u : GroundTerm A.signature,
      groundHeight u < groundHeight t →
        (groundRoot u, exactGroundProfile A u) ∈ available)
    (S : Finset (Fin A.stateCount))
    (hbound : ∀ q, SourceOut A t q → q ∈ S) :
    ∃ tags : List (Fin (CanonicalProfileCount A.stateCount)),
      2 ≤ tags.length ∧
      (∀ tag ∈ tags, ∃ g : Fin A.signature.symbolCount,
        g ≠ f ∧ (g, canonicalProfileDecode A.stateCount tag) ∈ available) ∧
      PureTagsAtLeastTwo (tagListMarking (q := A.stateCount) tags) ∧
      ACNoBadSingleton A f hf S (tagListMarking tags) := by
  cases t with
  | node g args =>
      dsimp [groundRoot] at ht
      subst g
      exact ac_flag_complete_from_smaller A f hf args available
        hsmaller S hbound

#print axioms groundAtoms_flatten
#print axioms groundAtoms_ac_root_length
#print axioms groundAtoms_ac_root_height_lt
#print axioms ac_flag_complete_from_smaller
#print axioms ac_flag_complete_ground

end RTA101
