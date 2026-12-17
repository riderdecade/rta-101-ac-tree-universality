import RTA101.SourceStepTrack

namespace RTA101

theorem sourceOut_to_profilePetriReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : GroundTerm A.signature)
    (q : Fin A.stateCount)
    (h : SourceOut A t q) :
    Reach (ACPetriStep (finiteProfileRules A f hf))
      (countMarking ((clusterFlatten f (A.signature.ac_binary f hf)
        t.toMixed).map (profileToken A f)))
      (countMarking ({Sum.inr q} : Multiset
        (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))) := by
  have ht := sourceReach_to_profilePetriReach A f hf
    (encodeCluster A f (A.signature.ac_binary f hf) t.toMixed) q
    (by simpa [SourceOut, decode_encodeCluster] using h)
  simpa [encodeCluster_initial_profiles] using ht

theorem sourceEventReach_step_ac_target (A : SourceAutomaton)
    {x y : MixedTerm A.signature A.stateCount}
    (h : Reach (SourceEvent A) x y) :
    ∃ z, Reach (StepModuloAC A) x z ∧ SourceAC z y := by
  induction h with
  | refl => exact ⟨_, .refl _, .refl _⟩
  | tail hprev hstep ih =>
      obtain ⟨z, hreach, hac⟩ := ih
      rcases hstep with hsourceAC | hmod
      · exact ⟨z, hreach, hac.trans hsourceAC⟩
      · exact ⟨_, .tail hreach (StepModuloAC.pre_ac A hac hmod), .refl _⟩

theorem sourceEventReach_to_state (A : SourceAutomaton)
    {x : MixedTerm A.signature A.stateCount}
    (q : Fin A.stateCount)
    (h : Reach (SourceEvent A) x (.state q)) :
    Reach (StepModuloAC A) x (.state q) := by
  obtain ⟨z, hreach, hac⟩ := sourceEventReach_step_ac_target A h
  have hz : z = .state q := hac.state_rigid.2 q rfl
  simpa [hz] using hreach

private theorem ACTree.flatten_card_pos {α : Type} (t : ACTree α) :
    0 < t.flatten.card := by
  induction t with
  | leaf x => simp [ACTree.flatten]
  | node l r ihl ihr =>
      simp [ACTree.flatten, Multiset.card_add]
      omega

private theorem ACTree.flatten_singleton_inv {α : Type}
    (t : ACTree α) (x : α)
    (h : t.flatten = ({x} : Multiset α)) : t = .leaf x := by
  cases t with
  | leaf y =>
      have hy : y = x := by simpa [ACTree.flatten] using h
      subst y
      rfl
  | node l r =>
      have hl := ACTree.flatten_card_pos l
      have hr := ACTree.flatten_card_pos r
      have hc := congrArg Multiset.card h
      simp [ACTree.flatten, Multiset.card_add] at hc
      omega

private theorem profileTree_single_state_inv (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (t : ACTree (ClusterToken A.stateCount f))
    (q : Fin A.stateCount)
    (h : (profileTree A f t).flatten =
      ({Sum.inr q} : Multiset
        (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))) :
    t = .leaf (.inr q) := by
  have ht := ACTree.flatten_singleton_inv (profileTree A f t) (.inr q) h
  cases t with
  | leaf z =>
      cases z with
      | inl atom => simp [profileTree, profileToken] at ht
      | inr p =>
          have hp : p = q := by simpa [profileTree, profileToken] using ht
          subst p
          rfl
  | node l r => simp [profileTree] at ht

def forgetTracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :
    ACTree (TrackedToken A f) → ACTree (ClusterToken A.stateCount f)
  | .leaf (.inl atom) => .leaf (.inl atom.origin)
  | .leaf (.inr q) => .leaf (.inr q)
  | .node l r => .node (forgetTracked A f l) (forgetTracked A f r)

theorem profileTree_forgetTracked (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (t : ACTree (TrackedToken A f)) :
    profileTree A f (forgetTracked A f t) = trackedProfileTree A f t := by
  induction t with
  | leaf z => cases z <;> rfl
  | node l r ihl ihr => simp [forgetTracked, profileTree, trackedProfileTree, ihl, ihr]

private theorem binaryNode_two_args_local (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount) :
    binaryNode f hbin (args (Fin.cast hbin.symm 0))
      (args (Fin.cast hbin.symm 1)) = .node f args := by
  unfold binaryNode
  congr 1
  funext i
  have hi : i.val < 2 := by simpa [hbin] using i.isLt
  by_cases h0 : i.val = 0
  · have heq : i = Fin.cast hbin.symm 0 := Fin.ext h0
    subst i
    simp
  · have h1 : i.val = 1 := by omega
    have heq : i = Fin.cast hbin.symm 1 := Fin.ext h1
    subst i
    simp [h0]

theorem decodeCluster_forget_encodeCluster (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (t : MixedTerm A.signature A.stateCount) :
    decodeCluster f hbin (forgetTracked A f (encodeCluster A f hbin t)) = t := by
  induction t using MixedTerm.rec with
  | state q => rfl
  | node g args ih =>
      by_cases hgf : g = f
      · subst g
        rw [encodeCluster_f_node]
        simp only [forgetTracked, decodeCluster]
        rw [ih (Fin.cast hbin.symm 0), ih (Fin.cast hbin.symm 1)]
        exact (binaryNode_two_args_local A f hbin args)
      · simp [encodeCluster, hgf, forgetTracked, decodeCluster,
          TrackedAtom.initial]

theorem profilePetriReach_to_sourceOut (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : GroundTerm A.signature)
    (q : Fin A.stateCount)
    (h : Reach (ACPetriStep (finiteProfileRules A f hf))
      (countMarking ((clusterFlatten f (A.signature.ac_binary f hf)
        t.toMixed).map (profileToken A f)))
      (countMarking ({Sum.inr q} : Multiset
        (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))) :
    SourceOut A t q := by
  let x := forgetTracked A f
    (encodeCluster A f (A.signature.ac_binary f hf) t.toMixed)
  have hstart : (profileTree A f x).flatten =
      (clusterFlatten f (A.signature.ac_binary f hf)
        t.toMixed).map (profileToken A f) := by
    simpa [x, profileTree_forgetTracked] using
      (encodeCluster_initial_profiles A f
        (A.signature.ac_binary f hf) t.toMixed)
  obtain ⟨y, hevent, htarget⟩ :=
    sourceEventReach_of_profilePetriReach A f hf x _
      (by simpa [hstart] using h)
  have hflat : (profileTree A f y).flatten =
      ({Sum.inr q} : Multiset
        (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)) :=
    countMarking_injective htarget
  have hy : y = .leaf (.inr q) :=
    profileTree_single_state_inv A f y q hflat
  subst y
  have hsource : Reach (SourceEvent A) t.toMixed (.state q) := by
    simpa [x, decodeCluster_forget_encodeCluster, decodeCluster] using hevent
  exact sourceEventReach_to_state A q hsource

theorem sourceOut_iff_profilePetriReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hf : A.signature.isAC f = true)
    (t : GroundTerm A.signature)
    (q : Fin A.stateCount) :
    SourceOut A t q ↔
      Reach (ACPetriStep (finiteProfileRules A f hf))
        (countMarking ((clusterFlatten f (A.signature.ac_binary f hf)
          t.toMixed).map (profileToken A f)))
        (countMarking ({Sum.inr q} : Multiset
          (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))) := by
  exact ⟨sourceOut_to_profilePetriReach A f hf t q,
    profilePetriReach_to_sourceOut A f hf t q⟩

#print axioms sourceOut_to_profilePetriReach
#print axioms sourceEventReach_to_state
#print axioms sourceOut_iff_profilePetriReach

end RTA101
