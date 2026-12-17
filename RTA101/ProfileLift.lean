import RTA101.ProfileQuotient

/-! Reverse lifting of finite profile-token steps to actual atom occurrences. -/

namespace RTA101

theorem select_mapped_occurrence {α β : Type} (f : α → β)
    (m : Multiset α) (b : β) (hb : b ∈ m.map f) :
    ∃ a : α, ∃ rest : Multiset α,
      f a = b ∧ m = a ::ₘ rest := by
  obtain ⟨a, ha, hfa⟩ := Multiset.mem_map.mp hb
  obtain ⟨rest, hm⟩ := Multiset.exists_cons_of_mem ha
  exact ⟨a, rest, hfa, hm⟩

theorem select_two_mapped_occurrences {α β : Type} (f : α → β)
    (m : Multiset α) (b₁ b₂ : β) (tail : Multiset β)
    (hm : m.map f = b₁ ::ₘ b₂ ::ₘ tail) :
    ∃ a₁ a₂ : α, ∃ rest : Multiset α,
      f a₁ = b₁ ∧ f a₂ = b₂ ∧
        m = a₁ ::ₘ a₂ ::ₘ rest ∧ rest.map f = tail := by
  have hb₁ : b₁ ∈ m.map f := by rw [hm]; simp
  obtain ⟨a₁, rest₁, ha₁, hsplit₁⟩ :=
    select_mapped_occurrence f m b₁ hb₁
  have htail₁ : rest₁.map f = b₂ ::ₘ tail := by
    rw [hsplit₁, Multiset.map_cons, ha₁] at hm
    exact (Multiset.cons_inj_right b₁).mp hm
  have hb₂ : b₂ ∈ rest₁.map f := by rw [htail₁]; simp
  obtain ⟨a₂, rest₂, ha₂, hsplit₂⟩ :=
    select_mapped_occurrence f rest₁ b₂ hb₂
  have htail₂ : rest₂.map f = tail := by
    rw [hsplit₂, Multiset.map_cons, ha₂] at htail₁
    exact (Multiset.cons_inj_right b₂).mp htail₁
  exact ⟨a₁, a₂, rest₂, ha₁, ha₂,
    by rw [hsplit₁, hsplit₂], htail₂⟩

theorem select_profile_atom (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (m : Multiset (ClusterToken A.stateCount f))
    (tag : Fin (ProfileCount A.stateCount))
    (tail : Multiset (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hm : m.map (profileToken A f) = Sum.inl tag ::ₘ tail) :
    ∃ atom : NonFNodeTerm A.stateCount f,
      ∃ rest : Multiset (ClusterToken A.stateCount f),
        profileTag A f atom = tag ∧
        m = Sum.inl atom ::ₘ rest ∧
        rest.map (profileToken A f) = tail := by
  have hmem : Sum.inl tag ∈ m.map (profileToken A f) := by
    rw [hm]
    simp
  obtain ⟨z, rest, hz, hsplit⟩ :=
    select_mapped_occurrence (profileToken A f) m (Sum.inl tag) hmem
  cases z with
  | inl atom =>
      have htag : profileTag A f atom = tag := Sum.inl.inj hz
      have hrest : rest.map (profileToken A f) = tail := by
        rw [hsplit, Multiset.map_cons, hz] at hm
        exact (Multiset.cons_inj_right (Sum.inl tag)).mp hm
      exact ⟨atom, rest, htag, hsplit, hrest⟩
  | inr q =>
      simp [profileToken] at hz

theorem select_profile_state (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (m : Multiset (ClusterToken A.stateCount f))
    (q : Fin A.stateCount)
    (tail : Multiset (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hm : m.map (profileToken A f) = Sum.inr q ::ₘ tail) :
    ∃ rest : Multiset (ClusterToken A.stateCount f),
      m = Sum.inr q ::ₘ rest ∧
      rest.map (profileToken A f) = tail := by
  have hmem : Sum.inr q ∈ m.map (profileToken A f) := by
    rw [hm]
    simp
  obtain ⟨z, rest, hz, hsplit⟩ :=
    select_mapped_occurrence (profileToken A f) m (Sum.inr q) hmem
  cases z with
  | inl atom => simp [profileToken] at hz
  | inr p =>
      have hp : p = q := Sum.inr.inj hz
      subst p
      have hrest : rest.map (profileToken A f) = tail := by
        rw [hsplit, Multiset.map_cons, hz] at hm
        exact (Multiset.cons_inj_right (Sum.inr q)).mp hm
      exact ⟨rest, hsplit, hrest⟩

theorem select_two_profile_states (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (m : Multiset (ClusterToken A.stateCount f))
    (q r : Fin A.stateCount)
    (tail : Multiset (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hm : m.map (profileToken A f) = Sum.inr q ::ₘ Sum.inr r ::ₘ tail) :
    ∃ rest : Multiset (ClusterToken A.stateCount f),
      m = Sum.inr q ::ₘ Sum.inr r ::ₘ rest ∧
      rest.map (profileToken A f) = tail := by
  obtain ⟨z₁, z₂, rest, hz₁, hz₂, hsplit, hrest⟩ :=
    select_two_mapped_occurrences (profileToken A f) m
      (Sum.inr q) (Sum.inr r) tail hm
  cases z₁ with
  | inl atom => simp [profileToken] at hz₁
  | inr p =>
      cases z₂ with
      | inl atom => simp [profileToken] at hz₂
      | inr s =>
          have hp : p = q := Sum.inr.inj hz₁
          have hs : s = r := Sum.inr.inj hz₂
          subst p
          subst s
          exact ⟨rest, hsplit, hrest⟩

theorem profilePetriStep_lift (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (m : Multiset (ClusterToken A.stateCount f))
    (n : Marking (ProfileCount A.stateCount + A.stateCount))
    (h : ACPetriStep (finiteProfileRules A f hf)
      (countMarking (m.map (profileToken A f))) n) :
    ∃ m' : Multiset (ClusterToken A.stateCount f),
      ACMultisetStep (sourceACRules A f hf) m m' ∧
      countMarking (m'.map (profileToken A f)) = n := by
  cases h with
  | atom tag q hq hfires =>
      obtain ⟨tail, hsrc, hdst⟩ := lift_petri_fire (atomRule tag q)
        ({Sum.inl tag} : Multiset
          (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
        {Sum.inr q} (m.map (profileToken A f))
        (by simpa [atomRule, tokenPlace, tagPlace] using (
          countMarking_singleton
            (Sum.inl tag : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        (by simpa [atomRule, tokenPlace, statePlace] using (
          countMarking_singleton
            (Sum.inr q : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        n hfires
      have hcons : m.map (profileToken A f) = Sum.inl tag ::ₘ tail := by
        simpa using hsrc
      obtain ⟨atom, rest, htag, hm, hrest⟩ :=
        select_profile_atom A f m tag tail hcons
      let m' : Multiset (ClusterToken A.stateCount f) :=
        Sum.inr q ::ₘ rest
      refine ⟨m', ?_, ?_⟩
      · rw [hm]
        exact .add rest (.atom atom q
          ((profileTag_out_iff A f hf atom q).mp (by simpa [htag] using hq)))
      · have hmap : m'.map (profileToken A f) = Sum.inr q ::ₘ tail := by
          simp [m', profileToken, hrest]
        rw [hmap]
        exact hdst.symm
  | epsilon q p hqp hfires =>
      obtain ⟨tail, hsrc, hdst⟩ := lift_petri_fire (epsilonRule q p)
        ({Sum.inr q} : Multiset
          (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
        {Sum.inr p} (m.map (profileToken A f))
        (by simpa [epsilonRule, tokenPlace, statePlace] using (
          countMarking_singleton
            (Sum.inr q : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        (by simpa [epsilonRule, tokenPlace, statePlace] using (
          countMarking_singleton
            (Sum.inr p : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        n hfires
      have hcons : m.map (profileToken A f) = Sum.inr q ::ₘ tail := by
        simpa using hsrc
      obtain ⟨rest, hm, hrest⟩ :=
        select_profile_state A f m q tail hcons
      let m' : Multiset (ClusterToken A.stateCount f) :=
        Sum.inr p ::ₘ rest
      refine ⟨m', ?_, ?_⟩
      · rw [hm]
        exact .add rest (.epsilon q p hqp)
      · have hmap : m'.map (profileToken A f) = Sum.inr p ::ₘ tail := by
          simp [m', profileToken, hrest]
        rw [hmap]
        exact hdst.symm
  | contract q s out hqs hfires =>
      obtain ⟨tail, hsrc, hdst⟩ := lift_petri_fire (contractRule q s out)
        ({Sum.inr q} + {Sum.inr s} : Multiset
          (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
        {Sum.inr out} (m.map (profileToken A f))
        (by simpa [contractRule, tokenPlace, statePlace] using (
          countMarking_pair
            (Sum.inr q : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
            (Sum.inr s)))
        (by simpa [contractRule, tokenPlace, statePlace] using (
          countMarking_singleton
            (Sum.inr out : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        n hfires
      have hcons : m.map (profileToken A f) =
          Sum.inr q ::ₘ Sum.inr s ::ₘ tail := by
        simpa using hsrc
      obtain ⟨rest, hm, hrest⟩ :=
        select_two_profile_states A f m q s tail hcons
      let m' : Multiset (ClusterToken A.stateCount f) :=
        Sum.inr out ::ₘ rest
      refine ⟨m', ?_, ?_⟩
      · rw [hm]
        simpa [add_assoc] using
          (ACMultisetStep.add rest (.contract q s out
            (by simpa [finiteProfileRules] using hqs)))
      · have hmap : m'.map (profileToken A f) = Sum.inr out ::ₘ tail := by
          simp [m', profileToken, hrest]
        rw [hmap]
        exact hdst.symm
  | relabel q s p t hrel hfires =>
      obtain ⟨tail, hsrc, hdst⟩ := lift_petri_fire (relabelRule q s p t)
        ({Sum.inr q} + {Sum.inr s} : Multiset
          (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
        ({Sum.inr p} + {Sum.inr t}) (m.map (profileToken A f))
        (by simpa [relabelRule, tokenPlace, statePlace] using (
          countMarking_pair
            (Sum.inr q : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
            (Sum.inr s)))
        (by simpa [relabelRule, tokenPlace, statePlace] using (
          countMarking_pair
            (Sum.inr p : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
            (Sum.inr t)))
        n hfires
      have hcons : m.map (profileToken A f) =
          Sum.inr q ::ₘ Sum.inr s ::ₘ tail := by
        simpa using hsrc
      obtain ⟨rest, hm, hrest⟩ :=
        select_two_profile_states A f m q s tail hcons
      let m' : Multiset (ClusterToken A.stateCount f) :=
        Sum.inr p ::ₘ Sum.inr t ::ₘ rest
      refine ⟨m', ?_, ?_⟩
      · rw [hm]
        simpa [add_assoc] using
          (ACMultisetStep.add rest (.relabel q s p t
            (by simpa [finiteProfileRules] using hrel)))
      · have hmap : m'.map (profileToken A f) =
            Sum.inr p ::ₘ Sum.inr t ::ₘ tail := by
          simp [m', profileToken, hrest]
        rw [hmap]
        simpa [add_assoc] using hdst.symm

theorem profilePetriReach_lift (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (m : Multiset (ClusterToken A.stateCount f))
    (n : Marking (ProfileCount A.stateCount + A.stateCount))
    (h : Reach (ACPetriStep (finiteProfileRules A f hf))
      (countMarking (m.map (profileToken A f))) n) :
    ∃ m' : Multiset (ClusterToken A.stateCount f),
      Reach (ACMultisetStep (sourceACRules A f hf)) m m' ∧
      countMarking (m'.map (profileToken A f)) = n := by
  induction h with
  | refl => exact ⟨m, .refl _, rfl⟩
  | tail hprev hstep ih =>
      obtain ⟨b, hmb, hb⟩ := ih
      rw [← hb] at hstep
      obtain ⟨c, hbc, hc⟩ := profilePetriStep_lift A f hf b _ hstep
      exact ⟨c, .tail hmb hbc, hc⟩

theorem concreteMultisetReach_lift_to_tree {Atom State : Type}
    (r : ACRules Atom State)
    {m n : Multiset (Atom ⊕ State)}
    (h : Reach (ACMultisetStep r) m n)
    (x : ACRootTree Atom State) (hx : x.flatten = m) :
    ∃ y : ACRootTree Atom State,
      Reach (AbstractRootEvent r) x y ∧ y.flatten = n := by
  induction h generalizing x with
  | refl => exact ⟨x, .refl _, hx⟩
  | tail hprev hstep ih =>
      obtain ⟨y, hxy, hy⟩ := ih x hx
      obtain ⟨z, hyz, hz⟩ := hstep.lift_to_tree y hy
      exact ⟨z, .tail hxy (Or.inr hyz), hz⟩

theorem sourceEventReach_of_profilePetriReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (x : ACTree (ClusterToken A.stateCount f))
    (n : Marking (ProfileCount A.stateCount + A.stateCount))
    (h : Reach (ACPetriStep (finiteProfileRules A f hf))
      (countMarking ((profileTree A f x).flatten)) n) :
    ∃ y : ACTree (ClusterToken A.stateCount f),
      Reach (SourceEvent A)
        (decodeCluster f (A.signature.ac_binary f hf) x)
        (decodeCluster f (A.signature.ac_binary f hf) y) ∧
      countMarking ((profileTree A f y).flatten) = n := by
  rw [profileTree_flatten] at h
  obtain ⟨targetM, hmulti, hcount⟩ :=
    profilePetriReach_lift A f hf x.flatten n h
  obtain ⟨y, hroot, hy⟩ :=
    concreteMultisetReach_lift_to_tree (sourceACRules A f hf)
      hmulti x rfl
  refine ⟨y, decodeCluster_rootReach_reachable A f hf hroot, ?_⟩
  rw [profileTree_flatten, hy]
  exact hcount

#print axioms select_two_mapped_occurrences
#print axioms select_two_profile_states
#print axioms sourceEventReach_of_profilePetriReach

end RTA101
