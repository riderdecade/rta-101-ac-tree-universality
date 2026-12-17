import RTA101.ACFlagTransfer
import RTA101.ProfileLift
import RTA101.ACGroundJoin

/-! Per-occurrence lifting from exact profiles to selected upper-bound profiles. -/

namespace RTA101

noncomputable def occurrenceProfileToken (A : SourceAutomaton) {n : Nat}
    (exact : Fin n → Finset (Fin A.stateCount)) :
    (Fin n ⊕ Fin A.stateCount) →
      (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
  | .inl i => .inl (profileEquiv A.stateCount (exact i))
  | .inr q => .inr q

def occurrenceUpperRules (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {n : Nat} (upper : Fin n → Finset (Fin A.stateCount)) :
    ACRules (Fin n) (Fin A.stateCount) where
  atomOut i q := q ∈ upper i
  epsilon := (sourceACRules A f hf).epsilon
  contract := (sourceACRules A f hf).contract
  relabel := (sourceACRules A f hf).relabel

theorem select_occurrence_profile_atom (A : SourceAutomaton) {n : Nat}
    (exact : Fin n → Finset (Fin A.stateCount))
    (m : Multiset (Fin n ⊕ Fin A.stateCount))
    (tag : Fin (ProfileCount A.stateCount))
    (tail : Multiset (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hm : m.map (occurrenceProfileToken A exact) = Sum.inl tag ::ₘ tail) :
    ∃ i : Fin n, ∃ rest : Multiset (Fin n ⊕ Fin A.stateCount),
      profileEquiv A.stateCount (exact i) = tag ∧
      m = Sum.inl i ::ₘ rest ∧
      rest.map (occurrenceProfileToken A exact) = tail := by
  have hmem : Sum.inl tag ∈ m.map (occurrenceProfileToken A exact) := by
    rw [hm]
    simp
  obtain ⟨z, rest, hz, hsplit⟩ :=
    select_mapped_occurrence (occurrenceProfileToken A exact) m (Sum.inl tag) hmem
  cases z with
  | inl i =>
      have htag : profileEquiv A.stateCount (exact i) = tag := Sum.inl.inj hz
      have hrest : rest.map (occurrenceProfileToken A exact) = tail := by
        rw [hsplit, Multiset.map_cons, hz] at hm
        exact (Multiset.cons_inj_right (Sum.inl tag)).mp hm
      exact ⟨i, rest, htag, hsplit, hrest⟩
  | inr q => simp [occurrenceProfileToken] at hz

theorem select_occurrence_profile_state (A : SourceAutomaton) {n : Nat}
    (exact : Fin n → Finset (Fin A.stateCount))
    (m : Multiset (Fin n ⊕ Fin A.stateCount))
    (q : Fin A.stateCount)
    (tail : Multiset (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hm : m.map (occurrenceProfileToken A exact) = Sum.inr q ::ₘ tail) :
    ∃ rest : Multiset (Fin n ⊕ Fin A.stateCount),
      m = Sum.inr q ::ₘ rest ∧
      rest.map (occurrenceProfileToken A exact) = tail := by
  have hmem : Sum.inr q ∈ m.map (occurrenceProfileToken A exact) := by
    rw [hm]
    simp
  obtain ⟨z, rest, hz, hsplit⟩ :=
    select_mapped_occurrence (occurrenceProfileToken A exact) m (Sum.inr q) hmem
  cases z with
  | inl i => simp [occurrenceProfileToken] at hz
  | inr p =>
      have hp : p = q := Sum.inr.inj hz
      subst p
      have hrest : rest.map (occurrenceProfileToken A exact) = tail := by
        rw [hsplit, Multiset.map_cons, hz] at hm
        exact (Multiset.cons_inj_right (Sum.inr q)).mp hm
      exact ⟨rest, hsplit, hrest⟩

theorem select_two_occurrence_profile_states (A : SourceAutomaton) {n : Nat}
    (exact : Fin n → Finset (Fin A.stateCount))
    (m : Multiset (Fin n ⊕ Fin A.stateCount))
    (q s : Fin A.stateCount)
    (tail : Multiset (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
    (hm : m.map (occurrenceProfileToken A exact) =
      Sum.inr q ::ₘ Sum.inr s ::ₘ tail) :
    ∃ rest : Multiset (Fin n ⊕ Fin A.stateCount),
      m = Sum.inr q ::ₘ Sum.inr s ::ₘ rest ∧
      rest.map (occurrenceProfileToken A exact) = tail := by
  obtain ⟨z₁, z₂, rest, hz₁, hz₂, hsplit, hrest⟩ :=
    select_two_mapped_occurrences (occurrenceProfileToken A exact) m
      (Sum.inr q) (Sum.inr s) tail hm
  cases z₁ with
  | inl i => simp [occurrenceProfileToken] at hz₁
  | inr p =>
      cases z₂ with
      | inl i => simp [occurrenceProfileToken] at hz₂
      | inr u =>
          have hp : p = q := Sum.inr.inj hz₁
          have hu : u = s := Sum.inr.inj hz₂
          subst p
          subst u
          exact ⟨rest, hsplit, hrest⟩

theorem profilePetriStep_lift_to_occurrences (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {n : Nat} (exact upper : Fin n → Finset (Fin A.stateCount))
    (hsub : ∀ i, exact i ⊆ upper i)
    (m : Multiset (Fin n ⊕ Fin A.stateCount))
    (target : Marking (ProfileCount A.stateCount + A.stateCount))
    (h : ACPetriStep (finiteProfileRules A f hf)
      (countMarking (m.map (occurrenceProfileToken A exact))) target) :
    ∃ m' : Multiset (Fin n ⊕ Fin A.stateCount),
      ACMultisetStep (occurrenceUpperRules A f hf upper) m m' ∧
      countMarking (m'.map (occurrenceProfileToken A exact)) = target := by
  cases h with
  | atom tag q hq hfires =>
      obtain ⟨tail, hsrc, hdst⟩ := lift_petri_fire (atomRule tag q)
        ({Sum.inl tag} : Multiset
          (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
        {Sum.inr q} (m.map (occurrenceProfileToken A exact))
        (by simpa [atomRule, tokenPlace, tagPlace] using
          (countMarking_singleton
            (Sum.inl tag : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        (by simpa [atomRule, tokenPlace, statePlace] using
          (countMarking_singleton
            (Sum.inr q : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        _ hfires
      have hcons : m.map (occurrenceProfileToken A exact) =
          Sum.inl tag ::ₘ tail := by simpa using hsrc
      obtain ⟨i, rest, htag, hm, hrest⟩ :=
        select_occurrence_profile_atom A exact m tag tail hcons
      have hexact : q ∈ exact i := by
        have hmem : q ∈ (profileEquiv A.stateCount).symm tag := by
          simpa [finiteProfileRules] using hq
        rw [← htag] at hmem
        simpa using hmem
      let m' : Multiset (Fin n ⊕ Fin A.stateCount) := Sum.inr q ::ₘ rest
      refine ⟨m', ?_, ?_⟩
      · rw [hm]
        exact .add rest (.atom i q (hsub i hexact))
      · have hmap : m'.map (occurrenceProfileToken A exact) =
            Sum.inr q ::ₘ tail := by
          simp [m', occurrenceProfileToken, hrest]
        rw [hmap]
        exact hdst.symm
  | epsilon q p hqp hfires =>
      obtain ⟨tail, hsrc, hdst⟩ := lift_petri_fire (epsilonRule q p)
        ({Sum.inr q} : Multiset
          (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
        {Sum.inr p} (m.map (occurrenceProfileToken A exact))
        (by simpa [epsilonRule, tokenPlace, statePlace] using
          (countMarking_singleton
            (Sum.inr q : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        (by simpa [epsilonRule, tokenPlace, statePlace] using
          (countMarking_singleton
            (Sum.inr p : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        _ hfires
      have hcons : m.map (occurrenceProfileToken A exact) =
          Sum.inr q ::ₘ tail := by simpa using hsrc
      obtain ⟨rest, hm, hrest⟩ :=
        select_occurrence_profile_state A exact m q tail hcons
      let m' : Multiset (Fin n ⊕ Fin A.stateCount) := Sum.inr p ::ₘ rest
      refine ⟨m', ?_, ?_⟩
      · rw [hm]
        exact .add rest (.epsilon q p (by simpa [occurrenceUpperRules, finiteProfileRules] using hqp))
      · have hmap : m'.map (occurrenceProfileToken A exact) =
            Sum.inr p ::ₘ tail := by
          simp [m', occurrenceProfileToken, hrest]
        rw [hmap]
        exact hdst.symm
  | contract q s out hqs hfires =>
      obtain ⟨tail, hsrc, hdst⟩ := lift_petri_fire (contractRule q s out)
        ({Sum.inr q} + {Sum.inr s} : Multiset
          (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
        {Sum.inr out} (m.map (occurrenceProfileToken A exact))
        (by simpa [contractRule, tokenPlace, statePlace] using
          (countMarking_pair
            (Sum.inr q : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
            (Sum.inr s)))
        (by simpa [contractRule, tokenPlace, statePlace] using
          (countMarking_singleton
            (Sum.inr out : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)))
        _ hfires
      have hcons : m.map (occurrenceProfileToken A exact) =
          Sum.inr q ::ₘ Sum.inr s ::ₘ tail := by simpa using hsrc
      obtain ⟨rest, hm, hrest⟩ :=
        select_two_occurrence_profile_states A exact m q s tail hcons
      let m' : Multiset (Fin n ⊕ Fin A.stateCount) := Sum.inr out ::ₘ rest
      refine ⟨m', ?_, ?_⟩
      · rw [hm]
        simpa [add_assoc] using
          (ACMultisetStep.add rest (.contract q s out
            (by simpa [occurrenceUpperRules, finiteProfileRules] using hqs)))
      · have hmap : m'.map (occurrenceProfileToken A exact) =
            Sum.inr out ::ₘ tail := by
          simp [m', occurrenceProfileToken, hrest]
        rw [hmap]
        exact hdst.symm
  | relabel q s p t hrel hfires =>
      obtain ⟨tail, hsrc, hdst⟩ := lift_petri_fire (relabelRule q s p t)
        ({Sum.inr q} + {Sum.inr s} : Multiset
          (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount))
        ({Sum.inr p} + {Sum.inr t})
        (m.map (occurrenceProfileToken A exact))
        (by simpa [relabelRule, tokenPlace, statePlace] using
          (countMarking_pair
            (Sum.inr q : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
            (Sum.inr s)))
        (by simpa [relabelRule, tokenPlace, statePlace] using
          (countMarking_pair
            (Sum.inr p : Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
            (Sum.inr t)))
        _ hfires
      have hcons : m.map (occurrenceProfileToken A exact) =
          Sum.inr q ::ₘ Sum.inr s ::ₘ tail := by simpa using hsrc
      obtain ⟨rest, hm, hrest⟩ :=
        select_two_occurrence_profile_states A exact m q s tail hcons
      let m' : Multiset (Fin n ⊕ Fin A.stateCount) :=
        Sum.inr p ::ₘ Sum.inr t ::ₘ rest
      refine ⟨m', ?_, ?_⟩
      · rw [hm]
        simpa [add_assoc] using
          (ACMultisetStep.add rest (.relabel q s p t
            (by simpa [occurrenceUpperRules, finiteProfileRules] using hrel)))
      · have hmap : m'.map (occurrenceProfileToken A exact) =
            Sum.inr p ::ₘ Sum.inr t ::ₘ tail := by
          simp [m', occurrenceProfileToken, hrest]
        rw [hmap]
        simpa [add_assoc] using hdst.symm

theorem profilePetriReach_lift_to_occurrences (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {n : Nat} (exact upper : Fin n → Finset (Fin A.stateCount))
    (hsub : ∀ i, exact i ⊆ upper i)
    (m : Multiset (Fin n ⊕ Fin A.stateCount))
    (target : Marking (ProfileCount A.stateCount + A.stateCount))
    (h : Reach (ACPetriStep (finiteProfileRules A f hf))
      (countMarking (m.map (occurrenceProfileToken A exact))) target) :
    ∃ m' : Multiset (Fin n ⊕ Fin A.stateCount),
      Reach (ACMultisetStep (occurrenceUpperRules A f hf upper)) m m' ∧
      countMarking (m'.map (occurrenceProfileToken A exact)) = target := by
  induction h with
  | refl => exact ⟨m, .refl _, rfl⟩
  | tail hprev hstep ih =>
      obtain ⟨b, hmb, hb⟩ := ih
      rw [← hb] at hstep
      obtain ⟨c, hbc, hc⟩ :=
        profilePetriStep_lift_to_occurrences A f hf exact upper hsub b _ hstep
      exact ⟨c, .tail hmb hbc, hc⟩

def mapAtomToken {α β State : Type} (encode : α → β) :
    (α ⊕ State) → (β ⊕ State)
  | .inl a => .inl (encode a)
  | .inr q => .inr q

theorem acMultisetStep_map {Atom₁ Atom₂ State : Type}
    {r : ACRules Atom₁ State} {s : ACRules Atom₂ State}
    (encode : Atom₁ → Atom₂)
    (hatom : ∀ i q, r.atomOut i q → s.atomOut (encode i) q)
    (hepsilon : ∀ i j, r.epsilon i j → s.epsilon i j)
    (hcontract : ∀ i j out, r.contract i j out → s.contract i j out)
    (hrelabel : ∀ i j out₁ out₂,
      r.relabel i j out₁ out₂ → s.relabel i j out₁ out₂)
    {m n : Multiset (Atom₁ ⊕ State)} (h : ACMultisetStep r m n) :
    ACMultisetStep s (m.map (mapAtomToken encode))
      (n.map (mapAtomToken encode)) := by
  induction h with
  | atom i q hij =>
      simpa [mapAtomToken] using
        (ACMultisetStep.atom (r := s) (encode i) q (hatom i q hij))
  | epsilon i j hij =>
      simpa [mapAtomToken] using
        (ACMultisetStep.epsilon (r := s) i j (hepsilon i j hij))
  | contract i j out hij =>
      simpa [mapAtomToken, Multiset.map_add] using
        (ACMultisetStep.contract (r := s) i j out (hcontract i j out hij))
  | relabel i j out₁ out₂ hij =>
      simpa [mapAtomToken, Multiset.map_add] using
        (ACMultisetStep.relabel (r := s) i j out₁ out₂
          (hrelabel i j out₁ out₂ hij))
  | add rest h ih =>
      simpa [Multiset.map_add] using
        (ACMultisetStep.add (rest.map (mapAtomToken encode)) ih)

theorem acMultisetReach_map {Atom₁ Atom₂ State : Type}
    {r : ACRules Atom₁ State} {s : ACRules Atom₂ State}
    (encode : Atom₁ → Atom₂)
    (hatom : ∀ i q, r.atomOut i q → s.atomOut (encode i) q)
    (hepsilon : ∀ i j, r.epsilon i j → s.epsilon i j)
    (hcontract : ∀ i j out, r.contract i j out → s.contract i j out)
    (hrelabel : ∀ i j out₁ out₂,
      r.relabel i j out₁ out₂ → s.relabel i j out₁ out₂)
    {m n : Multiset (Atom₁ ⊕ State)}
    (h : Reach (ACMultisetStep r) m n) :
    Reach (ACMultisetStep s)
      (m.map (mapAtomToken encode)) (n.map (mapAtomToken encode)) := by
  induction h with
  | refl => exact Reach.refl _
  | tail hprev hstep ih =>
      exact Reach.tail ih
        (acMultisetStep_map encode hatom hepsilon hcontract hrelabel hstep)

theorem occurrenceProfileToken_singleton_inv (A : SourceAutomaton)
    {n : Nat} (exact : Fin n → Finset (Fin A.stateCount))
    (m : Multiset (Fin n ⊕ Fin A.stateCount))
    (q : Fin A.stateCount)
    (h : countMarking (m.map (occurrenceProfileToken A exact)) =
      unitMarking (statePlace (a := ProfileCount A.stateCount) q)) :
    m = {Sum.inr q} := by
  have hmap : m.map (occurrenceProfileToken A exact) = {Sum.inr q} := by
    apply countMarking_injective
    simpa [countMarking_singleton, tokenPlace, statePlace] using h
  obtain ⟨z, hm, hz⟩ := Multiset.map_eq_singleton.mp hmap
  cases z with
  | inl i => simp [occurrenceProfileToken] at hz
  | inr p =>
      have hp : p = q := by simpa [occurrenceProfileToken] using hz
      subst p
      exact hm

theorem exactProfileReach_implies_upperReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {n a : Nat} (exact : Fin n → Finset (Fin A.stateCount))
    (available : Fin a → Finset (Fin A.stateCount))
    (chosen : Fin n → Fin a)
    (hsub : ∀ i, exact i ⊆ available (chosen i))
    (m : Multiset (Fin n ⊕ Fin A.stateCount))
    (q : Fin A.stateCount)
    (hreach : Reach (ACPetriStep (finiteProfileRules A f hf))
      (countMarking (m.map (occurrenceProfileToken A exact)))
      (unitMarking (statePlace (a := ProfileCount A.stateCount) q))) :
    Reach (ACPetriStep (A.acRuleBoolCode f hf available).toRules)
      (countMarking (m.map (mapAtomToken chosen)))
      (unitMarking (statePlace (a := a) q)) := by
  let upper : Fin n → Finset (Fin A.stateCount) :=
    fun i => available (chosen i)
  obtain ⟨m', hmreach, htarget⟩ :=
    profilePetriReach_lift_to_occurrences A f hf exact upper hsub m _ hreach
  have hatom : ∀ i q,
      (occurrenceUpperRules A f hf upper).atomOut i q →
        (A.acRuleBoolCode f hf available).toRules.atomOut (chosen i) q := by
    intro i j hij
    simpa [occurrenceUpperRules, upper, SourceAutomaton.acRuleBoolCode,
      ACRuleBoolCode.toRules] using hij
  have hepsilon : ∀ i j,
      (occurrenceUpperRules A f hf upper).epsilon i j →
        (A.acRuleBoolCode f hf available).toRules.epsilon i j := by
    intro i j hij
    exact (A.acRuleBoolCode_epsilon_iff f hf available i j).mpr
      (by simpa [occurrenceUpperRules, finiteProfileRules] using hij)
  have hcontract : ∀ i j out,
      (occurrenceUpperRules A f hf upper).contract i j out →
        (A.acRuleBoolCode f hf available).toRules.contract i j out := by
    intro i j out hij
    exact (A.acRuleBoolCode_contract_iff f hf available i j out).mpr
      (by simpa [occurrenceUpperRules, finiteProfileRules] using hij)
  have hrelabel : ∀ i j out₁ out₂,
      (occurrenceUpperRules A f hf upper).relabel i j out₁ out₂ →
        (A.acRuleBoolCode f hf available).toRules.relabel i j out₁ out₂ := by
    intro i j out₁ out₂ hij
    exact (A.acRuleBoolCode_relabel_iff f hf available i j out₁ out₂).mpr
      (by simpa [occurrenceUpperRules, finiteProfileRules] using hij)
  have hglobal := acMultisetReach_map chosen hatom hepsilon hcontract
    hrelabel hmreach
  have hm' : m' = {Sum.inr q} :=
    occurrenceProfileToken_singleton_inv A exact m' q htarget
  subst m'
  have hpetri := multisetReach_to_petriReach
    (A.acRuleBoolCode f hf available).toRules hglobal
  simpa [mapAtomToken, countMarking_singleton, tokenPlace, statePlace] using hpetri

structure ACUpperFlag (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) where
  root : Fin A.signature.symbolCount
  bound : Finset (Fin A.stateCount)
  root_ne : root ≠ f
  semantic : SourceFlagTrue A root bound

noncomputable def ACUpperFlag.groundAtom {A : SourceAutomaton}
    {f : Fin A.signature.symbolCount} (item : ACUpperFlag A f) :
    NonFGroundAtom A.signature f :=
  ⟨.node item.root (Classical.choose item.semantic), item.root_ne⟩

def groundOpaqueAtom {S : SourceSignature} {q : Nat}
    (f : Fin S.symbolCount) (x : NonFGroundAtom S f) :
    NonFNodeTerm q f :=
  ⟨x.1.toMixed, by
    rcases x with ⟨⟨g, args⟩, hx⟩
    simpa [groundRoot, GroundTerm.toMixed, IsNonFNode] using hx⟩

theorem atomToken_eq_groundOpaqueAtom {S : SourceSignature} {q : Nat}
    (f : Fin S.symbolCount) (x : NonFGroundAtom S f) :
    atomToken (q := q) f x = Sum.inl (groundOpaqueAtom (q := q) f x) := by
  rfl

noncomputable def ACUpperFlag.exactProfile {A : SourceAutomaton}
    {f : Fin A.signature.symbolCount} (item : ACUpperFlag A f) :
    Finset (Fin A.stateCount) :=
  outputProfile A f (groundOpaqueAtom f item.groundAtom)

theorem ACUpperFlag.exactProfile_subset_bound {A : SourceAutomaton}
    {f : Fin A.signature.symbolCount} (item : ACUpperFlag A f) :
    item.exactProfile ⊆ item.bound := by
  intro q hq
  have hout := (mem_outputProfile A f
    (groundOpaqueAtom f item.groundAtom) q).mp hq
  exact (Classical.choose_spec item.semantic) q
    (by simpa [ACUpperFlag.groundAtom, groundOpaqueAtom, SourceOut] using hout)

theorem profileToken_atomToken_ground (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (x : NonFGroundAtom A.signature f) :
    profileToken A f (atomToken (q := A.stateCount) f x) =
      Sum.inl (profileEquiv A.stateCount
        (outputProfile A f (groundOpaqueAtom f x))) := by
  simp [atomToken_eq_groundOpaqueAtom, profileToken, profileTag]

noncomputable def acUpperFlagGroundWitness (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (selected : Fin a → ACUpperFlag A f)
    (i j : Fin a) (rest : List (Fin a)) : GroundTerm A.signature :=
  joinGroundAtoms f (A.signature.ac_binary f hf)
    (selected i).groundAtom
    ((j :: rest).map fun k => (selected k).groundAtom)

theorem acUpperFlagGroundWitness_flatten (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (selected : Fin a → ACUpperFlag A f)
    (i j : Fin a) (rest : List (Fin a)) :
    clusterFlatten f (A.signature.ac_binary f hf)
        ((acUpperFlagGroundWitness A f hf selected i j rest).toMixed
          (stateCount := A.stateCount)) =
      (↑((i :: j :: rest).map
        (fun tag => atomToken (q := A.stateCount) f
          (selected tag).groundAtom)) :
        Multiset (ClusterToken A.stateCount f)) := by
  simpa [acUpperFlagGroundWitness, List.map_cons, List.map_map,
    Function.comp_def] using
    (clusterFlatten_joinGroundAtoms (q := A.stateCount)
      f (A.signature.ac_binary f hf) (selected i).groundAtom
      ((j :: rest).map fun k => (selected k).groundAtom))

def occurrenceStart {n q : Nat} : Multiset (Fin n ⊕ Fin q) :=
  ↑((List.finRange n).map (Sum.inl : Fin n → Fin n ⊕ Fin q))

theorem occurrenceStart_map_chosen {a q : Nat}
    (tags : List (Fin a)) :
    countMarking ((occurrenceStart (n := tags.length) (q := q)).map
      (mapAtomToken tags.get)) = tagListMarking tags := by
  have htags : (List.finRange tags.length).map tags.get = tags := by
    simpa only [List.ofFn_eq_map] using (List.ofFn_get tags)
  have hlist : (List.finRange tags.length).map
      (fun pos => mapAtomToken tags.get
        (Sum.inl pos : Fin tags.length ⊕ Fin q)) =
        tags.map (Sum.inl : Fin a → Fin a ⊕ Fin q) := by
    calc
      _ = ((List.finRange tags.length).map tags.get).map
          (Sum.inl : Fin a → Fin a ⊕ Fin q) := by
            rw [List.map_map]
            rfl
      _ = tags.map (Sum.inl : Fin a → Fin a ⊕ Fin q) := by rw [htags]
  unfold occurrenceStart tagListMarking
  rw [Multiset.map_coe]
  simpa [List.map_map, Function.comp_def] using
    congrArg (fun xs : List (Fin a ⊕ Fin q) =>
      countMarking (Multiset.ofList xs)) hlist

theorem occurrenceStart_exact_profile_map (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {a : Nat} (selected : Fin a → ACUpperFlag A f)
    (tags : List (Fin a)) :
    (occurrenceStart (n := tags.length) (q := A.stateCount)).map
        (occurrenceProfileToken A
          (fun pos => (selected (tags.get pos)).exactProfile)) =
      (↑(tags.map (fun tag =>
        profileToken A f (atomToken (q := A.stateCount) f
          (selected tag).groundAtom))) :
        Multiset (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)) := by
  have htags : (List.finRange tags.length).map tags.get = tags := by
    simpa only [List.ofFn_eq_map] using (List.ofFn_get tags)
  have hlist : (List.finRange tags.length).map
      (fun pos => occurrenceProfileToken A
        (fun idx => (selected (tags.get idx)).exactProfile)
          (Sum.inl pos : Fin tags.length ⊕ Fin A.stateCount)) =
      tags.map (fun tag => profileToken A f
        (atomToken (q := A.stateCount) f (selected tag).groundAtom)) := by
    calc
      _ = ((List.finRange tags.length).map tags.get).map
            (fun tag => profileToken A f
              (atomToken (q := A.stateCount) f (selected tag).groundAtom)) := by
            rw [List.map_map]
            apply List.map_congr_left
            intro pos hpos
            simp [occurrenceProfileToken, ACUpperFlag.exactProfile,
              profileToken_atomToken_ground]
      _ = _ := by rw [htags]
  unfold occurrenceStart
  rw [Multiset.map_coe]
  simpa [List.map_map, Function.comp_def] using
    congrArg (fun xs : List
      (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount) =>
        (Multiset.ofList xs)) hlist

def ACFlagTestProp (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (available : Fin a → Finset (Fin A.stateCount))
    (S : Finset (Fin A.stateCount)) : Prop :=
  ∃ tags : List (Fin a), 2 ≤ tags.length ∧
    ∀ q : Fin A.stateCount, q ∉ S →
      ¬ Reach (ACPetriStep (A.acRuleBoolCode f hf available).toRules)
          (tagListMarking tags)
          (unitMarking (statePlace (a := a) q))

theorem ACFlagTestProp_iff_X_counterexample (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (available : Fin a → Finset (Fin A.stateCount))
    (S : Finset (Fin A.stateCount)) :
    ACFlagTestProp A f hf available S ↔
      ∃ m : Marking (a + A.stateCount), TagOnlyAtLeastTwo m ∧
        ∀ q : Fin A.stateCount, q ∉ S →
          ¬ Reach (ACPetriStep (A.acRuleBoolCode f hf available).toRules) m
              (unitMarking (statePlace (a := a) q)) := by
  constructor
  · rintro ⟨tags, hlen, hbad⟩
    exact ⟨tagListMarking tags, ⟨tags, hlen, rfl⟩, hbad⟩
  · rintro ⟨m, ⟨tags, hlen, hm⟩, hbad⟩
    subst m
    exact ⟨tags, hlen, hbad⟩

theorem acUpperFlagGroundWitness_output_subset (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (selected : Fin a → ACUpperFlag A f)
    (S : Finset (Fin A.stateCount))
    (i j : Fin a) (rest : List (Fin a))
    (hgood : ∀ q : Fin A.stateCount, q ∉ S →
      ¬ Reach (ACPetriStep
          (A.acRuleBoolCode f hf (fun tag => (selected tag).bound)).toRules)
        (tagListMarking (i :: j :: rest))
        (unitMarking (statePlace (a := a) q))) :
    ∀ q, SourceOut A (acUpperFlagGroundWitness A f hf selected i j rest) q →
      q ∈ S := by
  intro q hout
  by_contra hbad
  let tags : List (Fin a) := i :: j :: rest
  let exact : Fin tags.length → Finset (Fin A.stateCount) :=
    fun pos => (selected (tags.get pos)).exactProfile
  let available : Fin a → Finset (Fin A.stateCount) :=
    fun tag => (selected tag).bound
  have hsub : ∀ pos, exact pos ⊆ available (tags.get pos) := by
    intro pos
    exact (selected (tags.get pos)).exactProfile_subset_bound
  have hlegacy :=
    (sourceOut_iff_profilePetriReach A f hf
      (acUpperFlagGroundWitness A f hf selected i j rest) q).mp hout
  have hstart :
      countMarking ((occurrenceStart (n := tags.length)
        (q := A.stateCount)).map (occurrenceProfileToken A exact)) =
      countMarking ((clusterFlatten f (A.signature.ac_binary f hf)
        ((acUpperFlagGroundWitness A f hf selected i j rest).toMixed
          (stateCount := A.stateCount))).map (profileToken A f)) := by
    rw [acUpperFlagGroundWitness_flatten]
    exact congrArg countMarking
      (by simpa [tags, exact, List.map_map, Function.comp_def] using
        (occurrenceStart_exact_profile_map A f selected tags))
  have htarget :
      countMarking ({Sum.inr q} : Multiset
        (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)) =
          unitMarking (statePlace (a := ProfileCount A.stateCount) q) := by
    exact countMarking_singleton (Sum.inr q)
  rw [htarget, ← hstart] at hlegacy
  have hreach := exactProfileReach_implies_upperReach A f hf exact
    available tags.get hsub (occurrenceStart (n := tags.length)
      (q := A.stateCount)) q hlegacy
  rw [occurrenceStart_map_chosen] at hreach
  exact hgood q hbad (by simpa [tags, available] using hreach)

theorem ACFlagTestProp.sound (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (selected : Fin a → ACUpperFlag A f)
    (S : Finset (Fin A.stateCount))
    (h : ACFlagTestProp A f hf (fun tag => (selected tag).bound) S) :
    SourceFlagTrue A f S := by
  obtain ⟨tags, hlen, hgood⟩ := h
  cases tags with
  | nil => simp at hlen
  | cons i tail =>
      cases tail with
      | nil => simp at hlen
      | cons j rest =>
          let witness := acUpperFlagGroundWitness A f hf selected i j rest
          have hroot := joinGroundAtoms_root f (A.signature.ac_binary f hf)
            (selected i).groundAtom (selected j).groundAtom
            (rest.map fun tag => (selected tag).groundAtom)
          cases hterm : witness with
          | node g args =>
              have hg : g = f := by
                have hroot' : groundRoot witness = f := by
                  simpa [witness, acUpperFlagGroundWitness] using hroot
                rw [hterm] at hroot'
                exact hroot'
              subst g
              refine ⟨args, ?_⟩
              intro q hout
              exact acUpperFlagGroundWitness_output_subset A f hf selected S
                i j rest hgood q (by simpa [witness, hterm] using hout)

#print axioms acUpperFlagGroundWitness_output_subset
#print axioms ACFlagTestProp.sound
#print axioms ACFlagTestProp_iff_X_counterexample

#print axioms profilePetriReach_lift_to_occurrences
#print axioms acMultisetReach_map
#print axioms exactProfileReach_implies_upperReach

end RTA101
