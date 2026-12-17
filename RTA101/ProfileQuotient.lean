import RTA101.SourceRootRealization

/-!
Exact finite output profiles for actual opaque atoms. This is a proof-only
quotient: it does not use classical decidability to implement the algorithm.
Occurrences remain separate leaves even when their profile codes coincide.
-/

namespace RTA101

abbrev ProfileCount (q : Nat) := Fintype.card (Finset (Fin q))

noncomputable def profileEquiv (q : Nat) :
    Finset (Fin q) ≃ Fin (ProfileCount q) :=
  Fintype.equivFin _

noncomputable def outputProfile (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atom : NonFNodeTerm A.stateCount f) : Finset (Fin A.stateCount) := by
  classical
  exact Finset.univ.filter (fun q =>
    Reach (StepModuloAC A) atom.val (.state q))

theorem mem_outputProfile (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atom : NonFNodeTerm A.stateCount f) (q : Fin A.stateCount) :
    q ∈ outputProfile A f atom ↔
      Reach (StepModuloAC A) atom.val (.state q) := by
  classical
  simp [outputProfile]

noncomputable def profileTag (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (atom : NonFNodeTerm A.stateCount f) : Fin (ProfileCount A.stateCount) :=
  profileEquiv A.stateCount (outputProfile A f atom)

noncomputable def profileToken (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :
    ClusterToken A.stateCount f →
      (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
  | .inl atom => .inl (profileTag A f atom)
  | .inr q => .inr q

noncomputable def profileTree (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) :
    ACTree (ClusterToken A.stateCount f) →
      ACTree (Fin (ProfileCount A.stateCount) ⊕ Fin A.stateCount)
  | .leaf z => .leaf (profileToken A f z)
  | .node l r => .node (profileTree A f l) (profileTree A f r)

theorem profileTree_flatten (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (t : ACTree (ClusterToken A.stateCount f)) :
    (profileTree A f t).flatten = t.flatten.map (profileToken A f) := by
  induction t with
  | leaf z => simp [profileTree, ACTree.flatten]
  | node l r ihl ihr =>
      simp [profileTree, ACTree.flatten, ihl, ihr, Multiset.map_add]

def finiteProfileRules (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true) :
    ACRules (Fin (ProfileCount A.stateCount)) (Fin A.stateCount) :=
  { atomOut := fun tag q =>
      q ∈ (profileEquiv A.stateCount).symm tag
    epsilon := (sourceACRules A f hf).epsilon
    contract := (sourceACRules A f hf).contract
    relabel := (sourceACRules A f hf).relabel }

theorem profileTag_out_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (atom : NonFNodeTerm A.stateCount f) (q : Fin A.stateCount) :
    (finiteProfileRules A f hf).atomOut (profileTag A f atom) q ↔
      (sourceACRules A f hf).atomOut atom q := by
  simp [finiteProfileRules, profileTag, sourceACRules,
    (profileEquiv A.stateCount).symm_apply_apply,
    mem_outputProfile]

theorem profileTree_ACStep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {x y : ACTree (ClusterToken A.stateCount f)}
    (h : ACStep x y) : ACStep (profileTree A f x) (profileTree A f y) := by
  induction h with
  | assoc a b c => exact .assoc _ _ _
  | comm a b => exact .comm _ _
  | left c h ih => exact .left _ ih
  | right a h ih => exact .right _ ih

theorem profileTree_ACEquiv (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {x y : ACTree (ClusterToken A.stateCount f)}
    (h : ACEquiv x y) : ACEquiv (profileTree A f x) (profileTree A f y) := by
  induction h with
  | refl => exact .refl _
  | step h => exact .step (profileTree_ACStep A f h)
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem profileTree_rootStep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {x y : ACTree (ClusterToken A.stateCount f)}
    (h : ACRootStep (sourceACRules A f hf) x y) :
    ACRootStep (finiteProfileRules A f hf)
      (profileTree A f x) (profileTree A f y) := by
  induction h with
  | atom atom q h =>
      exact .atom (profileTag A f atom) q
        ((profileTag_out_iff A f hf atom q).mpr h)
  | epsilon q p h => exact .epsilon q p h
  | contract q s out h => exact .contract q s out h
  | relabel q s p t h => exact .relabel q s p t h
  | left c h ih => exact .left _ ih
  | right a h ih => exact .right _ ih

theorem profileTree_moduloRootStep (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {x y : ACTree (ClusterToken A.stateCount f)}
    (h : ModuloACRootStep (sourceACRules A f hf) x y) :
    ModuloACRootStep (finiteProfileRules A f hf)
      (profileTree A f x) (profileTree A f y) := by
  obtain ⟨a, b, hxa, hab, hby⟩ := h
  exact ⟨_, _, profileTree_ACEquiv A f hxa,
    profileTree_rootStep A f hf hab, profileTree_ACEquiv A f hby⟩

theorem concreteRootReach_to_profilePetriReach (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {x y : ACTree (ClusterToken A.stateCount f)}
    (h : Reach (AbstractRootEvent (sourceACRules A f hf)) x y) :
    Reach (ACPetriStep (finiteProfileRules A f hf))
      (countMarking (profileTree A f x).flatten)
      (countMarking (profileTree A f y).flatten) := by
  have hprof : Reach (ACRootEvent (finiteProfileRules A f hf))
      (profileTree A f x) (profileTree A f y) := by
    induction h with
    | refl => exact .refl _
    | tail hprev hstep ih =>
        rcases hstep with hac | hr
        · exact .tail ih (Or.inl (profileTree_ACEquiv A f hac))
        · exact .tail ih (Or.inr (profileTree_moduloRootStep A f hf hr))
  exact (rootReach_iff_petriReach (finiteProfileRules A f hf)
    (profileTree A f x) (profileTree A f y)).mp hprof

#print axioms concreteRootReach_to_profilePetriReach

end RTA101
