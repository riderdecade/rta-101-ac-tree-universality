import RTA101.ClusterDecodeAC

/-! Decode abstract AC-root rules into the original finite source automaton. -/

namespace RTA101

def sourceACRules (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true) :
    ACRules (NonFNodeTerm A.stateCount f) (Fin A.stateCount) where
  atomOut := fun atom q =>
    Reach (StepModuloAC A) atom.val (.state q)
  epsilon := fun q p =>
    ∃ i : Fin A.ruleCount, (A.rules i).applies (.state q) (.state p)
  contract := fun q s out =>
    ∃ i : Fin A.ruleCount,
      (A.rules i).applies
        (binaryNode f (A.signature.ac_binary f hf) (.state q) (.state s))
        (.state out)
  relabel := fun q s p t =>
    ∃ i : Fin A.ruleCount,
      (A.rules i).applies
        (binaryNode f (A.signature.ac_binary f hf) (.state q) (.state s))
        (binaryNode f (A.signature.ac_binary f hf) (.state p) (.state t))

theorem source_step_of_rule (A : SourceAutomaton)
    {x y : MixedTerm A.signature A.stateCount}
    (h : ∃ i : Fin A.ruleCount, (A.rules i).applies x y) :
    StepModuloAC A x y := by
  obtain ⟨i, hi⟩ := h
  exact ⟨x, y, .refl _, .root i hi, .refl _⟩

theorem sourceReach_binary_left (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {x y : MixedTerm A.signature A.stateCount}
    (z : MixedTerm A.signature A.stateCount)
    (h : Reach (StepModuloAC A) x y) :
    Reach (StepModuloAC A)
      (binaryNode f (A.signature.ac_binary f hf) x z)
      (binaryNode f (A.signature.ac_binary f hf) y z) := by
  let hbin := A.signature.ac_binary f hf
  let i : Fin (A.signature.arity f) := ⟨0, by omega⟩
  let args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount :=
    fun j => if j.val = 0 then x else z
  have hi : args i = x := by simp [args, i]
  have hctx := SourceOut.context_lift A f args i y (by simpa [hi] using h)
  have hargs : Function.update args i y =
      (fun j => if j.val = 0 then y else z) := by
    funext j
    by_cases hj : j.val = 0
    · have hji : j = i := Fin.ext hj
      subst j
      simp [args, i]
    · have hji : j ≠ i := by
        intro heq
        subst j
        exact hj rfl
      simp [Function.update, args, hj, hji]
  simpa [binaryNode, args, hargs] using hctx

theorem sourceReach_binary_right (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (x : MixedTerm A.signature A.stateCount)
    {y z : MixedTerm A.signature A.stateCount}
    (h : Reach (StepModuloAC A) y z) :
    Reach (StepModuloAC A)
      (binaryNode f (A.signature.ac_binary f hf) x y)
      (binaryNode f (A.signature.ac_binary f hf) x z) := by
  let hbin := A.signature.ac_binary f hf
  let i : Fin (A.signature.arity f) := ⟨1, by omega⟩
  let args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount :=
    fun j => if j.val = 0 then x else y
  have hi : args i = y := by simp [args, i]
  have hctx := SourceOut.context_lift A f args i z (by simpa [hi] using h)
  have hargs : Function.update args i z =
      (fun j => if j.val = 0 then x else z) := by
    funext j
    by_cases hj : j.val = 0
    · have hji : j ≠ i := by
        intro heq
        have hv := congrArg Fin.val heq
        simp [i] at hv
        omega
      simp [Function.update, args, hj, hji]
    · have hjone : j.val = 1 := by
        have hjlt : j.val < 2 := by simpa [hbin] using j.isLt
        omega
      have hji : j = i := Fin.ext hjone
      subst j
      simp [args, i]
  simpa [binaryNode, args, hargs] using hctx

theorem decodeCluster_rootStep_reachable (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {x y : ACTree (ClusterToken A.stateCount f)}
    (h : ACRootStep (sourceACRules A f hf) x y) :
    Reach (StepModuloAC A)
      (decodeCluster f (A.signature.ac_binary f hf) x)
      (decodeCluster f (A.signature.ac_binary f hf) y) := by
  induction h with
  | atom atom q h => exact h
  | epsilon q p h => exact Reach.single (source_step_of_rule A h)
  | contract q s out h => exact Reach.single (source_step_of_rule A h)
  | relabel q s p t h => exact Reach.single (source_step_of_rule A h)
  | left c h ih =>
      exact sourceReach_binary_left A f hf _ ih
  | right a h ih =>
      exact sourceReach_binary_right A f hf _ ih

def SourceEvent (A : SourceAutomaton)
    (x y : MixedTerm A.signature A.stateCount) : Prop :=
  SourceAC x y ∨ StepModuloAC A x y

private theorem sourceStepReach_to_eventReach (A : SourceAutomaton)
    {x y : MixedTerm A.signature A.stateCount}
    (h : Reach (StepModuloAC A) x y) :
    Reach (SourceEvent A) x y := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih => exact .tail ih (Or.inr hstep)

theorem decodeCluster_moduloRootStep_reachable (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {x y : ACTree (ClusterToken A.stateCount f)}
    (h : ModuloACRootStep (sourceACRules A f hf) x y) :
    Reach (SourceEvent A)
      (decodeCluster f (A.signature.ac_binary f hf) x)
      (decodeCluster f (A.signature.ac_binary f hf) y) := by
  obtain ⟨a, b, hxa, hab, hby⟩ := h
  have h₁ : Reach (SourceEvent A)
      (decodeCluster f (A.signature.ac_binary f hf) x)
      (decodeCluster f (A.signature.ac_binary f hf) a) :=
    Reach.single (Or.inl (decodeCluster_ACEquiv f hf hxa))
  have h₂ := sourceStepReach_to_eventReach A
    (decodeCluster_rootStep_reachable A f hf hab)
  have h₃ : Reach (SourceEvent A)
      (decodeCluster f (A.signature.ac_binary f hf) b)
      (decodeCluster f (A.signature.ac_binary f hf) y) :=
    Reach.single (Or.inl (decodeCluster_ACEquiv f hf hby))
  exact Reach.trans h₁ (Reach.trans h₂ h₃)

def AbstractRootEvent {Atom State : Type}
    (r : ACRules Atom State)
    (x y : ACRootTree Atom State) : Prop :=
  ACEquiv x y ∨ ModuloACRootStep r x y

theorem decodeCluster_rootReach_reachable (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {x y : ACTree (ClusterToken A.stateCount f)}
    (h : Reach (AbstractRootEvent (sourceACRules A f hf)) x y) :
    Reach (SourceEvent A)
      (decodeCluster f (A.signature.ac_binary f hf) x)
      (decodeCluster f (A.signature.ac_binary f hf) y) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      rcases hstep with hac | hroot
      · exact .tail ih (Or.inl (decodeCluster_ACEquiv f hf hac))
      · exact Reach.trans ih (decodeCluster_moduloRootStep_reachable A f hf hroot)

#print axioms decodeCluster_rootStep_reachable
#print axioms decodeCluster_rootReach_reachable

end RTA101
