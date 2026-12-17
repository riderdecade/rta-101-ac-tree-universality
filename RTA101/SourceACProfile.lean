import RTA101.SourceRootTrack

/-! Source AC equivalence preserves output profiles of opaque atoms. -/

namespace RTA101

theorem SourceAC.state_rigid {S : SourceSignature} {stateCount : Nat}
    {x y : MixedTerm S stateCount} (h : SourceAC x y) :
    (∀ q, x = .state q → y = .state q) ∧
    (∀ q, y = .state q → x = .state q) := by
  induction h with
  | refl => exact ⟨fun _ h => h, fun _ h => h⟩
  | symm h ih => exact ⟨ih.2, ih.1⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      exact ⟨fun q h => ih₂.1 q (ih₁.1 q h),
        fun q h => ih₁.2 q (ih₂.2 q h)⟩
  | comm =>
      constructor
      · intro q h; cases h
      · intro q h; cases h
  | assoc =>
      constructor
      · intro q h; cases h
      · intro q h; cases h
  | context =>
      constructor
      · intro q h; cases h
      · intro q h; cases h

theorem StepModuloAC.pre_ac (A : SourceAutomaton)
    {x y z : MixedTerm A.signature A.stateCount}
    (hxy : SourceAC x y) (hyz : StepModuloAC A y z) :
    StepModuloAC A x z := by
  obtain ⟨u, v, hyu, huv, hvz⟩ := hyz
  exact ⟨u, v, hxy.trans hyu, huv, hvz⟩

theorem Reach.first_or_refl {α : Type} {R : α → α → Prop}
    {x y : α} (h : Reach R x y) :
    x = y ∨ ∃ z, R x z ∧ Reach R z y := by
  induction h with
  | refl => exact Or.inl rfl
  | tail hprev hstep ih =>
      rcases ih with hxy | ⟨z, hxz, hzy⟩
      · subst x
        exact Or.inr ⟨_, hstep, .refl _⟩
      · exact Or.inr ⟨z, hxz, .tail hzy hstep⟩

theorem sourceReach_pre_ac_to_state (A : SourceAutomaton)
    {x y : MixedTerm A.signature A.stateCount}
    (q : Fin A.stateCount)
    (hxy : SourceAC x y)
    (hyq : Reach (StepModuloAC A) y (.state q)) :
    Reach (StepModuloAC A) x (.state q) := by
  rcases hyq.first_or_refl with hyq | ⟨z, hyz, hzq⟩
  · subst y
    have hx := hxy.state_rigid.2 q rfl
    subst x
    exact .refl _
  · exact Reach.trans (Reach.single (StepModuloAC.pre_ac A hxy hyz)) hzq

theorem sourceOut_ac_iff (A : SourceAutomaton)
    {x y : MixedTerm A.signature A.stateCount}
    (q : Fin A.stateCount) (hxy : SourceAC x y) :
    Reach (StepModuloAC A) x (.state q) ↔
      Reach (StepModuloAC A) y (.state q) := by
  constructor
  · exact sourceReach_pre_ac_to_state A q hxy.symm
  · exact sourceReach_pre_ac_to_state A q hxy

theorem outputProfile_ac_eq (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (x y : NonFNodeTerm A.stateCount f)
    (hxy : SourceAC x.val y.val) :
    outputProfile A f x = outputProfile A f y := by
  classical
  ext q
  rw [mem_outputProfile, mem_outputProfile]
  exact sourceOut_ac_iff A q hxy

theorem profileTag_ac_eq (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (x y : NonFNodeTerm A.stateCount f)
    (hxy : SourceAC x.val y.val) :
    profileTag A f x = profileTag A f y := by
  unfold profileTag
  rw [outputProfile_ac_eq A f x y hxy]

private theorem profileFlatten_nonF_ac (A : SourceAutomaton)
    (f g : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (hgf : g ≠ f)
    (args out : Fin (A.signature.arity g) →
      MixedTerm A.signature A.stateCount)
    (h : SourceAC (.node g args) (.node g out)) :
    (clusterFlatten f hbin (.node g args)).map (profileToken A f) =
      (clusterFlatten f hbin (.node g out)).map (profileToken A f) := by
  rw [clusterFlatten_nonF_node f g hbin hgf args,
    clusterFlatten_nonF_node f g hbin hgf out]
  simp only [Multiset.map_singleton, profileToken]
  congr 1
  exact congrArg Sum.inl (profileTag_ac_eq A f ⟨.node g args, hgf⟩
    ⟨.node g out, hgf⟩ h)

private theorem profileFlatten_f_node (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    (args : Fin (A.signature.arity f) →
      MixedTerm A.signature A.stateCount) :
    (clusterFlatten f hbin (.node f args)).map (profileToken A f) =
      (clusterFlatten f hbin (args (Fin.cast hbin.symm 0))).map (profileToken A f) +
      (clusterFlatten f hbin (args (Fin.cast hbin.symm 1))).map (profileToken A f) := by
  simp [clusterFlatten, Multiset.map_add]

theorem sourceAC_profileFlatten_eq (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    (hbin : A.signature.arity f = 2)
    {x y : MixedTerm A.signature A.stateCount}
    (h : SourceAC x y) :
    (clusterFlatten f hbin x).map (profileToken A f) =
      (clusterFlatten f hbin y).map (profileToken A f) := by
  induction h with
  | refl => rfl
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  | comm g hg a b =>
      by_cases hgf : g = f
      · subst g
        rw [clusterFlatten_f_comm]
      · exact profileFlatten_nonF_ac A f g hbin hgf _ _ (.comm g hg a b)
  | assoc g hg a b c =>
      by_cases hgf : g = f
      · subst g
        rw [clusterFlatten_f_assoc]
      · exact profileFlatten_nonF_ac A f g hbin hgf _ _ (.assoc g hg a b c)
  | context g args i out hchild ih =>
      by_cases hgf : g = f
      · subst g
        rw [profileFlatten_f_node, profileFlatten_f_node]
        have hi : i.val < 2 := by simpa [hbin] using i.isLt
        have hi01 : i.val = 0 ∨ i.val = 1 := by omega
        rcases hi01 with hi0 | hi1
        · have heq : i = Fin.cast hbin.symm 0 := Fin.ext hi0
          subst i
          simpa [Function.update] using congrArg
            (fun m => m + (clusterFlatten f hbin (args (Fin.cast hbin.symm 1))).map
              (profileToken A f)) ih
        · have heq : i = Fin.cast hbin.symm 1 := Fin.ext hi1
          subst i
          simpa [Function.update] using congrArg
            (fun m => (clusterFlatten f hbin (args (Fin.cast hbin.symm 0))).map
              (profileToken A f) + m) ih
      · exact profileFlatten_nonF_ac A f g hbin hgf _ _
          (.context g args i out hchild)

#print axioms sourceOut_ac_iff
#print axioms profileTag_ac_eq
#print axioms sourceAC_profileFlatten_eq

end RTA101
