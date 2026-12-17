import RTA101.SourceCluster

/-!
An opaque non-f-root subterm cannot acquire f as its root. A source rule at
its root either retains the original signature symbol or collapses to a state;
rules and AC equations strictly inside it retain the root exactly.
-/

namespace RTA101

def rootSymbol {S : SourceSignature} {stateCount : Nat} :
    MixedTerm S stateCount → Option (Fin S.symbolCount)
  | .state _ => none
  | .node f _ => some f

theorem hasRoot_iff_rootSymbol {S : SourceSignature} {stateCount : Nat}
    (f : Fin S.symbolCount) (t : MixedTerm S stateCount) :
    HasRoot f t ↔ rootSymbol t = some f := by
  cases t <;> simp [HasRoot, rootSymbol]

theorem SourceAC.rootSymbol_eq {S : SourceSignature} {stateCount : Nat}
    {x y : MixedTerm S stateCount} (h : SourceAC x y) :
    rootSymbol x = rootSymbol y := by
  induction h with
  | refl => rfl
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  | comm => rfl
  | assoc => rfl
  | context => rfl

theorem SourceRewrite.rootSymbol_eq_or_none (A : SourceAutomaton)
    {x y : MixedTerm A.signature A.stateCount}
    (h : SourceRewrite A x y) :
    rootSymbol y = rootSymbol x ∨ rootSymbol y = none := by
  cases h with
  | root i hroot =>
      cases hr : A.rules i with
      | collapse f input out =>
          simp [SourceRule.applies, hr] at hroot
          rcases hroot with ⟨rfl, rfl⟩
          exact Or.inr rfl
      | relabel f input output =>
          simp [SourceRule.applies, hr] at hroot
          rcases hroot with ⟨rfl, rfl⟩
          exact Or.inl rfl
      | epsilon input output =>
          simp [SourceRule.applies, hr] at hroot
          rcases hroot with ⟨rfl, rfl⟩
          exact Or.inl rfl
  | context f args i out hchild => exact Or.inl rfl

theorem StepModuloAC.rootSymbol_eq_or_none (A : SourceAutomaton)
    {x y : MixedTerm A.signature A.stateCount}
    (h : StepModuloAC A x y) :
    rootSymbol y = rootSymbol x ∨ rootSymbol y = none := by
  obtain ⟨u, v, hxu, huv, hvy⟩ := h
  have hxu' := hxu.rootSymbol_eq
  have hvy' := hvy.rootSymbol_eq
  rcases huv.rootSymbol_eq_or_none A with hsame | hnone
  · exact Or.inl (hvy'.symm.trans (hsame.trans hxu'.symm))
  · exact Or.inr (hvy'.symm.trans hnone)

theorem StepModuloAC.nonF_root_preserved (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {x y : MixedTerm A.signature A.stateCount}
    (h : StepModuloAC A x y) (hx : ¬ HasRoot f x) :
    ¬ HasRoot f y := by
  intro hy
  have hyf := (hasRoot_iff_rootSymbol f y).mp hy
  rcases h.rootSymbol_eq_or_none A with hsame | hnone
  · apply hx
    apply (hasRoot_iff_rootSymbol f x).mpr
    exact hsame.symm.trans hyf
  · rw [hnone] at hyf
    contradiction

theorem sourceReach_nonF_root_preserved (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount)
    {x y : MixedTerm A.signature A.stateCount}
    (h : Reach (StepModuloAC A) x y) (hx : ¬ HasRoot f x) :
    ¬ HasRoot f y := by
  induction h with
  | refl => exact hx
  | tail hprev hstep ih => exact hstep.nonF_root_preserved A f ih

#print axioms StepModuloAC.nonF_root_preserved
#print axioms sourceReach_nonF_root_preserved

end RTA101
