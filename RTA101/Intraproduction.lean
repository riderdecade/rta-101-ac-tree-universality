import RTA101.TransformerPeriodicity

/-!
The ordinary-VAS instance of Guttenberg 2024, Appendix A.1, Lemma 38.
For a periodic subrelation of the literal controlled VAS at a fixed anchor,
`Q` is the set of markings occurring between its selected endpoints, and
`H` consists of displacements taking the anchor into `Q`.  We prove
`Q + H ⊆ Q` and therefore that `H` is periodic.  This is an actual run
closure argument, not a smoothness or finite-cover assumption.
-/

namespace RTA101

def IntermediateSet {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    Set (VMarking d k) :=
  {q | ∃ x y : VMarking d k,
    (x, y) ∈ P ∧
    Reach (DStep rules) (anchor + x) q ∧
    Reach (DStep rules) q (anchor + y)}

def IntraproductionSet {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    Set (VMarking d k) :=
  {h | anchor + h ∈ IntermediateSet rules anchor P}

theorem intermediate_add_intraproduction {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {q h : VMarking d k}
    (hq : q ∈ IntermediateSet rules anchor P)
    (hh : h ∈ IntraproductionSet rules anchor P) :
    q + h ∈ IntermediateSet rules anchor P := by
  obtain ⟨x, y, hxy, hxin, hqout⟩ := hq
  obtain ⟨x', y', hx'y', hx'in, hhout⟩ := hh
  have hfirst : Reach (DStep rules)
      (anchor + (x + x')) (anchor + h + x) := by
    convert reach_add rules hx'in x using 1 <;> abel
  have hsecond : Reach (DStep rules)
      (anchor + h + x) (q + h) := by
    convert reach_add rules hxin h using 1 <;> abel
  have hthird : Reach (DStep rules)
      (q + h) (anchor + y + h) := by
    convert reach_add rules hqout h using 1 <;> abel
  have hfourth : Reach (DStep rules)
      (anchor + y + h) (anchor + (y + y')) := by
    convert reach_add rules hhout y using 1 <;> abel
  exact ⟨x + x', y + y', P.add_mem hxy hx'y',
    Reach.trans hfirst hsecond, Reach.trans hthird hfourth⟩

theorem anchor_mem_intermediate {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    anchor ∈ IntermediateSet rules anchor P := by
  refine ⟨0, 0, ?_, ?_, ?_⟩
  · change (0 : VMarking d k × VMarking d k) ∈ P
    exact P.zero_mem
  · simpa using (show Reach (DStep rules) anchor anchor from Reach.refl _)
  · simpa using (show Reach (DStep rules) anchor anchor from Reach.refl _)

theorem intraproduction_zero {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    (0 : VMarking d k) ∈ IntraproductionSet rules anchor P := by
  simpa [IntraproductionSet] using anchor_mem_intermediate rules anchor P

theorem intraproduction_add {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {h₁ h₂ : VMarking d k}
    (hh₁ : h₁ ∈ IntraproductionSet rules anchor P)
    (hh₂ : h₂ ∈ IntraproductionSet rules anchor P) :
    h₁ + h₂ ∈ IntraproductionSet rules anchor P := by
  have h := intermediate_add_intraproduction rules anchor P hh₁ hh₂
  change anchor + (h₁ + h₂) ∈ IntermediateSet rules anchor P
  simpa only [add_assoc] using h

def intraproductionAddSubmonoid {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    AddSubmonoid (VMarking d k) where
  carrier := IntraproductionSet rules anchor P
  zero_mem' := intraproduction_zero rules anchor P
  add_mem' := by
    intro h₁ h₂ hh₁ hh₂
    exact intraproduction_add rules anchor P hh₁ hh₂

/-- A coordinate is bounded across all intermediate markings of the
selected periodic subrelation. -/
def BoundedIntermediateCoordinate {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (i : VPlace d k) : Prop :=
  ∃ bound : Nat,
    ∀ q ∈ IntermediateSet rules anchor P, q i ≤ bound

/-- A bounded coordinate cannot be increased by an intraproduction.
This is the bounded-coordinate part of the argument following Lemma 38. -/
theorem intraproduction_zero_on_bounded {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (i : VPlace d k) (hbounded : BoundedIntermediateCoordinate rules anchor P i)
    {h : VMarking d k} (hh : h ∈ IntraproductionSet rules anchor P) :
    h i = 0 := by
  by_contra hne
  have hpos : 0 < h i := Nat.pos_of_ne_zero hne
  obtain ⟨bound, hbound⟩ := hbounded
  have hlarge : ∀ n : Nat, ∃ q ∈ IntermediateSet rules anchor P, n ≤ q i := by
    intro n
    induction n with
    | zero =>
        exact ⟨anchor, anchor_mem_intermediate rules anchor P, Nat.zero_le _⟩
    | succ n ih =>
        obtain ⟨q, hq, hqi⟩ := ih
        refine ⟨q + h, intermediate_add_intraproduction rules anchor P hq hh, ?_⟩
        simp only [Pi.add_apply]
        omega
  obtain ⟨q, hq, hqi⟩ := hlarge (bound + 1)
  have hle := hbound q hq
  omega

/-- Every selected run starts and ends with the anchor's values on all
bounded coordinates, as in Guttenberg 2024, Corollary 39. -/
theorem periodic_run_bounded_endpoints {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (i : VPlace d k) (hbounded : BoundedIntermediateCoordinate rules anchor P i)
    {x y : VMarking d k} (hxy : (x, y) ∈ P)
    (hrun : Reach (DStep rules) (anchor + x) (anchor + y)) :
    (anchor + x) i = anchor i ∧ (anchor + y) i = anchor i := by
  have hxQ : anchor + x ∈ IntermediateSet rules anchor P :=
    ⟨x, y, hxy, Reach.refl _, hrun⟩
  have hyQ : anchor + y ∈ IntermediateSet rules anchor P :=
    ⟨x, y, hxy, hrun, Reach.refl _⟩
  have hxZero := intraproduction_zero_on_bounded rules anchor P i hbounded hxQ
  have hyZero := intraproduction_zero_on_bounded rules anchor P i hbounded hyQ
  simp [Pi.add_apply, hxZero, hyZero]

#print axioms intermediate_add_intraproduction
#print axioms intraproduction_add
#print axioms intraproductionAddSubmonoid
#print axioms intraproduction_zero_on_bounded
#print axioms periodic_run_bounded_endpoints

end RTA101
