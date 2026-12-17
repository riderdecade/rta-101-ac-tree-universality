import RTA101.TagMarking

/-!
The AC-root test ranges over pure tag markings with at least two occurrences.
This file exhibits that set as a finite union of linear sets: one base for
each ordered pair of tags, with every tag unit as a period. Repeated tags are
allowed. The lists here encode the coefficients of those finite periods.
-/

namespace RTA101

def tagListMarking {a q : Nat} (xs : List (Fin a)) : Marking (a + q) :=
  countMarking (↑(xs.map (Sum.inl : Fin a → Fin a ⊕ Fin q)))

theorem tagListMarking_nil {a q : Nat} :
    tagListMarking (a := a) (q := q) [] = 0 := by
  funext p
  simp [tagListMarking, countMarking]

theorem tagListMarking_cons {a q : Nat} (i : Fin a) (xs : List (Fin a)) :
    tagListMarking (i :: xs) =
      unitMarking (tagPlace (q := q) i) + tagListMarking xs := by
  change countMarking (({Sum.inl i} : Multiset (Fin a ⊕ Fin q)) +
      (↑(xs.map (Sum.inl : Fin a → Fin a ⊕ Fin q)) : Multiset (Fin a ⊕ Fin q))) =
    unitMarking (tagPlace (q := q) i) +
      countMarking (↑(xs.map (Sum.inl : Fin a → Fin a ⊕ Fin q)) : Multiset (Fin a ⊕ Fin q))
  rw [countMarking_add, countMarking_singleton]
  rfl

def TagOnlyAtLeastTwo {a q : Nat} (m : Marking (a + q)) : Prop :=
  ∃ xs : List (Fin a), 2 ≤ xs.length ∧ m = tagListMarking xs

def TagPairLinearUnion {a q : Nat} (m : Marking (a + q)) : Prop :=
  ∃ i j : Fin a, ∃ rest : List (Fin a),
    m = unitMarking (tagPlace (q := q) i) +
      unitMarking (tagPlace (q := q) j) + tagListMarking rest

theorem tag_only_at_least_two_iff_pair_linear_union {a q : Nat}
    (m : Marking (a + q)) :
    TagOnlyAtLeastTwo m ↔ TagPairLinearUnion m := by
  constructor
  · rintro ⟨xs, hlen, rfl⟩
    cases xs with
    | nil => simp at hlen
    | cons i ys =>
      cases ys with
      | nil => simp at hlen
      | cons j rest =>
        refine ⟨i, j, rest, ?_⟩
        rw [tagListMarking_cons, tagListMarking_cons]
        ac_rfl
  · rintro ⟨i, j, rest, rfl⟩
    refine ⟨i :: j :: rest, by simp, ?_⟩
    rw [tagListMarking_cons, tagListMarking_cons]
    ac_rfl

def totalMass {d : Nat} (m : Marking d) : Nat :=
  ∑ p : Fin d, m p

theorem totalMass_unit {d : Nat} (p : Fin d) :
    totalMass (unitMarking p) = 1 := by
  simp [totalMass, unitMarking]

theorem totalMass_add {d : Nat} (m n : Marking d) :
    totalMass (m + n) = totalMass m + totalMass n := by
  simp [totalMass, Finset.sum_add_distrib, Pi.add_apply]

theorem tagListMarking_totalMass {a q : Nat} (xs : List (Fin a)) :
    totalMass (tagListMarking (q := q) xs) = xs.length := by
  induction xs with
  | nil => simp [tagListMarking_nil, totalMass]
  | cons i xs ih =>
      rw [tagListMarking_cons, totalMass_add, totalMass_unit, ih]
      exact Nat.add_comm _ _

theorem tagOnlyAtLeastTwo_totalMass_ge_two {a q : Nat}
    {m : Marking (a + q)} (h : TagOnlyAtLeastTwo m) :
    2 ≤ totalMass m := by
  obtain ⟨xs, hlen, rfl⟩ := h
  simpa [tagListMarking_totalMass] using hlen

theorem fires_totalMass_le {d : Nat} {r : PetriRule d}
    {m n : Marking d} (hr : totalMass r.output ≤ totalMass r.input)
    (h : Fires r m n) : totalMass n ≤ totalMass m := by
  obtain ⟨rest, rfl, rfl⟩ := h
  simpa only [totalMass_add] using Nat.add_le_add_left hr (totalMass rest)

theorem acPetriStep_totalMass_le {a q : Nat}
    {r : ACRules (Fin a) (Fin q)} {m n : Marking (a + q)}
    (h : ACPetriStep r m n) : totalMass n ≤ totalMass m := by
  cases h with
  | atom i j _ hf =>
      exact fires_totalMass_le (r := atomRule i j)
        (by simp [atomRule, totalMass_unit]) hf
  | epsilon i j _ hf =>
      exact fires_totalMass_le (r := epsilonRule i j)
        (by simp [epsilonRule, totalMass_unit]) hf
  | contract i j out _ hf =>
      exact fires_totalMass_le (r := contractRule i j out)
        (by simp [contractRule, totalMass_add, totalMass_unit]) hf
  | relabel i j out₁ out₂ _ hf =>
      exact fires_totalMass_le (r := relabelRule i j out₁ out₂)
        (by simp [relabelRule, totalMass_add, totalMass_unit]) hf

theorem acPetriReach_totalMass_le {a q : Nat}
    {r : ACRules (Fin a) (Fin q)} {m n : Marking (a + q)}
    (h : Reach (ACPetriStep r) m n) : totalMass n ≤ totalMass m := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih => exact (acPetriStep_totalMass_le hstep).trans ih

def BoundedMarking (d bound : Nat) :=
  {m : Marking d // totalMass m ≤ bound}

instance (d bound : Nat) : Finite (BoundedMarking d bound) := by
  let encode : BoundedMarking d bound → (Fin d → Fin (bound + 1)) :=
    fun x p => ⟨x.1 p, by
      have hp : x.1 p ≤ totalMass x.1 := by
        exact Finset.single_le_sum
          (fun i hi => Nat.zero_le _) (Finset.mem_univ p)
      have hbound := x.2
      omega⟩
  apply Finite.of_injective encode
  intro x y h
  apply Subtype.ext
  funext p
  exact congrArg Fin.val (congrFun h p)

theorem acPetriReach_in_finite_mass_slice {a q : Nat}
    {r : ACRules (Fin a) (Fin q)} {m n : Marking (a + q)}
    (h : Reach (ACPetriStep r) m n) :
    n ∈ {z : Marking (a + q) | totalMass z ≤ totalMass m} := by
  exact acPetriReach_totalMass_le h

#print axioms tag_only_at_least_two_iff_pair_linear_union
#print axioms tagOnlyAtLeastTwo_totalMass_ge_two
#print axioms acPetriReach_totalMass_le
#print axioms acPetriReach_in_finite_mass_slice

end RTA101
