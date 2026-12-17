import RTA101.ACSemilinearTags

/-! Coordinate consequences of the tag-occurrence presentation used by the AC-root test. -/

namespace RTA101

def tagMass {a q : Nat} (m : Marking (a + q)) : Nat :=
  ∑ i : Fin a, m (tagPlace (q := q) i)

def PureTagsAtLeastTwo {a q : Nat} (m : Marking (a + q)) : Prop :=
  (∀ j : Fin q, m (statePlace (a := a) j) = 0) ∧ 2 ≤ tagMass m

theorem tagListMarking_tag_count {a q : Nat}
    (xs : List (Fin a)) (i : Fin a) :
    tagListMarking (q := q) xs (tagPlace i) = xs.count i := by
  induction xs with
  | nil => simp [tagListMarking_nil]
  | cons j xs ih =>
      rw [tagListMarking_cons]
      simp [unitMarking, Pi.add_apply, ih, List.count_cons,
        Fin.castAdd_inj]
      by_cases h : i = j
      · subst j
        simp [Nat.add_comm]
      · have h' : tagPlace (q := q) i ≠ tagPlace j :=
          fun heq => h (by simpa [tagPlace] using heq)
        have hji : j ≠ i := Ne.symm h
        simp [h, h', hji, Nat.add_comm]

theorem tagListMarking_state_zero {a q : Nat}
    (xs : List (Fin a)) (j : Fin q) :
    tagListMarking (q := q) xs (statePlace j) = 0 := by
  change countMarking (↑(xs.map (Sum.inl : Fin a → Fin a ⊕ Fin q)) : Multiset (Fin a ⊕ Fin q))
    (tokenPlace (Sum.inr j)) = 0
  rw [countMarking_count]
  simp

theorem tagMass_unit {a q : Nat} (i : Fin a) :
    tagMass (unitMarking (tagPlace (q := q) i)) = 1 := by
  simp [tagMass, unitMarking, tagPlace]

theorem tagMass_add {a q : Nat} (m n : Marking (a + q)) :
    tagMass (m + n) = tagMass m + tagMass n := by
  simp [tagMass, Finset.sum_add_distrib, Pi.add_apply]

theorem tagListMarking_tagMass {a q : Nat} (xs : List (Fin a)) :
    tagMass (tagListMarking (q := q) xs) = xs.length := by
  induction xs with
  | nil => simp [tagListMarking_nil, tagMass]
  | cons i xs ih =>
      rw [tagListMarking_cons, tagMass_add, tagMass_unit, ih]
      exact Nat.add_comm _ _

theorem tagOnlyAtLeastTwo_implies_pureTagsAtLeastTwo {a q : Nat}
    {m : Marking (a + q)} (h : TagOnlyAtLeastTwo m) :
    PureTagsAtLeastTwo m := by
  obtain ⟨xs, hlen, rfl⟩ := h
  refine ⟨tagListMarking_state_zero xs, ?_⟩
  simpa only [tagListMarking_tagMass] using hlen

#print axioms tagOnlyAtLeastTwo_implies_pureTagsAtLeastTwo

end RTA101
