import RTA101.ACFiniteTest

/-! Every pure-tag marking has an exact finite occurrence-list presentation.
The state coordinates are checked separately, and the tag list is built by
replicating each finite tag index by its marking coordinate. -/

namespace RTA101

def tagOccurrenceList {a q : Nat} (m : Marking (a + q)) : List (Fin a) :=
  (List.finRange a).flatMap
    (fun i => List.replicate (m (tagPlace i)) i)

private theorem list_sum_ite_eq_count_mul {a : Nat}
    (ys : List (Fin a)) (i : Fin a) (n : Nat) :
    (ys.map (fun j => if j = i then n else 0)).sum = ys.count i * n := by
  induction ys with
  | nil => simp
  | cons j ys ih =>
      by_cases h : j = i
      · subst j
        simpa [ih, Nat.add_mul] using (Nat.add_comm n (ys.count i * n))
      · simp [h, ih, List.count_cons, Nat.add_mul]

theorem tagOccurrenceList_count {a q : Nat}
    (m : Marking (a + q)) (i : Fin a) :
    (tagOccurrenceList m).count i = m (tagPlace i) := by
  simp only [tagOccurrenceList, List.count_flatMap]
  change ((List.finRange a).map
    (fun j => (List.replicate (m (tagPlace j)) j).count i)).sum = _
  simp_rw [List.count_replicate]
  simp only [beq_iff_eq]
  simp_rw [show ∀ j : Fin a,
    (if j = i then m (tagPlace j) else 0) =
      (if j = i then m (tagPlace i) else 0) from by
      intro j
      by_cases h : j = i
      · subst j; rfl
      · simp [h]]
  rw [list_sum_ite_eq_count_mul, List.count_finRange]
  simp

theorem pure_tag_marking_eq_occurrence_list {a q : Nat}
    (m : Marking (a + q))
    (hstate : ∀ j : Fin q, m (statePlace (a := a) j) = 0) :
    m = tagListMarking (tagOccurrenceList m) := by
  funext p
  let e : Fin a ⊕ Fin q ≃ Fin (a + q) := finSumFinEquiv
  obtain ⟨z, rfl⟩ := e.surjective p
  cases z with
  | inl i =>
      change m (tagPlace i) =
        tagListMarking (tagOccurrenceList m) (tagPlace i)
      rw [tagListMarking_tag_count]
      exact (tagOccurrenceList_count m i).symm
  | inr j =>
      change m (statePlace j) =
        tagListMarking (tagOccurrenceList m) (statePlace j)
      rw [hstate j, tagListMarking_state_zero]

theorem pureTagsAtLeastTwo_implies_tagOnlyAtLeastTwo {a q : Nat}
    {m : Marking (a + q)} (h : PureTagsAtLeastTwo m) :
    TagOnlyAtLeastTwo m := by
  let xs := tagOccurrenceList m
  have hm : m = tagListMarking xs :=
    pure_tag_marking_eq_occurrence_list m h.1
  refine ⟨xs, ?_, hm⟩
  have hmass : 2 ≤ tagMass (tagListMarking (q := q) xs) := by
    rw [← hm]
    exact h.2
  simpa only [tagListMarking_tagMass] using hmass

theorem pureTagsAtLeastTwo_iff_tagOnlyAtLeastTwo {a q : Nat}
    (m : Marking (a + q)) :
    PureTagsAtLeastTwo m ↔ TagOnlyAtLeastTwo m :=
  ⟨pureTagsAtLeastTwo_implies_tagOnlyAtLeastTwo,
    tagOnlyAtLeastTwo_implies_pureTagsAtLeastTwo⟩

#print axioms pureTagsAtLeastTwo_iff_tagOnlyAtLeastTwo

end RTA101
