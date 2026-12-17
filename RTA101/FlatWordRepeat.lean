import RTA101.FlatWordArithmetic

/-!
Arithmetic for repeating a fixed transition word.  The quantified repetition
count is a variable, while the displacement list is fixed.  Thus the conditions
below are linear integer inequalities in the initial marking and count.
-/

namespace RTA101

def SafeInt (x : Int) : List Int → Prop
  | [] => 0 ≤ x
  | a :: w => 0 ≤ x ∧ SafeInt (x + a) w

theorem safeInt_start_nonneg (x : Int) (w : List Int)
    (h : SafeInt x w) : 0 ≤ x := by
  cases w with
  | nil => simpa [SafeInt] using h
  | cons a w => exact h.1

theorem safeInt_end_nonneg (x : Int) (w : List Int)
    (h : SafeInt x w) : 0 ≤ x + w.sum := by
  induction w generalizing x with
  | nil => simpa [SafeInt] using h
  | cons a w ih =>
      have ht := ih (x + a) h.2
      simp only [List.sum_cons]
      omega

theorem safeInt_iff_offsets (x : Int) (w : List Int) :
    SafeInt x w ↔ ∀ p ∈ wordOffsets w, 0 ≤ x + p := by
  induction w generalizing x with
  | nil =>
      simp [SafeInt, wordOffsets]
  | cons a w ih =>
      simp only [SafeInt, wordOffsets, List.mem_cons, List.mem_map]
      constructor
      · rintro ⟨hx, hs⟩ p (rfl | ⟨q, hq, rfl⟩)
        · simpa using hx
        · have h := (ih (x + a)).mp hs q hq
          omega
      · intro hs
        constructor
        · have h := hs 0 (Or.inl rfl)
          simpa using h
        · apply (ih (x + a)).mpr
          intro q hq
          have h := hs (a + q) (Or.inr ⟨q, hq, rfl⟩)
          omega

theorem safeInt_append (x : Int) (u v : List Int) :
    SafeInt x (u ++ v) ↔ SafeInt x u ∧ SafeInt (x + u.sum) v := by
  induction u generalizing x with
  | nil =>
      simp only [List.nil_append, List.sum_nil, add_zero]
      exact ⟨fun h => ⟨safeInt_start_nonneg x v h, h⟩, fun h => h.2⟩
  | cons a u ih =>
      simp only [List.cons_append, SafeInt, List.sum_cons]
      rw [ih (x + a)]
      constructor
      · rintro ⟨hx, hu, hv⟩
        exact ⟨⟨hx, hu⟩, by convert hv using 1 <;> ring⟩
      · rintro ⟨⟨hx, hu⟩, hv⟩
        exact ⟨hx, hu, by convert hv using 1 <;> ring⟩

def repeatWord (w : List Int) : Nat → List Int
  | 0 => []
  | k + 1 => w ++ repeatWord w k

theorem repeatWord_sum (w : List Int) (k : Nat) :
    (repeatWord w k).sum = (k : Int) * w.sum := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih =>
      simp only [repeatWord, List.sum_append, ih, Nat.cast_add, Nat.cast_one]
      ring

theorem safeInt_repeat_iff (x : Int) (w : List Int) (k : Nat) :
    SafeInt x (repeatWord w k) ↔
      0 ≤ x ∧ ∀ j : Nat, j < k → SafeInt (x + (j : Int) * w.sum) w := by
  induction k generalizing x with
  | zero => simp [repeatWord, SafeInt]
  | succ k ih =>
      rw [repeatWord, safeInt_append, ih]
      constructor
      · rintro ⟨hw, hx, hs⟩
        refine ⟨safeInt_start_nonneg x w hw, ?_⟩
        intro j hj
        by_cases j0 : j = 0
        · subst j
          simpa using hw
        · have hlt : j - 1 < k := by omega
          have h := hs (j - 1) hlt
          have heq : x + w.sum + ((j - 1 : Nat) : Int) * w.sum =
              x + (j : Int) * w.sum := by
            rw [show j = (j - 1) + 1 by omega]
            push_cast
            ring
          simpa only [heq] using h
      · rintro ⟨hx, hs⟩
        have hw : SafeInt x w := by
          have h := hs 0 (by omega)
          simpa using h
        refine ⟨hw, ?_⟩
        constructor
        · exact safeInt_end_nonneg x w hw
        · intro j hj
          have h := hs (j + 1) (by omega)
          have heq : x + w.sum + (j : Int) * w.sum =
              x + ((j + 1 : Nat) : Int) * w.sum := by
            push_cast
            ring
          simpa only [heq] using h

def repeatActions {k : Nat} (w : List (SplitAction k)) : Nat → List (SplitAction k)
  | 0 => []
  | n + 1 => w ++ repeatActions w n

theorem repeatActions_eq_flatten_replicate {k : Nat}
    (w : List (SplitAction k)) (count : Nat) :
    repeatActions w count = (List.replicate count w).flatten := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp [repeatActions, ih, List.replicate_succ]

theorem wordCoordinateDeltas_repeatActions {d k : Nat}
    (rules : Fin k → PetriRule d) (w : List (SplitAction k))
    (n : Nat) (z : VPlace d k) :
    wordCoordinateDeltas rules (repeatActions w n) z =
      repeatWord (wordCoordinateDeltas rules w z) n := by
  induction n with
  | zero => simp [repeatActions, repeatWord, wordCoordinateDeltas]
  | succ n ih =>
      simp only [repeatActions, repeatWord, wordCoordinateDeltas,
        List.map_append]
      exact congrArg (fun t => wordCoordinateDeltas rules w z ++ t) ih

theorem fixedWordRun_repeat_iff_coordinate_linear {d k : Nat}
    (rules : Fin k → PetriRule d) (w : List (SplitAction k))
    (count : Nat) (m n : VMarking d k) :
    FixedWordRun rules (repeatActions w count) m n ↔
      ∀ z : VPlace d k,
        (∀ j : Nat, j < count →
          ∀ p ∈ wordOffsets (wordCoordinateDeltas rules w z),
            0 ≤ (m z : Int) + (j : Int) *
              (wordCoordinateDeltas rules w z).sum + p) ∧
        (n z : Int) = (m z : Int) + (count : Int) *
          (wordCoordinateDeltas rules w z).sum := by
  rw [fixedWordRun_iff_coordinate_arithmetic]
  constructor
  · intro h z
    obtain ⟨hs, he⟩ := h z
    rw [wordCoordinateDeltas_repeatActions] at hs he
    have hr := (safeInt_repeat_iff _ _ _).mp
      ((safeInt_iff_offsets _ _).mpr hs)
    constructor
    · intro j hj p hp
      exact (safeInt_iff_offsets _ _).mp (hr.2 j hj) p hp
    · rw [repeatWord_sum] at he
      exact he
  · intro h z
    obtain ⟨hs, he⟩ := h z
    rw [wordCoordinateDeltas_repeatActions]
    constructor
    · apply (safeInt_iff_offsets _ _).mp
      apply (safeInt_repeat_iff _ _ _).mpr
      constructor
      · exact Int.natCast_nonneg _
      · intro j hj
        apply (safeInt_iff_offsets _ _).mpr
        exact hs j hj
    · rw [repeatWord_sum]
      exact he

theorem repeatedWordRun_iff_coordinate_linear {d k : Nat}
    (rules : Fin k → PetriRule d) (w : List (SplitAction k))
    (count : Nat) (m n : VMarking d k) :
    RepeatedWordRun rules w count m n ↔
      ∀ z : VPlace d k,
        (∀ j : Nat, j < count →
          ∀ p ∈ wordOffsets (wordCoordinateDeltas rules w z),
            0 ≤ (m z : Int) + (j : Int) *
              (wordCoordinateDeltas rules w z).sum + p) ∧
        (n z : Int) = (m z : Int) + (count : Int) *
          (wordCoordinateDeltas rules w z).sum := by
  rw [RepeatedWordRun, ← repeatActions_eq_flatten_replicate]
  exact fixedWordRun_repeat_iff_coordinate_linear rules w count m n

#print axioms safeInt_iff_offsets
#print axioms safeInt_append
#print axioms repeatWord_sum
#print axioms safeInt_repeat_iff
#print axioms wordCoordinateDeltas_repeatActions
#print axioms fixedWordRun_repeat_iff_coordinate_linear
#print axioms repeatActions_eq_flatten_replicate
#print axioms repeatedWordRun_iff_coordinate_linear

end RTA101
