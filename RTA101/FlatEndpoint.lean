import RTA101.FlatSchemeLinear

/-!
For a fixed transition word, every repetition starts on an arithmetic
progression.  Its least value in each coordinate occurs in the first or last
repetition.  The full safety test therefore needs only those endpoints.
-/

namespace RTA101

theorem repetitions_nonneg_iff_endpoints (x s p : Int) (count : Nat) :
    (∀ j : Nat, j < count → 0 ≤ x + (j : Int) * s + p) ↔
      count = 0 ∨
        (0 ≤ x + p ∧ 0 ≤ x + ((count - 1 : Nat) : Int) * s + p) := by
  constructor
  · intro h
    by_cases hzero : count = 0
    · exact Or.inl hzero
    · right
      have hpos : 0 < count := by omega
      have hfirst := h 0 hpos
      have hlast := h (count - 1) (by omega)
      constructor
      · simpa using hfirst
      · exact hlast
  · intro h j hj
    rcases h with hzero | ⟨hfirst, hlast⟩
    · omega
    · have hjle : (j : Int) ≤ ((count - 1 : Nat) : Int) := by omega
      by_cases hs : 0 ≤ s
      · have hprod : 0 ≤ (j : Int) * s := mul_nonneg (Int.natCast_nonneg j) hs
        omega
      · have hprod : ((count - 1 : Nat) : Int) * s ≤ (j : Int) * s :=
          mul_le_mul_of_nonpos_right hjle (le_of_lt (lt_of_not_ge hs))
        omega

def LinearRepeatEndpointBlock {d k : Nat} (rules : Fin k → PetriRule d)
    (w : List (SplitAction k)) (count : Nat)
    (m n : VMarking d k) : Prop :=
  ∀ z : VPlace d k,
    (count = 0 ∨
      ∀ p ∈ wordOffsets (wordCoordinateDeltas rules w z),
        0 ≤ (m z : Int) + p ∧
        0 ≤ (m z : Int) + ((count - 1 : Nat) : Int) *
          (wordCoordinateDeltas rules w z).sum + p) ∧
    (n z : Int) = (m z : Int) + (count : Int) *
      (wordCoordinateDeltas rules w z).sum

theorem linearRepeatBlock_iff_endpoint {d k : Nat}
    (rules : Fin k → PetriRule d) (w : List (SplitAction k))
    (count : Nat) (m n : VMarking d k) :
    LinearRepeatBlock rules w count m n ↔
      LinearRepeatEndpointBlock rules w count m n := by
  constructor
  · intro h z
    obtain ⟨hs, he⟩ := h z
    constructor
    · by_cases hzero : count = 0
      · exact Or.inl hzero
      · right
        intro p hp
        exact (repetitions_nonneg_iff_endpoints
          (m z : Int) (wordCoordinateDeltas rules w z).sum p count).mp
            (fun j hj => hs j hj p hp) |>.resolve_left hzero
    · exact he
  · intro h z
    obtain ⟨hs, he⟩ := h z
    constructor
    · intro j hj p hp
      have hprop : count = 0 ∨
          (0 ≤ (m z : Int) + p ∧
            0 ≤ (m z : Int) + ((count - 1 : Nat) : Int) *
              (wordCoordinateDeltas rules w z).sum + p) := by
        rcases hs with hzero | hsafe
        · exact Or.inl hzero
        · exact Or.inr (hsafe p hp)
      exact ((repetitions_nonneg_iff_endpoints
        (m z : Int) (wordCoordinateDeltas rules w z).sum p count).mpr
          hprop) j hj
    · exact he

theorem repeatedWordRun_iff_endpoint {d k : Nat}
    (rules : Fin k → PetriRule d) (w : List (SplitAction k))
    (count : Nat) (m n : VMarking d k) :
    RepeatedWordRun rules w count m n ↔
      LinearRepeatEndpointBlock rules w count m n := by
  exact (repeatedWordRun_iff_linearRepeatBlock rules w count m n).trans
    (linearRepeatBlock_iff_endpoint rules w count m n)

def EndpointScheme {d k : Nat} (rules : Fin k → PetriRule d) :
    List (List (SplitAction k)) → VMarking d k → VMarking d k → Prop
  | [], m, n => m = n
  | w :: ws, m, n =>
      ∃ count : Nat, ∃ mid : VMarking d k,
        LinearRepeatEndpointBlock rules w count m mid ∧
          EndpointScheme rules ws mid n

theorem linearScheme_iff_endpointScheme {d k : Nat}
    (rules : Fin k → PetriRule d)
    (ws : List (List (SplitAction k))) (m n : VMarking d k) :
    LinearScheme rules ws m n ↔ EndpointScheme rules ws m n := by
  induction ws generalizing m n with
  | nil => rfl
  | cons w ws ih =>
      constructor
      · rintro ⟨count, mid, hblock, htail⟩
        exact ⟨count, mid,
          (linearRepeatBlock_iff_endpoint rules w count m mid).mp hblock,
          (ih mid n).mp htail⟩
      · rintro ⟨count, mid, hblock, htail⟩
        exact ⟨count, mid,
          (linearRepeatBlock_iff_endpoint rules w count m mid).mpr hblock,
          (ih mid n).mpr htail⟩

theorem flatSchemeRun_iff_endpointScheme {d k : Nat}
    (rules : Fin k → PetriRule d)
    (ws : List (List (SplitAction k))) (m n : VMarking d k) :
    FlatSchemeRun rules ws m n ↔ EndpointScheme rules ws m n := by
  exact (flatSchemeRun_iff_linearScheme rules ws m n).trans
    (linearScheme_iff_endpointScheme rules ws m n)

theorem endpointScheme_ready_petriReach {d k : Nat}
    (rules : Fin k → PetriRule d)
    (ws : List (List (SplitAction k))) (m n : Marking d)
    (h : EndpointScheme rules ws (readyVec m) (readyVec n)) :
    Reach (PetriStep rules) m n := by
  exact flatSchemeRun_ready_petriReach rules
    ((flatSchemeRun_iff_endpointScheme rules ws _ _).mpr h)

#print axioms repetitions_nonneg_iff_endpoints
#print axioms linearRepeatBlock_iff_endpoint
#print axioms repeatedWordRun_iff_endpoint
#print axioms linearScheme_iff_endpointScheme
#print axioms flatSchemeRun_iff_endpointScheme
#print axioms endpointScheme_ready_petriReach

end RTA101
