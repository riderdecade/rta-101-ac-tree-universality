import RTA101.FlatConeRay

/-!
A single skeleton admits a translated uniform scheme for every finite
family of its integral directions. Different directions need not share
the same base point. The base points, offsets and schemes stay inside
the same gap representation throughout.
-/

namespace RTA101

variable {d k : Nat} (rules : Fin k → PetriRule d)

theorem alignedGaps_skip (s : VMarking d k) (tr : List (RunLabel d k)) (W : GapPlan k) :
    AlignedGaps rules s tr W 0 0 := by
  induction tr generalizing s W with
  | nil => exact flatSchemeRun_skip rules _ _
  | cons l tr ih =>
    obtain ⟨a, t⟩ := l
    exact ⟨0, flatSchemeRun_skip rules (W 0) (s + 0), ih t _⟩

theorem alignedGaps_finset {X : Type} (s : VMarking d k) (tr : List (RunLabel d k))
    (F : Finset X) (u v : X → VMarking d k)
    (h : ∀ i ∈ F, ∃ W, AlignedGaps rules s tr W (u i) (v i)) :
    ∃ W, ∀ i ∈ F, AlignedGaps rules s tr W (u i) (v i) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => [], by simp⟩
  | @insert i F _ ih =>
    obtain ⟨W, hw⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨V, hv⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨fun n => W n ++ V n, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa only [add_zero] using alignedGaps_add rules hw (alignedGaps_skip rules s tr V)
    · simpa only [zero_add] using alignedGaps_add rules
        (alignedGaps_skip rules s tr W) (hv j hj)

/-- Apply well-directedness at every gap, retaining one common subsequence.
The intermediate offset at each junction is used by both adjacent gaps. -/
theorem alignedGaps_wellDirected (s : VMarking d k) (tr : List (RunLabel d k))
    (u v : Nat → VMarking d k)
    (h : ∀ i, ∃ W, AlignedGaps rules s tr W (u i) (v i)) :
    ∃ g : Nat ↪o Nat, ∀ i j : Nat, i ≤ j →
      (u (g i) ≤ u (g j) ∧ v (g i) ≤ v (g j)) ∧
      ∃ W : GapPlan k, ∀ n : Nat,
        AlignedGaps rules s tr W
          (u (g i) + n • (u (g j) - u (g i)))
          (v (g i) + n • (v (g j) - v (g i))) := by
  induction tr generalizing s u v with
  | nil =>
    have ok (i : Nat) : TransformerRelation rules s (u i) (v i) := by
      obtain ⟨W, hw⟩ := h i
      exact flatSchemeRun_reach rules hw
    obtain ⟨g, hg⟩ := transformer_wellDirected rules s (fun i => (u i, v i)) ok
    refine ⟨g, fun i j hij => ?_⟩
    obtain ⟨le, ws, hws⟩ := hg i j hij
    exact ⟨le, fun _ => ws, hws⟩
  | cons l tr ih =>
    obtain ⟨a, t⟩ := l
    have split (i : Nat) : ∃ z, TransformerRelation rules s (u i) z ∧
        ∃ W, AlignedGaps rules t tr W z (v i) := by
      obtain ⟨W, hw⟩ := h i
      rw [AlignedGaps] at hw
      obtain ⟨z, head, rest⟩ := hw
      exact ⟨z, flatSchemeRun_reach rules head, _, rest⟩
    choose z head rest using split
    obtain ⟨g, hg⟩ := transformer_wellDirected rules s (fun i => (u i, z i)) head
    obtain ⟨f, hf⟩ := ih t (z ∘ g) (v ∘ g) (fun i => rest (g i))
    refine ⟨f.trans g, fun i j hij => ?_⟩
    obtain ⟨left, ws, hws⟩ := hg (f i) (f j) (f.monotone hij)
    obtain ⟨right, W, hw⟩ := hf i j hij
    refine ⟨⟨left.1, right.2⟩, fun l => Nat.casesOn l ws W, fun n => ?_⟩
    rw [AlignedGaps]
    exact ⟨z (g (f i)) + n • (z (g (f j)) - z (g (f i))), hws n, hw n⟩

variable {M : Type} [AddCommMonoid M]

private theorem line_diff (a v : VMarking d k) (i j : Nat) :
    (a + j • v) - (a + i • v) = (j - i) • v := by
  funext z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.add_sub_add_left, Nat.sub_mul]

/-- One integral direction of a gap monoid admits a translated *unit*
ray in one plan. First pump between two comparable representatives on
the given ray. Then add one of finitely many residue representatives
from that same ray. -/
theorem tracePeriod_direction_flat (s : VMarking d k) (tr : List (RunLabel d k))
    (f : M →+ VMarking d k) (v : M)
    (dir : IsIntegralDirection (tracePeriods rules s tr f) v) :
    ∃ b : M, b ∈ tracePeriods rules s tr f ∧ ∃ W, ∀ n : Nat,
      AlignedGaps rules s tr W 0 (f (b + n • v)) := by
  obtain ⟨a, ha, ray⟩ := dir
  have point (i : Nat) : ∃ W, AlignedGaps rules s tr W 0 (f a + i • f v) := by
    rw [← map_nsmul, ← map_add]
    exact (tracePeriods_iff rules s tr f _).mp (ray i)
  obtain ⟨g, hg⟩ := alignedGaps_wellDirected rules s tr
    (fun _ => 0) (fun i => f a + i • f v) point
  obtain ⟨_, W, hw⟩ := hg 0 1 (Nat.zero_le 1)
  let m := g 1 - g 0
  have hm : 0 < m := Nat.sub_pos_of_lt (g.strictMono Nat.zero_lt_one)
  have pump (n : Nat) : AlignedGaps rules s tr W 0
      (f a + g 0 • f v + n • (m • f v)) := by
    simpa only [tsub_self, smul_zero, add_zero, line_diff, m] using hw n
  obtain ⟨V, hv⟩ := alignedGaps_finset rules s tr (Finset.range m) (fun _ => 0)
    (fun i => f a + i • f v) (fun i _ => point i)
  refine ⟨(a + g 0 • v) + a, (tracePeriods rules s tr f).add_mem (ray _) ha,
    fun i => W i ++ V i, fun n => ?_⟩
  have run := alignedGaps_add rules (pump (n / m))
    (hv (n % m) (Finset.mem_range.mpr (Nat.mod_lt n hm)))
  have eq : n / m * m + n % m = n := Nat.div_add_mod' n m
  have he : (n / m) • (m • f v) + (n % m) • f v = n • f v := by
    rw [smul_smul, ← add_smul, eq]
  rw [zero_add] at run
  simp only [map_add, map_nsmul]
  convert run using 1
  rw [← he]
  abel

/-- Independent directions of the *same* gap monoid can be translated
and realized simultaneously, each with arbitrary multiplicity. -/
theorem tracePeriod_directions_flat (s : VMarking d k) (tr : List (RunLabel d k))
    (f : M →+ VMarking d k) {I : Type} (v : I → M) (S : Finset I)
    (dirs : ∀ i ∈ S, IsIntegralDirection (tracePeriods rules s tr f) (v i)) :
    ∃ b : M, b ∈ tracePeriods rules s tr f ∧ ∃ W, ∀ c : I → Nat,
      AlignedGaps rules s tr W 0 (f (b + ∑ i ∈ S, c i • v i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, (tracePeriods rules s tr f).zero_mem, fun _ => [], fun _ => ?_⟩
    simpa using alignedGaps_zero rules s tr
  | @insert i S hi ih =>
    obtain ⟨a, ha, W, hw⟩ := tracePeriod_direction_flat rules s tr f (v i)
      (dirs i (Finset.mem_insert_self _ _))
    obtain ⟨b, hb, V, hv⟩ := ih (fun j hj => dirs j (Finset.mem_insert_of_mem hj))
    refine ⟨a + b, (tracePeriods rules s tr f).add_mem ha hb,
      fun j => W j ++ V j, fun c => ?_⟩
    rw [Finset.sum_insert hi, add_add_add_comm, map_add]
    simpa only [zero_add] using alignedGaps_add rules (hw (c i)) (hv c)

/-- Linear targets translated within a common skeleton. -/
theorem flatTail_of_traceDirections {s base : VMarking d k}
    {tr : List (RunLabel d k)} (f : M →+ VMarking d k) (a : M)
    (ht : VASRunTrace rules s tr (base + f a))
    {I : Type} (v : I → M) (S : Finset I)
    (dirs : ∀ i ∈ S, IsIntegralDirection (tracePeriods rules s tr f) (v i)) :
    ∃ b : M, ∃ ws, ∀ c : I → Nat,
      FlatSchemeRun rules ws s (base + f (b + ∑ i ∈ S, c i • v i)) := by
  obtain ⟨b, _, W, hw⟩ := tracePeriod_directions_flat rules s tr f v S dirs
  refine ⟨a + b, interleaveGaps tr W, fun c => ?_⟩
  simpa only [map_add, add_assoc, add_zero] using alignedGaps_flat rules ht (hw c)

/-- The literal coordinates of the period matrix. -/
def coefficientMap {r : Nat} (p : Fin r → VMarking d k) :
    (Fin r → Nat) →+ VMarking d k where
  toFun c := ∑ i, c i • p i
  map_zero' := by simp
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]

theorem flatTail_of_coordinateDirections {s base : VMarking d k}
    {r : Nat} (p : Fin r → VMarking d k)
    {tr : List (RunLabel d k)} (a : Fin r → Nat)
    (ht : VASRunTrace rules s tr (base + ∑ i, a i • p i))
    (dirs : ∀ i : Fin r, IsIntegralDirection
      (tracePeriods rules s tr (coefficientMap p)) (Pi.single i 1)) :
    ∃ b : Fin r → Nat, ∃ ws, ∀ c : Fin r → Nat,
      FlatSchemeRun rules ws s (base + ∑ i, (b i + c i) • p i) := by
  obtain ⟨b, ws, run⟩ := flatTail_of_traceDirections rules (base := base)
    (coefficientMap p) a ht (fun i => Pi.single i 1) Finset.univ (fun i _ => dirs i)
  refine ⟨b, ws, fun c => ?_⟩
  have eval : ∑ i, c i • (Pi.single i 1 : Fin r → Nat) = c := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have result := run c
  rw [eval] at result
  exact result

#print axioms alignedGaps_wellDirected
#print axioms tracePeriod_direction_flat
#print axioms tracePeriod_directions_flat
#print axioms flatTail_of_coordinateDirections

end RTA101
