import RTA101.GridDensity
import RTA101.GridConductor

/-!
A well quasi-order admits a base point whose permitted differences span
a neighborhood of the limiting direction. The same base also admits a
successor satisfying any one further congruence. We use open sets in the
ambient space restricted to the tube span. If every such region could be
shrunk to avoid all successors of one of its points, nested regions would
produce an infinite bad sequence.
-/

namespace RTA101.Grid
open Filter Topology

variable {r : Nat} {α : Type}

theorem stable_region {X : Type} (R : X → X → Prop) (wqo : WellQuasiOrdered R)
    (large : Set X → Prop) (whole : large Set.univ) :
    ∃ S, large S ∧ ∀ a ∈ S, ∀ B ⊆ S, large B → ∃ b ∈ B, R a b := by
  classical
  by_contra! bad
  let C := {S : Set X // large S}
  have step : ∀ s : C, ∃ a ∈ s.val, ∃ t : C,
      t.val ⊆ s.val ∧ ∀ b ∈ t.val, ¬ R a b := by
    intro s
    obtain ⟨a, ha, T, sub, ht, avoid⟩ := bad s.val s.property
    exact ⟨a, ha, ⟨T, ht⟩, sub, avoid⟩
  choose a mem next sub avoid using step
  let Cn : ℕ → C := Nat.rec ⟨_, whole⟩ fun _ s => next s
  have anti : Antitone fun n => (Cn n).val :=
    antitone_nat_of_succ_le fun n => sub (Cn n)
  obtain ⟨i, j, lt, related⟩ := wqo fun n => a (Cn n)
  exact avoid (Cn i) _ (anti (Nat.succ_le_of_lt lt) (mem (Cn j))) related

/-- A neighborhood of a point in a subspace meets any strictly descending
half-space through the point, provided the form is nonconstant there. -/
private theorem smaller (H : Submodule ℝ (E r)) (O : Set (E r)) (ho : IsOpen O)
    (p : E r) (hp : p ∈ H) (po : p ∈ O) (f : E r →L[ℝ] ℝ)
    (dec : ∃ w ∈ H, f w < 0) :
    ∃ z ∈ H, z ∈ O ∧ f z < f p := by
  obtain ⟨w, hw, neg⟩ := dec
  have cont : Continuous (fun t : ℝ => p + t • w) := by fun_prop
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • w ∈ O := by
    have ct : ContinuousWithinAt (fun t : ℝ => p + t • w) (Set.Ioi (0 : ℝ)) 0 :=
      cont.continuousWithinAt
    exact ct (ho.mem_nhds (by simpa using po))
  obtain ⟨t, ht, ht'⟩ := (near.and self_mem_nhdsWithin).exists
  exact ⟨_, H.add_mem hp (H.smul_mem t hw), ht, by
    rw [map_add, map_smul, smul_eq_mul]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht' neg)⟩

/-- Simultaneous geometric richness and freedom to choose residue classes. -/
theorem rich_anchor (U : Ultrafilter α) (h : α → Pt r)
    (v : E r) (nn : ∀ i, 0 ≤ v i) (ε : ℝ) (hε : 0 < ε) (he : ε < 1)
    (stable : ∀ η : ℝ, 0 < η → η ≤ ε → tubeSpan v η = tubeSpan v ε)
    (hh : ∀ n, castPt (h n) ∈ tubeSpan v ε)
    (R : Pt r → Pt r → Prop) (wqo : WellQuasiOrdered R)
    (y : Pt r) (M : Finset Nat) :
    ∃ a : Pt r, castPt a ∈ tubeSpan v ε ∧ Congruences U h M a ∧
      (∀ f : E r →L[ℝ] ℝ, f v ≤ 0 → (∃ w ∈ tubeSpan v ε, f w < 0) →
        ∃ d : Pt r, castPt d ∈ tubeSpan v ε ∧ R (y+a) (y+a+d) ∧ f (castPt d) < 0) ∧
      (∀ k : Nat, 0 < k → ∃ d : Pt r, castPt d ∈ tubeSpan v ε ∧
        R (y+a) (y+a+d) ∧ Match U h (a+d) k) := by
  classical
  let H := tubeSpan v ε
  have hv : v ∈ H := mem_tubeSpan v ε hε
  let rel := fun a b : Pt r => a ≤ b ∧ R (y + a) (y + b)
  have hwqo : WellQuasiOrdered rel :=
    fun seq => ((wellQuasiOrdered_le (α := Pt r)).prod wqo)
      (fun n => (seq n, y + seq n))
  let cell := fun (O : Set (E r)) (N : ℝ) (L : Finset Nat) =>
    {x : Pt r | castPt x ∈ H ∧ Congruences U h L x ∧
      ∃ t : ℝ, N < t ∧ castPt x - t • v ∈ O}
  let wide := fun S : Set (Pt r) =>
    ∃ (O : Set (E r)) (N : ℝ) (L : Finset Nat), IsOpen O ∧
      (∃ w ∈ H, w ∈ O) ∧ M ⊆ L ∧ cell O N L ⊆ S
  have whole : wide Set.univ := ⟨Set.univ, 0, M, isOpen_univ,
    ⟨0, H.zero_mem, Set.mem_univ _⟩, le_rfl, Set.subset_univ _⟩
  obtain ⟨S, ⟨O, N, L, ho, hit, sub, ins⟩, dense⟩ :=
    stable_region rel hwqo wide whole
  obtain ⟨a, ha, ma, t, ht, haO⟩ :=
    dense_returns U h v nn ε hε he stable hh O ho hit N L
  have ax : a ∈ S := ins ⟨ha, ma, t, ht, haO⟩
  have succs : ∀ V ⊆ O, IsOpen V → (∃ u ∈ H, u ∈ V) →
      ∀ k : Nat, 0 < k → ∃ d : Pt r, castPt d ∈ H ∧ R (y+a) (y+a+d) ∧
        Match U h (a+d) k ∧ ∃ s : ℝ, t < s ∧ castPt (a+d) - s • v ∈ V := by
    intro V vsub vo meet k hk
    have inner : cell V t (insert k L) ⊆ S := by
      rintro b ⟨hb, mb, s, hs, place⟩
      exact ins ⟨hb, (fun m hm => mb m (Finset.mem_insert_of_mem hm)),
        s, ht.trans hs, vsub place⟩
    have w : wide (cell V t (insert k L)) :=
      ⟨V, t, insert k L, vo, meet, sub.trans (Finset.subset_insert _ _), Set.Subset.rfl⟩
    obtain ⟨b, ⟨hb, mb, time⟩, le, good⟩ := dense a ax _ inner w
    obtain ⟨d, rfl⟩ := exists_add_of_le le
    rw [castPt_add] at hb
    have hd : castPt d ∈ H := by
      simpa using H.sub_mem hb ha
    exact ⟨d, hd, by simpa only [add_assoc] using good, mb k (Finset.mem_insert_self _ _) hk, time⟩
  refine ⟨a, ha, fun m hm => ma m (sub hm), ?_, ?_⟩
  · intro f fv dec
    let p := castPt a - t • v
    have hp : p ∈ H := H.sub_mem ha (H.smul_mem _ hv)
    let V := O ∩ {z | f z < f p}
    have openV : IsOpen V := ho.inter (isOpen_lt f.continuous continuous_const)
    obtain ⟨d, hd, rd, _, s, ts, _, lt⟩ := succs V Set.inter_subset_left openV
      (smaller H O ho p hp haO f dec) 1 Nat.one_pos
    refine ⟨d, hd, rd, ?_⟩
    change f (castPt (a+d) - s • v) < f (castPt a - t • v) at lt
    simp only [castPt_add, map_sub, map_add, map_smul, smul_eq_mul] at lt
    linarith [mul_le_mul_of_nonpos_right ts.le fv]
  · intro k hk
    obtain ⟨d, hd, rd, md, _⟩ := succs O Set.Subset.rfl ho hit k hk
    exact ⟨d, hd, rd, md⟩

#print axioms stable_region
#print axioms rich_anchor

end RTA101.Grid
