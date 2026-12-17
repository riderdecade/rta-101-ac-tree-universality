import RTA101.GridAbsorb
import RTA101.GridConeSpan

/-!
Construct one finite family of comparable increments in a fiber. First
take generators of a cone around the limit direction. Their lattice has
finite index in the integral points of the span. One extra increment
then realizes the required residue class modulo that index.
-/

namespace RTA101.Grid
open Filter Topology
variable {r : Nat} {α : Type}

theorem posHull_mono {A B : Finset (Z r)} (sub : A ⊆ B) :
    posHull A ⊆ posHull B := by
  classical
  rintro x ⟨c, hc, rfl⟩
  let b := fun z => if z ∈ A then c z else 0
  refine ⟨b, fun z _ => ?_, ?_⟩
  · by_cases hz : z ∈ A
    · simpa [b, hz] using hc z hz
    · simp [b, hz]
  have eq := Finset.sum_subset (f := fun z => b z • realVec z) sub
    (fun z _ hz => by simp [b, hz])
  rw [← eq]
  exact Finset.sum_congr rfl fun z hz => by simp [b, hz]

theorem fiber_of_rich (U : Ultrafilter α) (T : α → ℝ)
    (large : Tendsto T (U : Filter α) atTop) (h : α → Pt r)
    (H : Submodule ℝ (E r)) (hh : ∀ n, castPt (h n) ∈ H)
    (v : E r) (hv : v ∈ H)
    (lim : Tendsto (fun n => (T n)⁻¹ • castPt (h n)) (U : Filter α) (𝓝 v))
    (R : Pt r → Pt r → Prop) (y a : Pt r) (ha : castPt a ∈ H)
    (rich : ∀ f : E r →L[ℝ] ℝ, f v ≤ 0 → (∃ w ∈ H, f w < 0) →
      ∃ d : Pt r, castPt d ∈ H ∧ R (y + a) (y + a + d) ∧ f (castPt d) < 0)
    (mods : ∀ k : Nat, 0 < k →
      ∃ d : Pt r, castPt d ∈ H ∧ R (y + a) (y + a + d) ∧ Match U h (a + d) k) :
    ∃ k, Fiber U T h H R y a k := by
  let D := {u : Pt r | castPt u ∈ H ∧ R (y + a) (y + a + u)}
  have cast (u : Pt r) : realVec (liftPt u) = castPt u := by
    ext i
    simp [realVec, liftPt, castPt]
  have inside : ∀ z ∈ liftPt '' D, realVec z ∈ H := by
    rintro _ ⟨u, hu, rfl⟩
    rw [cast]
    exact hu.1
  have test : ∀ f : E r →L[ℝ] ℝ, f v ≤ 0 → (∃ w ∈ H, f w < 0) →
      ∃ z ∈ liftPt '' D, f (realVec z) < 0 := by
    intro f hf hw
    obtain ⟨u, hu, comp, neg⟩ := rich f hf hw
    exact ⟨liftPt u, ⟨u, ⟨hu, comp⟩, rfl⟩, by rwa [cast]⟩
  obtain ⟨A, hA, ε, hε, cone⟩ := finite_cone H v hv (liftPt '' D) inside test
  have span := finite_cone_span H v hv A ε hε cone
  obtain ⟨k, kp, idx⟩ := full_span_index A
  obtain ⟨d, hd, good, matchD⟩ := mods k kp
  let pull : Z r → Pt r := fun z i => (z i).toNat
  have restore (u : Pt r) : pull (liftPt u) = u := by
    ext i
    simp [pull, liftPt]
  let S := insert d (A.image pull)
  have valid : ∀ u ∈ S, u ∈ D := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | mem
    · exact ⟨hd, good⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨w, hw, rfl⟩ := hA hz
    rwa [restore]
  have sub : (A : Set (Z r)) ⊆ liftPt '' (S : Set (Pt r)) := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := hA hz
    refine ⟨w, Finset.mem_insert_of_mem ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨liftPt w, hz, restore w⟩
  let L := AddSubgroup.closure (liftPt '' (S : Set (Pt r)))
  have idx' : ∀ z : Z r, realVec z ∈ H → k • z ∈ L :=
    fun z hz => AddSubgroup.closure_mono sub (idx z (span hz))
  have gen : liftPt d ∈ L :=
    AddSubgroup.subset_closure ⟨d, Finset.mem_insert_self _ _, rfl⟩
  have translate (u : Pt r) (hu : castPt u ∈ H)
      (eq : ∀ i, Nat.ModEq k (u i) ((a + d) i)) :
      liftPt u - liftPt a ∈ L := by
    have had : castPt (a + d) ∈ H := by rw [castPt_add]; exact H.add_mem ha hd
    have diff := scaled_member H L k kp idx' u (a + d) hu had eq
    rw [liftPt_add, ← sub_sub] at diff
    simpa only [sub_add_cancel] using L.add_mem diff gen
  unfold Match at matchD
  refine ⟨k, ha, kp, S, fun u hu => (valid u hu).2, ?_, ?_⟩
  · intro u hu matchU
    unfold Match at matchU
    obtain ⟨n, eu, ed⟩ := (matchU.and matchD).exists
    exact translate u hu (fun i => (eu i).trans (ed i).symm)
  · refine absorb U T large h H hh v lim a ha S (fun u hu => (valid u hu).1) ?_ ?_
    · exact matchD.mono fun n hn => translate (h n) (hh n) (fun i => (hn i).symm)
    · have incl : A ⊆ S.image liftPt := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := sub hz
        exact Finset.mem_image_of_mem _ hu
      exact ⟨ε, hε, fun x hx close => posHull_mono incl (cone x hx close)⟩

#print axioms fiber_of_rich

end RTA101.Grid
