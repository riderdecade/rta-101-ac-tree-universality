import RTA101.FlatConeTail
import RTA101.TwoSearches

/-! Reduction of the structural VAS statement to a finite cover for
well quasi-orders on coefficient vectors. Each cone in the cover
uses just one skeleton, namely the chosen trace at its base. -/

namespace RTA101

def WQOGridCover : Prop :=
  ∀ (r : Nat) (R : (Fin r → Nat) → (Fin r → Nat) → Prop),
    WellQuasiOrdered R →
    ∃ F : Finset ((Fin r → Nat) × Finset (Fin r → Nat)),
      (∀ p ∈ F, ∀ v ∈ p.2, R p.1 (p.1 + v)) ∧
      ∀ x, ∃ p ∈ F, ∃ y ∈ AddSubmonoid.closure (p.2 : Set (Fin r → Nat)),
        x = p.1 + y

theorem linearSubsetFlat_of_gridCover (cover : WQOGridCover) : LinearSubsetFlat := by
  intro d k r rules s base period reach
  let f := coefficientMap period
  have existsTrace (x : Fin r → Nat) :
      ∃ tr, VASRunTrace rules s tr (base + f x) :=
    reach_has_trace rules (reach x)
  choose tr ht using existsTrace
  let R := fun a b => RunEmbedding s (base + f a) (tr a) s (base + f b) (tr b)
  have hw : WellQuasiOrdered R := fun seq =>
    runCode_wqo d k (fun i => (s, tr (seq i), base + f (seq i)))
  obtain ⟨F, good, covers⟩ := cover r R hw
  let members := fun (p : (Fin r → Nat) × Finset (Fin r → Nat)) (t : VMarking d k) =>
    ∃ y ∈ AddSubmonoid.closure (p.2 : Set (Fin r → Nat)), t = base + f p.1 + f y
  have each : ∀ p ∈ F, ∃ ws, ∀ t, members p t → FlatSchemeRun rules ws s t := by
    intro p hp
    let P := AddSubmonoid.closure (p.2 : Set (Fin r → Nat))
    have fg : P.FG := AddSubmonoid.isAddFG_iff.mpr ⟨p.2, rfl⟩
    have le : P ≤ tracePeriods rules s (tr p.1) f := by
      apply AddSubmonoid.closure_le.mpr
      intro v hv
      exact embedding_mem_tracePeriods rules f p.1 (p.1 + v) v rfl
        (ht _) (ht _) (good p hp v hv)
    obtain ⟨ws, runs⟩ := flatScheme_of_fg_tracePeriods rules (ht p.1) f P le fg
    refine ⟨ws, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact runs x hx
  obtain ⟨ws, all⟩ := flatSchemeRun_finset rules F members s each
  refine ⟨ws, fun x => ?_⟩
  obtain ⟨p, hp, y, hy, eq⟩ := covers x
  change FlatSchemeRun rules ws s (base + f x)
  exact all p hp _ ⟨y, hy, by rw [eq, map_add, add_assoc]⟩

#print axioms linearSubsetFlat_of_gridCover

end RTA101
