import RTA101.GridCompact

namespace RTA101.Grid
open Filter Topology

variable {α : Type} {r : Nat}

def Small (U : Ultrafilter α) (T : α → ℝ) (y : α → Pt r) : Prop :=
  Tendsto (fun n => (T n)⁻¹ • castPt (y n)) (U : Filter α) (𝓝 0)

def Match (U : Ultrafilter α) (h : α → Pt r) (a : Pt r) (k : Nat) : Prop :=
  ∀ᶠ n in U, ∀ i, Nat.ModEq k (a i) (h n i)

/-- At a fixed position y in the quotient, a finite cone in the fiber
absorbs every negligible correction of the specified congruence class. -/
def Absorbs (U : Ultrafilter α) (T : α → ℝ) (h : α → Pt r)
    (H : Submodule ℝ (Fin r → ℝ)) (a : Pt r) (S : Finset (Pt r)) : Prop :=
  ∀ e : α → Pt r, Small U T e →
    (∀ᶠ n in U, castPt (e n) ∈ H ∧
      liftPt (e n) ∈ AddSubgroup.closure (liftPt '' (S : Set (Pt r)))) →
    ∀ᶠ n in U, Contains (a + e n) S (h n)

def Fiber (U : Ultrafilter α) (T : α → ℝ) (h : α → Pt r)
    (H : Submodule ℝ (Fin r → ℝ)) (R : Pt r → Pt r → Prop)
    (y a : Pt r) (k : Nat) : Prop :=
  castPt a ∈ H ∧ 0 < k ∧
    ∃ S : Finset (Pt r), (∀ d ∈ S, R (y + a) (y + a + d)) ∧
      (∀ u : Pt r, castPt u ∈ H → Match U h u k →
        liftPt u - liftPt a ∈ AddSubgroup.closure (liftPt '' (S : Set (Pt r)))) ∧
      Absorbs U T h H a S

end RTA101.Grid
