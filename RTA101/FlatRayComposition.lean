import RTA101.ProjectedCycle

/-!
Composition of flat rays over one subrelation. The two schemes can be joined
after translating each by one endpoint of the other base pair. The offsets
and the concatenated scheme are independent of the parameter on the ray.
-/

namespace RTA101

variable {d k : Nat}

theorem flatSchemeRun_add (rules : Fin k → PetriRule d)
    {scheme : List (List (SplitAction k))} {a b : VMarking d k}
    (run : FlatSchemeRun rules scheme a b) (offset : VMarking d k) :
    FlatSchemeRun rules scheme (a + offset) (b + offset) := by
  induction run with
  | nil => exact .nil _
  | cons word times hw _ ih =>
      exact .cons word times (fixedWordRun_add rules hw offset) ih

theorem flatSchemeRun_append (rules : Fin k → PetriRule d)
    {first second : List (List (SplitAction k))} {a b c : VMarking d k}
    (left : FlatSchemeRun rules first a b)
    (right : FlatSchemeRun rules second b c) :
    FlatSchemeRun rules (first ++ second) a c := by
  induction left with
  | nil => exact right
  | cons word times hw _ ih => exact .cons word times hw (ih right)

theorem flatRayFrom_refl (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) (u : VMarking d k) :
    FlatRayFrom rules anchor P u u := by
  exact ⟨0, 0, P.zero_mem, [], fun _ => .nil _⟩

theorem flatRayFrom_trans (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) {u v w : VMarking d k}
    (left : FlatRayFrom rules anchor P u v)
    (right : FlatRayFrom rules anchor P v w) :
    FlatRayFrom rules anchor P u w := by
  obtain ⟨x, y, hxy, first, run₁⟩ := left
  obtain ⟨z, t, hzt, second, run₂⟩ := right
  refine ⟨x + z, y + t, P.add_mem hxy hzt, first ++ second, ?_⟩
  intro n
  apply flatSchemeRun_append rules (b := anchor + (y + z) + n • v)
  · simpa only [add_assoc, add_left_comm, add_comm] using
      flatSchemeRun_add rules (run₁ n) z
  · simpa only [add_assoc, add_left_comm, add_comm] using
      flatSchemeRun_add rules (run₂ n) y

theorem projectedCyclePath_flatRay (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (one : ∀ {u v}, ProjectedCycleStep rules anchor P u v →
      FlatRayFrom rules anchor P u v)
    {u v : VMarking d k} (path : Reach (ProjectedCycleStep rules anchor P) u v) :
    FlatRayFrom rules anchor P u v := by
  induction path with
  | refl => exact flatRayFrom_refl rules anchor P _
  | tail _ step ih => exact flatRayFrom_trans rules anchor P ih (one step)

#print axioms flatSchemeRun_add
#print axioms flatSchemeRun_append
#print axioms flatRayFrom_refl
#print axioms flatRayFrom_trans
#print axioms projectedCyclePath_flatRay

end RTA101
