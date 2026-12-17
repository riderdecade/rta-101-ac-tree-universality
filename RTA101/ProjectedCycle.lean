import RTA101.BoundedCycleDecomp
import RTA101.TransformerDirections

/-!
Integral cycle effects for the bounded-coordinate graph (ordinary VAS case of
Guttenberg, ICALP 2024, Appendix A.1, Definition 45). A cycle has a visited
base vertex. The postmarkings in the labels initially specify only bounded
projections. All integer displacements are computed from the literal actions.
-/

namespace RTA101

def ProjectedCycleStep {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (u v : VMarking d k) : Prop :=
  ∃ q ∈ IntermediateSet rules anchor P, ∃ tr : List (RunLabel d k),
    BoundedGraphWalk rules anchor P (boundedProject rules anchor P q)
      (tr.map (fun label => (label.1, boundedProject rules anchor P label.2)))
      (boundedProject rules anchor P q) ∧
    ∀ z, (v z : Int) = (u z : Int) + actualTraceNetEffect rules tr z

/-- A single scheme for an entire integral ray. The base belongs to the
original subrelation P, even when the pumped pairs only belong to the ambient
transformer. -/
def FlatRayFrom {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (u v : VMarking d k) : Prop :=
  ∃ x y : VMarking d k, (x, y) ∈ P ∧
    ∃ scheme : List (List (SplitAction k)), ∀ n : Nat,
      FlatSchemeRun rules scheme (anchor + x + n • u) (anchor + y + n • v)

end RTA101
