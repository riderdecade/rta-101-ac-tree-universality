import RTA101.PumpCoverage

/-!
The fixed-anchor transformer relation of the literal controlled VAS is
periodic: it contains zero and is closed under addition.  This is the VAS
instance of Guttenberg 2024, Lemma 37, a structural prerequisite in the
Leroux IX.1 flattability proof.  No smoothness, dimension decomposition, or
flattability is asserted here.
-/

namespace RTA101

def TransformerRelation {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor u v : VMarking d k) : Prop :=
  Reach (DStep rules) (anchor + u) (anchor + v)

theorem transformer_zero {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor : VMarking d k) :
    TransformerRelation rules anchor 0 0 := by
  exact Reach.refl _

theorem transformer_add {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor u₁ v₁ u₂ v₂ : VMarking d k)
    (h₁ : TransformerRelation rules anchor u₁ v₁)
    (h₂ : TransformerRelation rules anchor u₂ v₂) :
    TransformerRelation rules anchor (u₁ + u₂) (v₁ + v₂) := by
  have hfirst : Reach (DStep rules)
      (anchor + (u₁ + u₂)) (anchor + (v₁ + u₂)) := by
    convert reach_add rules h₁ u₂ using 1 <;> abel
  have hsecond : Reach (DStep rules)
      (anchor + (v₁ + u₂)) (anchor + (v₁ + v₂)) := by
    convert reach_add rules h₂ v₁ using 1 <;> abel
  exact Reach.trans hfirst hsecond

def transformerAddSubmonoid {d k : Nat} (rules : Fin k → PetriRule d)
    (anchor : VMarking d k) :
    AddSubmonoid (VMarking d k × VMarking d k) where
  carrier := {uv | TransformerRelation rules anchor uv.1 uv.2}
  zero_mem' := by
    exact transformer_zero rules anchor
  add_mem' := by
    intro uv xy huv hxy
    exact transformer_add rules anchor uv.1 uv.2 xy.1 xy.2 huv hxy

theorem transformerAddSubmonoid_mem_iff {d k : Nat}
    (rules : Fin k → PetriRule d)
    (anchor u v : VMarking d k) :
    (u, v) ∈ transformerAddSubmonoid rules anchor ↔
      Reach (DStep rules) (anchor + u) (anchor + v) := Iff.rfl

#print axioms transformer_zero
#print axioms transformer_add
#print axioms transformerAddSubmonoid_mem_iff

end RTA101
