import RTA101.FlagSemantics

/-!
The final finite Boolean test, conditional only on an exact finite set of
source flags. Later transfer proofs must construct that set computationally.
-/

namespace RTA101

def flaggedUniversalBool (A : SourceAutomaton)
    (flags : Finset (SourceFlag A)) : Bool :=
  decide ((flags.filter fun fb =>
    (fb.2 ∩ A.finalStates).card = 0).card = 0)

theorem flaggedUniversalBool_correct_of_exact (A : SourceAutomaton)
    (flags : Finset (SourceFlag A))
    (hexact : ∀ f B, (f, B) ∈ flags ↔ SourceFlagTrue A f B) :
    flaggedUniversalBool A flags = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t := by
  classical
  simp only [flaggedUniversalBool, decide_eq_true_eq,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    by_contra hnot
    obtain ⟨f, B, htrue, hbad⟩ :=
      (not_universal_iff_bad_sourceFlag A).mp hnot
    exact (h ((hexact f B).2 htrue))
      (Finset.disjoint_iff_inter_eq_empty.mp hbad)
  · intro huni fb hmem hbad
    obtain ⟨f, B⟩ := fb
    have htrue := (hexact f B).1 hmem
    exact ((not_universal_iff_bad_sourceFlag A).mpr
      ⟨f, B, htrue, Finset.disjoint_iff_inter_eq_empty.mpr hbad⟩) huni

#print axioms flaggedUniversalBool
#print axioms flaggedUniversalBool_correct_of_exact

end RTA101
