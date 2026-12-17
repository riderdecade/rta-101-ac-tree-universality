import RTA101.ACReachDecider
import RTA101.ProfileQuotient

/-! Finite Boolean rule tables for an AC root of the original source automaton. -/

namespace RTA101

instance (q : Nat) : Fintype (Colex (Finset (Fin q))) :=
  Fintype.ofEquiv (Finset (Fin q)) toColex


def SourceAutomaton.epsilonRuleBool (A : SourceAutomaton)
    (q p : Fin A.stateCount) : Bool :=
  (List.finRange A.ruleCount).any fun i =>
    match A.rules i with
    | .epsilon input output => decide (input = q ∧ output = p)
    | _ => false

def SourceAutomaton.contractRuleBool (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (q s out : Fin A.stateCount) : Bool :=
  (List.finRange A.ruleCount).any fun i =>
    match A.rules i with
    | .collapse g input output =>
        if h : g = f then
          let hg : A.signature.arity g = 2 := h ▸ A.signature.ac_binary f hf
          decide ((∀ k : Fin (A.signature.arity g),
              input k = if k.val = 0 then q else s) ∧ output = out)
        else false
    | _ => false

def SourceAutomaton.relabelRuleBool (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (q s p t : Fin A.stateCount) : Bool :=
  (List.finRange A.ruleCount).any fun i =>
    match A.rules i with
    | .relabel g input output =>
        if h : g = f then
          let hg : A.signature.arity g = 2 := h ▸ A.signature.ac_binary f hf
          decide ((∀ k : Fin (A.signature.arity g),
              input k = if k.val = 0 then q else s) ∧
            (∀ k : Fin (A.signature.arity g),
              output k = if k.val = 0 then p else t))
        else false
    | _ => false

def SourceAutomaton.acRuleBoolCode (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (tagDecode : Fin a → Finset (Fin A.stateCount)) :
    ACRuleBoolCode a A.stateCount where
  atomOut tag q := decide (q ∈ tagDecode tag)
  epsilon := A.epsilonRuleBool
  contract := A.contractRuleBool f hf
  relabel := A.relabelRuleBool f hf

theorem SourceAutomaton.epsilonRuleBool_correct (A : SourceAutomaton)
    (q p : Fin A.stateCount) :
    A.epsilonRuleBool q p = true ↔
      ∃ i : Fin A.ruleCount, (A.rules i).applies (.state q) (.state p) := by
  simp only [epsilonRuleBool, List.any_eq_true, List.mem_finRange, true_and]
  apply exists_congr
  intro i
  cases hr : A.rules i with
  | collapse g input output => simp [SourceRule.applies, hr]
  | relabel g input output => simp [SourceRule.applies, hr]
  | epsilon input output =>
      simp only [SourceRule.applies, hr, Bool.and_eq_true, decide_eq_true_eq,
        MixedTerm.state.injEq]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₂.symm⟩

theorem SourceAutomaton.contractRuleBool_correct (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (q s out : Fin A.stateCount) :
    A.contractRuleBool f hf q s out = true ↔
      (sourceACRules A f hf).contract q s out := by
  simp only [contractRuleBool, List.any_eq_true, List.mem_finRange, true_and,
    sourceACRules]
  apply exists_congr
  intro i
  cases hr : A.rules i with
  | collapse g input output =>
      by_cases h : g = f
      · subst g
        simp [SourceRule.applies, hr, binaryNode]
        constructor
        · rintro ⟨hin, hout⟩
          refine ⟨?_, hout.symm⟩
          funext k
          have hinput := hin k
          by_cases hk : k.val = 0 <;> simp [hk] at hinput ⊢ <;> simp [hinput]
        · rintro ⟨hfun, hout⟩
          refine ⟨?_, hout.symm⟩
          intro k
          have hk := congrFun hfun k
          by_cases hz : k.val = 0 <;> simp [hz] at hk ⊢ <;> exact hk.symm
      · have hfg : f ≠ g := Ne.symm h
        simp [SourceRule.applies, hr, binaryNode, h, hfg]
  | relabel g input output => simp [SourceRule.applies, hr]
  | epsilon input output =>
      simp [SourceRule.applies, hr, binaryNode]

theorem SourceAutomaton.relabelRuleBool_correct (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (q s p t : Fin A.stateCount) :
    A.relabelRuleBool f hf q s p t = true ↔
      (sourceACRules A f hf).relabel q s p t := by
  simp only [relabelRuleBool, List.any_eq_true, List.mem_finRange, true_and,
    sourceACRules]
  apply exists_congr
  intro i
  cases hr : A.rules i with
  | collapse g input output => simp [SourceRule.applies, hr, binaryNode]
  | relabel g input output =>
      by_cases h : g = f
      · subst g
        simp [SourceRule.applies, hr, binaryNode]
        constructor
        · rintro ⟨hin, hout⟩
          constructor
          · funext k
            have hk := hin k
            by_cases hz : k.val = 0 <;> simp [hz] at hk ⊢ <;> simp [hk]
          · funext k
            have hk := hout k
            by_cases hz : k.val = 0 <;> simp [hz] at hk ⊢ <;> simp [hk]
        · rintro ⟨hin, hout⟩
          constructor
          · intro k
            have hk := congrFun hin k
            by_cases hz : k.val = 0 <;> simp [hz] at hk ⊢ <;> exact hk.symm
          · intro k
            have hk := congrFun hout k
            by_cases hz : k.val = 0 <;> simp [hz] at hk ⊢ <;> exact hk.symm
      · have hfg : f ≠ g := Ne.symm h
        simp [SourceRule.applies, hr, binaryNode, h, hfg]
  | epsilon input output => simp [SourceRule.applies, hr, binaryNode]

def canonicalProfileTags (q : Nat) : List (Finset (Fin q)) :=
  ((Finset.univ : Finset (Colex (Finset (Fin q)))).sort).map ofColex

abbrev CanonicalProfileCount (q : Nat) := (canonicalProfileTags q).length

def canonicalProfileDecode (q : Nat) (i : Fin (CanonicalProfileCount q)) :
    Finset (Fin q) :=
  (canonicalProfileTags q).get i

theorem canonicalProfileDecode_bijective (q : Nat) :
    Function.Bijective (canonicalProfileDecode q) := by
  constructor
  · apply List.nodup_iff_injective_get.mp
    exact (Finset.sort_nodup (Finset.univ : Finset (Colex (Finset (Fin q)))) _).map
      ofColex.injective
  · intro profile
    exact List.mem_iff_get.mp (by simp [canonicalProfileTags])

noncomputable def canonicalToLegacyProfile (q : Nat) :
    Fin (CanonicalProfileCount q) ≃ Fin (ProfileCount q) :=
  (Equiv.ofBijective (canonicalProfileDecode q)
    (canonicalProfileDecode_bijective q)).trans (profileEquiv q)

theorem canonicalToLegacyProfile_decode (q : Nat)
    (i : Fin (CanonicalProfileCount q)) :
    (profileEquiv q).symm (canonicalToLegacyProfile q i) =
      canonicalProfileDecode q i := by
  simp [canonicalToLegacyProfile]

def SourceAutomaton.canonicalACRuleBoolCode (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true) :
    ACRuleBoolCode (CanonicalProfileCount A.stateCount) A.stateCount :=
  A.acRuleBoolCode f hf (canonicalProfileDecode A.stateCount)

def SourceAutomaton.availableACRuleBoolCode (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : List (Finset (Fin A.stateCount))) :
    ACRuleBoolCode available.length A.stateCount :=
  A.acRuleBoolCode f hf available.get

theorem SourceAutomaton.acRuleBoolCode_atom_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (tagDecode : Fin a → Finset (Fin A.stateCount))
    (tag : Fin a) (q : Fin A.stateCount) :
    (A.acRuleBoolCode f hf tagDecode).toRules.atomOut tag q ↔
      q ∈ tagDecode tag := by
  simp [acRuleBoolCode, ACRuleBoolCode.toRules]

theorem SourceAutomaton.acRuleBoolCode_epsilon_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (tagDecode : Fin a → Finset (Fin A.stateCount))
    (q p : Fin A.stateCount) :
    (A.acRuleBoolCode f hf tagDecode).toRules.epsilon q p ↔
      (finiteProfileRules A f hf).epsilon q p := by
  exact A.epsilonRuleBool_correct q p

theorem SourceAutomaton.acRuleBoolCode_contract_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (tagDecode : Fin a → Finset (Fin A.stateCount))
    (q s out : Fin A.stateCount) :
    (A.acRuleBoolCode f hf tagDecode).toRules.contract q s out ↔
      (finiteProfileRules A f hf).contract q s out := by
  exact A.contractRuleBool_correct f hf q s out

theorem SourceAutomaton.acRuleBoolCode_relabel_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (tagDecode : Fin a → Finset (Fin A.stateCount))
    (q s p t : Fin A.stateCount) :
    (A.acRuleBoolCode f hf tagDecode).toRules.relabel q s p t ↔
      (finiteProfileRules A f hf).relabel q s p t := by
  exact A.relabelRuleBool_correct f hf q s p t

theorem SourceAutomaton.canonicalACRuleBoolCode_atom_iff (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (tag : Fin (CanonicalProfileCount A.stateCount))
    (q : Fin A.stateCount) :
    (A.canonicalACRuleBoolCode f hf).toRules.atomOut tag q ↔
      (finiteProfileRules A f hf).atomOut
        (canonicalToLegacyProfile A.stateCount tag) q := by
  simp [canonicalACRuleBoolCode, acRuleBoolCode, ACRuleBoolCode.toRules,
    finiteProfileRules, canonicalToLegacyProfile_decode]

def ACRules.reindexAtoms {α β State : Type}
    (r : ACRules β State) (encode : α → β) : ACRules α State where
  atomOut tag q := r.atomOut (encode tag) q
  epsilon := r.epsilon
  contract := r.contract
  relabel := r.relabel

private theorem ACRules.ext {Atom State : Type} {r s : ACRules Atom State}
    (hatom : r.atomOut = s.atomOut)
    (hepsilon : r.epsilon = s.epsilon)
    (hcontract : r.contract = s.contract)
    (hrelabel : r.relabel = s.relabel) : r = s := by
  cases r
  cases s
  cases hatom
  cases hepsilon
  cases hcontract
  cases hrelabel
  rfl

theorem SourceAutomaton.acRuleBoolCode_eq_reindex (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    {a : Nat} (tagDecode : Fin a → Finset (Fin A.stateCount)) :
    (A.acRuleBoolCode f hf tagDecode).toRules =
      (finiteProfileRules A f hf).reindexAtoms
        (fun tag => profileEquiv A.stateCount (tagDecode tag)) := by
  apply ACRules.ext
  · funext tag q
    apply propext
    simpa [ACRules.reindexAtoms, finiteProfileRules] using
      A.acRuleBoolCode_atom_iff f hf tagDecode tag q
  · funext q p
    apply propext
    exact A.acRuleBoolCode_epsilon_iff f hf tagDecode q p
  · funext q s out
    apply propext
    exact A.acRuleBoolCode_contract_iff f hf tagDecode q s out
  · funext q s p t
    apply propext
    exact A.acRuleBoolCode_relabel_iff f hf tagDecode q s p t

theorem SourceAutomaton.canonicalACRuleBoolCode_eq_reindex (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true) :
    (A.canonicalACRuleBoolCode f hf).toRules =
      (finiteProfileRules A f hf).reindexAtoms
        (canonicalToLegacyProfile A.stateCount) := by
  rw [canonicalACRuleBoolCode, A.acRuleBoolCode_eq_reindex f hf]
  congr 1

theorem SourceAutomaton.availableACRuleBoolCode_eq_reindex (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : List (Finset (Fin A.stateCount))) :
    (A.availableACRuleBoolCode f hf available).toRules =
      (finiteProfileRules A f hf).reindexAtoms
        (fun tag => profileEquiv A.stateCount (available.get tag)) := by
  exact A.acRuleBoolCode_eq_reindex f hf available.get

#eval canonicalProfileTags 2

private abbrev exampleACSignature : SourceSignature where
  symbolCount := 1
  arity := fun _ => 2
  isAC := fun _ => true
  ac_binary := by intro _ _; rfl

private abbrev exampleACAutomaton : SourceAutomaton where
  signature := exampleACSignature
  stateCount := 2
  ruleCount := 3
  rules := fun i =>
    if i.val = 0 then .epsilon 0 1
    else if i.val = 1 then
      .collapse 0 (fun j => if j.val = 0 then 0 else 1) 1
    else .relabel 0 (fun j => if j.val = 0 then 0 else 1)
      (fun j => if j.val = 0 then 1 else 0)
  finalStates := ∅

#eval exampleACAutomaton.epsilonRuleBool 0 1
#eval exampleACAutomaton.contractRuleBool 0 rfl 0 1 1
#eval exampleACAutomaton.relabelRuleBool 0 rfl 0 1 1 0
#eval (List.finRange (CanonicalProfileCount exampleACAutomaton.stateCount)).map
  (fun tag => (exampleACAutomaton.canonicalACRuleBoolCode 0 rfl).atomOut tag 0)
#print axioms canonicalProfileTags
#print axioms List.finRange
#print axioms SourceAutomaton.epsilonRuleBool
#print axioms SourceAutomaton.contractRuleBool
#print axioms SourceAutomaton.relabelRuleBool
#print axioms canonicalProfileDecode
#print axioms SourceAutomaton.acRuleBoolCode
#print axioms SourceAutomaton.canonicalACRuleBoolCode
#print axioms SourceAutomaton.availableACRuleBoolCode
#print axioms SourceAutomaton.canonicalACRuleBoolCode_atom_iff
#print axioms SourceAutomaton.canonicalACRuleBoolCode_eq_reindex
#print axioms SourceAutomaton.availableACRuleBoolCode_eq_reindex
#print axioms SourceAutomaton.acRuleBoolCode_relabel_iff

end RTA101
