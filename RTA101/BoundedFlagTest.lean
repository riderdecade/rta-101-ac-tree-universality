import RTA101.ACSemilinearReduction

/-!
Executable lower approximations to a single AC transfer. A positive result
is always sound. For a fixed input the tests eventually agree with the
unbounded predicate, without supplying a computable stabilization bound.
-/

namespace RTA101

/-- All words of length at most the budget, with repetitions allowed. -/
def boundedACTagLists {n : Nat} (alphabet : Finset (Fin n)) :
    Nat → Finset (List (Fin n))
  | 0 => {[]}
  | B + 1 =>
    let tails := boundedACTagLists alphabet B
    insert [] (alphabet.biUnion fun t => tails.image (List.cons t))

theorem mem_boundedACTagLists {n : Nat} (alphabet : Finset (Fin n))
    (B : Nat) (tags : List (Fin n)) :
    tags ∈ boundedACTagLists alphabet B ↔
      tags.length ≤ B ∧ ∀ t ∈ tags, t ∈ alphabet := by
  induction B generalizing tags with
  | zero => cases tags <;> simp [boundedACTagLists]
  | succ B ih =>
    cases tags with
    | nil => simp [boundedACTagLists]
    | cons t ts =>
      simp only [boundedACTagLists, Finset.mem_insert, List.cons_ne_nil,
        false_or, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq,
        List.length_cons, Nat.succ_le_succ_iff, List.forall_mem_cons]
      constructor
      · rintro ⟨i, hi, tail, htail, rfl, rfl⟩
        exact ⟨((ih tail).mp htail).1, hi, ((ih tail).mp htail).2⟩
      · rintro ⟨hlen, ht, hts⟩
        exact ⟨t, ht, ts, (ih ts).mpr ⟨hlen, hts⟩, rfl, rfl⟩

/-- Test every eligible word up to length B against the exact finite
reachability test for all singleton targets outside S. -/
def boundedACFlag (B : Nat) (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A)) (S : Finset (Fin A.stateCount)) : Bool :=
  decide (∃ tags ∈ boundedACTagLists (eligibleACTags A f available) B,
    2 ≤ tags.length ∧ ∀ q : Fin A.stateCount, q ∉ S →
      ¬ (A.canonicalACRuleBoolCode f hf).reachBool (tagListMarking tags)
        (unitMarking (statePlace (a := CanonicalProfileCount A.stateCount) q)) = true)

theorem boundedACFlag_iff (B : Nat) (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A)) (S : Finset (Fin A.stateCount)) :
    boundedACFlag B A f hf available S = true ↔
      ∃ tags : List (Fin (CanonicalProfileCount A.stateCount)),
        (tags.length ≤ B ∧ ∀ t ∈ tags, eligibleACTag A f available t) ∧
        2 ≤ tags.length ∧ ACNoBadSingleton A f hf S (tagListMarking tags) := by
  simp only [boundedACFlag, decide_eq_true_eq, mem_boundedACTagLists,
    mem_eligibleACTags, ACRuleBoolCode.reachBool_correct, ACNoBadSingleton]

theorem boundedACFlag_sound (B : Nat) (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A)) (S : Finset (Fin A.stateCount)) :
    boundedACFlag B A f hf available S = true →
      ACCanonicalFlagCandidate A f hf available S := by
  intro h
  obtain ⟨tags, ⟨_, htags⟩, hlen, hno⟩ :=
    (boundedACFlag_iff B A f hf available S).mp h
  exact ⟨tags, hlen, htags, hno⟩

theorem boundedACFlag_mono {B C : Nat} (hBC : B ≤ C) (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A)) (S : Finset (Fin A.stateCount)) :
    boundedACFlag B A f hf available S = true →
      boundedACFlag C A f hf available S = true := by
  intro h
  obtain ⟨tags, ⟨hB, htags⟩, hlen, hno⟩ :=
    (boundedACFlag_iff B A f hf available S).mp h
  exact (boundedACFlag_iff C A f hf available S).mpr
    ⟨tags, ⟨hB.trans hBC, htags⟩, hlen, hno⟩

theorem boundedACFlag_eventually (A : SourceAutomaton)
    (f : Fin A.signature.symbolCount) (hf : A.signature.isAC f = true)
    (available : Finset (SourceFlag A)) (S : Finset (Fin A.stateCount)) :
    ∃ N : Nat, ∀ B : Nat, N ≤ B →
      (boundedACFlag B A f hf available S = true ↔
        ACCanonicalFlagCandidate A f hf available S) := by
  by_cases h : ACCanonicalFlagCandidate A f hf available S
  · obtain ⟨tags, hlen, htags, hno⟩ := h
    refine ⟨tags.length, fun B hB =>
      ⟨boundedACFlag_sound B A f hf available S, fun _ => ?_⟩⟩
    exact (boundedACFlag_iff B A f hf available S).mpr
      ⟨tags, ⟨hB, htags⟩, hlen, hno⟩
  · exact ⟨0, fun B _ => ⟨boundedACFlag_sound B A f hf available S,
      fun candidate => (h candidate).elim⟩⟩

#print axioms boundedACFlag
#print axioms boundedACFlag_iff
#print axioms boundedACFlag_sound
#print axioms boundedACFlag_mono
#print axioms boundedACFlag_eventually

end RTA101
