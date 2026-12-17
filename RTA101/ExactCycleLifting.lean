import RTA101.ProjectedCycle

/-!
Lift an arbitrary walk in the bounded-coordinate graph **with its exact word**.
At a bounded place each successive edge has exactly the prescribed source.
At every other place we reserve enough tokens for every remaining edge. A
single intraproduction supplies all these reserves without changing any
bounded place, while keeping the base marking on a P-selected run.

For a closed walk with displacement v - u we can therefore repeat the same
word n times between b + n • u and b + n • v. The two outer paths through b
are fixed and the base pair is in P. This implements the ordinary VAS cycle
case in Lemma 46 of Guttenberg (2024), Appendix A.1.
-/

namespace RTA101

variable {d k : Nat}

/-- The unclipped bounded coordinates must agree, not merely their projections.
The threshold applies only to the remaining coordinates. Every projected
poststate as well as every split action is preserved. -/
theorem boundedGraphWalk_exact_lift (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {s t : BoundedState rules anchor P}
    {labels : List (SplitAction k × BoundedState rules anchor P)}
    (walk : BoundedGraphWalk rules anchor P s labels t) :
    ∃ need : VMarking d k, ∀ m : VMarking d k,
      (∀ i : BoundedPlace rules anchor P, m i.1 = (s i).val) →
      (∀ i, ¬ BoundedIntermediateCoordinate rules anchor P i → need i ≤ m i) →
      ∃ n : VMarking d k, ∃ tr : List (RunLabel d k),
        VASRunTrace rules m tr n ∧
        tr.map (fun l => (l.1, boundedProject rules anchor P l.2)) = labels ∧
        ∀ i : BoundedPlace rules anchor P, n i.1 = (t i).val := by
  induction walk with
  | nil s =>
      exact ⟨0, fun m hm _ => ⟨m, [], .nil m, rfl, hm⟩⟩
  | @cons s mid t rest a hedge _ ih =>
      obtain ⟨x, y, q, r, hxy, hp, hs, ht, rfl, rfl⟩ := hedge
      have hqr : Reach (DStep rules) q r :=
        Reach.single ((dStep_iff_splitAction rules q r).mpr ⟨a, hs⟩)
      have hq : q ∈ IntermediateSet rules anchor P :=
        ⟨x, y, hxy, hp, Reach.trans hqr ht⟩
      have hr : r ∈ IntermediateSet rules anchor P :=
        ⟨x, y, hxy, Reach.trans hp hqr, ht⟩
      obtain ⟨need, tail⟩ := ih
      refine ⟨q + need, ?_⟩
      intro m hm hu
      have heq (i : BoundedPlace rules anchor P) : m i.1 = q i.1 :=
        (hm i).trans (boundedProject_val_of_mem rules anchor P hq i)
      have hqm : q ≤ m := by
        intro i
        by_cases hi : BoundedIntermediateCoordinate rules anchor P i
        · exact (heq ⟨i, hi⟩).ge
        · exact (Nat.le_add_right _ (need i)).trans (hu i hi)
      let r' := r + (m - q)
      have hs' : DisplacementStep (splitActionRule rules a) m r' := by
        have h := displacementStep_add _ hs (m - q)
        have eq : q + (m - q) = m := by
          funext i
          exact Nat.add_sub_of_le (hqm i)
        rw [eq] at h
        exact h
      have heq' (i : BoundedPlace rules anchor P) : r' i.1 = r i.1 := by
        simp [r', Pi.add_apply, Pi.sub_apply, heq i]
      have hproj : boundedProject rules anchor P r' = boundedProject rules anchor P r := by
        funext i
        apply Fin.ext
        simp only [boundedProject, heq' i]
      have hb (i : BoundedPlace rules anchor P) :
          r' i.1 = (boundedProject rules anchor P r i).val :=
        (heq' i).trans (boundedProject_val_of_mem rules anchor P hr i).symm
      have hu' (i) (hi : ¬ BoundedIntermediateCoordinate rules anchor P i) :
          need i ≤ r' i := by
        have h : q i + need i ≤ m i := hu i hi
        change need i ≤ r i + (m i - q i)
        omega
      obtain ⟨n, tr, htr, hmap, hn⟩ := tail r' hb hu'
      refine ⟨n, (a, r') :: tr, .cons a hs' htr, ?_, hn⟩
      simp only [List.map_cons, hmap, hproj]

/-- Raise all unbounded coordinates of a selected intermediate marking to any
prescribed finite thresholds simultaneously, retaining a selected run. -/
theorem intermediate_above_threshold (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {q : VMarking d k} (hq : q ∈ IntermediateSet rules anchor P)
    (need : VMarking d k) :
    ∃ b ∈ IntermediateSet rules anchor P,
      (∀ i, BoundedIntermediateCoordinate rules anchor P i → b i = q i) ∧
      (∀ i, ¬ BoundedIntermediateCoordinate rules anchor P i → need i ≤ b i) := by
  obtain ⟨h, hh, hex⟩ := intraproduction_simultaneous_unbounded rules anchor P
  have lifts (n : Nat) : q + n • h ∈ IntermediateSet rules anchor P := by
    induction n with
    | zero => simpa using hq
    | succ n ih =>
        rw [succ_nsmul, ← add_assoc]
        exact intermediate_add_intraproduction rules anchor P ih hh
  let N := Finset.univ.sum need
  refine ⟨q + N • h, lifts N, ?_, ?_⟩
  · intro i hi
    simp [Pi.add_apply, (hex i).mpr hi]
  · intro i hi
    have hpos : 1 ≤ h i := Nat.pos_of_ne_zero (mt (hex i).mp hi)
    have hle : need i ≤ N :=
      Finset.single_le_sum (f := need) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hn : N ≤ N * h i := Nat.le_mul_of_pos_right N hpos
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega

/-- Lift a cycle without any connecting action. The selected intermediate base
depends on the word, but is independent of the direction's multiplicity. -/
theorem projectedCycleStep_word (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {q u v : VMarking d k} (hq : q ∈ IntermediateSet rules anchor P)
    {tr : List (RunLabel d k)}
    (walk : BoundedGraphWalk rules anchor P (boundedProject rules anchor P q)
      (tr.map (fun l => (l.1, boundedProject rules anchor P l.2)))
      (boundedProject rules anchor P q))
    (effect : ∀ i, (v i : Int) = (u i : Int) + actualTraceNetEffect rules tr i) :
    ∃ b ∈ IntermediateSet rules anchor P,
      FixedWordRun rules (tr.map Prod.fst) (b + u) (b + v) := by
  obtain ⟨need, hlift⟩ := boundedGraphWalk_exact_lift rules anchor P walk
  obtain ⟨b, hb, hbq, hbn⟩ := intermediate_above_threshold rules anchor P hq need
  have eq (i : BoundedPlace rules anchor P) :
      b i.1 = (boundedProject rules anchor P q i).val :=
    (hbq i.1 i.2).trans (boundedProject_val_of_mem rules anchor P hq i).symm
  obtain ⟨n, actual, hr, hmap, -⟩ := hlift b eq hbn
  have ha : actual.map Prod.fst = tr.map Prod.fst := by
    have e := congrArg (List.map Prod.fst) hmap
    simpa only [List.map_map, Function.comp_def] using e
  have hn : n + u = b + v := by
    funext i
    have he : actualTraceNetEffect rules actual i = actualTraceNetEffect rules tr i := by
      let δ (a : SplitAction k) : Int :=
        ((splitActionRule rules a).output i : Int) - ((splitActionRule rules a).input i : Int)
      have e := congrArg (fun w => (List.map δ w).sum) ha
      simpa only [actualTraceNetEffect, List.map_map, Function.comp_def, δ] using e
    have heq := vasRunTrace_netEffect rules hr i
    have hv := effect i
    simp only [Pi.add_apply]
    omega
  refine ⟨b, hb, ?_⟩
  have lifted := fixedWordRun_add rules (vasRunTrace_fixedWordRun rules hr) u
  rwa [ha, hn] at lifted

theorem projectedCycleStep_flatRay (rules : Fin k → PetriRule d)
    (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {u v : VMarking d k} (step : ProjectedCycleStep rules anchor P u v) :
    FlatRayFrom rules anchor P u v := by
  obtain ⟨q, hq, tr, walk, effect⟩ := step
  obtain ⟨b, hb, hword⟩ :=
    projectedCycleStep_word rules anchor P (u := u) (v := v) hq walk effect
  obtain ⟨x, y, hxy, hp, ht⟩ := hb
  obtain ⟨pre, hpre⟩ := reach_has_fixedWordRun rules hp
  obtain ⟨post, hpost⟩ := reach_has_fixedWordRun rules ht
  refine ⟨x, y, hxy, [pre, tr.map Prod.fst, post], ?_⟩
  intro n
  refine .cons pre 1 ?_ (.cons _ n (repeatedWordRun_gap_pump rules _ b u v hword n)
    (.cons post 1 ?_ (.nil _)))
  · simpa [RepeatedWordRun] using fixedWordRun_add rules hpre (n • u)
  · simpa [RepeatedWordRun] using fixedWordRun_add rules hpost (n • v)

#print axioms boundedGraphWalk_exact_lift
#print axioms intermediate_above_threshold
#print axioms projectedCycleStep_word
#print axioms projectedCycleStep_flatRay

end RTA101
