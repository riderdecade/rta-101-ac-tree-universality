import RTA101.BoundedEdgeLifting
import RTA101.RunMultiGap
import Mathlib.Data.List.Duplicate

/-!
Cycle surgery and nested insertion certificates for the actual finite
bounded-coordinate graph of the literal controlled VAS. Deleting a closed
subwalk leaves a valid walk and preserves the exact multiset of
split-action/poststate edge labels. A recursive insertion certificate also
retains the original order and the exact base state of each inserted cycle.
The finite bounded-graph composition laws do not themselves identify the
unbounded VAS transformer or establish its direction cone.
-/

namespace RTA101

theorem boundedGraphWalk_append {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {s m t : BoundedState rules anchor P}
    {u v : List (SplitAction k × BoundedState rules anchor P)}
    (hu : BoundedGraphWalk rules anchor P s u m)
    (hv : BoundedGraphWalk rules anchor P m v t) :
    BoundedGraphWalk rules anchor P s (u ++ v) t := by
  induction hu generalizing v t with
  | nil => simpa using hv
  | cons a hedge _ ih =>
      exact .cons a hedge (ih hv)

/-- Split a labelled walk at an arbitrary list boundary, retaining the
intermediate bounded state. -/
theorem boundedGraphWalk_append_iff {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s t : BoundedState rules anchor P)
    (u v : List (SplitAction k × BoundedState rules anchor P)) :
    BoundedGraphWalk rules anchor P s (u ++ v) t ↔
      ∃ m, BoundedGraphWalk rules anchor P s u m ∧
        BoundedGraphWalk rules anchor P m v t := by
  induction u generalizing s with
  | nil =>
      constructor
      · intro h
        exact ⟨s, .nil s, by simpa using h⟩
      · rintro ⟨m, hm, hv⟩
        cases hm
        simpa using hv
  | cons e u ih =>
      rcases e with ⟨a, mid⟩
      constructor
      · intro h
        cases h with
        | cons _ hedge htail =>
            obtain ⟨m, hprefix, hsuffix⟩ := (ih mid).mp htail
            exact ⟨m, .cons a hedge hprefix, hsuffix⟩
      · rintro ⟨m, hprefix, hsuffix⟩
        cases hprefix with
        | cons _ hedge htail =>
            exact .cons a hedge ((ih mid).mpr ⟨m, htail, hsuffix⟩)

private theorem list_mem_factor {α : Type*} {x : α} {l : List α}
    (h : x ∈ l) : ∃ pre post, l = pre ++ x :: post := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with hxy | hrest
      · subst y
        exact ⟨[], ys, rfl⟩
      · obtain ⟨pre, post, heq⟩ := ih hrest
        exact ⟨y :: pre, post, by simp [heq]⟩

/-- A duplicate projected vertex gives two exact labelled edge occurrences
with that poststate, plus the intervening list segment. -/
private theorem duplicate_map_factor {α β : Type*} (f : α → β)
    {v : β} {l : List α} (h : List.Duplicate v (l.map f)) :
    ∃ pre e₁ mid e₂ post,
      l = pre ++ e₁ :: mid ++ e₂ :: post ∧
      f e₁ = v ∧ f e₂ = v := by
  induction l with
  | nil => simp at h
  | cons e es ih =>
      rw [List.map_cons, List.duplicate_cons_iff] at h
      rcases h with ⟨he, hmem⟩ | hdup
      · obtain ⟨e₂, he₂mem, he₂⟩ := List.mem_map.mp hmem
        obtain ⟨mid, post, hsplit⟩ := list_mem_factor he₂mem
        exact ⟨[], e, mid, e₂, post, by simp [hsplit], he, he₂⟩
      · obtain ⟨pre, e₁, mid, e₂, post, hsplit, he₁, he₂⟩ := ih hdup
        exact ⟨e :: pre, e₁, mid, e₂, post,
          by simp [hsplit], he₁, he₂⟩

/-- A failure of poststate uniqueness has an explicit pair of repeated
bounded vertices, with the intervening labelled segment retained exactly. -/
theorem boundedGraphWalk_duplicate_factor {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (w : List (SplitAction k × BoundedState rules anchor P))
    (hdup : ¬(w.map Prod.snd).Nodup) :
    ∃ v : BoundedState rules anchor P, ∃ pre e₁ mid e₂ post,
      w = pre ++ e₁ :: mid ++ e₂ :: post ∧
      e₁.2 = v ∧ e₂.2 = v := by
  obtain ⟨v, hv⟩ := List.exists_duplicate_iff_not_nodup.mpr hdup
  obtain ⟨pre, e₁, mid, e₂, post, hw, he₁, he₂⟩ :=
    duplicate_map_factor Prod.snd hv
  exact ⟨v, pre, e₁, mid, e₂, post, hw, he₁, he₂⟩

private theorem boundedGraphWalk_last_state {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s t v : BoundedState rules anchor P)
    (pre : List (SplitAction k × BoundedState rules anchor P))
    (a : SplitAction k)
    (h : BoundedGraphWalk rules anchor P s (pre ++ [(a, v)]) t) :
    t = v := by
  obtain ⟨m, _, hsingle⟩ :=
    (boundedGraphWalk_append_iff rules anchor P s t pre [(a, v)]).mp h
  cases hsingle with
  | cons _ _ hnil =>
      cases hnil
      rfl

/-- Repeated poststates yield two strictly shorter genuine closed walks:
the inner segment and the outer walk after deleting that segment. -/
theorem boundedGraphWalk_extract_cycle {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P)
    (w : List (SplitAction k × BoundedState rules anchor P))
    (hwalk : BoundedGraphWalk rules anchor P s w s)
    (hdup : ¬(w.map Prod.snd).Nodup) :
    ∃ v : BoundedState rules anchor P,
      ∃ pre cyc post : List (SplitAction k × BoundedState rules anchor P),
      w = pre ++ cyc ++ post ∧
      BoundedGraphWalk rules anchor P s pre v ∧
      BoundedGraphWalk rules anchor P v cyc v ∧
      BoundedGraphWalk rules anchor P v post s ∧
      cyc.length < w.length ∧
      (pre ++ post).length < w.length := by
  obtain ⟨v, pre₀, e₁, mid, e₂, post, hw, he₁, he₂⟩ :=
    boundedGraphWalk_duplicate_factor rules anchor P w hdup
  let pre : List (SplitAction k × BoundedState rules anchor P) :=
    pre₀ ++ [e₁]
  let cyc : List (SplitAction k × BoundedState rules anchor P) :=
    mid ++ [e₂]
  have hshape : w = pre ++ cyc ++ post := by
    simp [pre, cyc, hw, List.append_assoc]
  have hwalk' : BoundedGraphWalk rules anchor P s
      (pre ++ (cyc ++ post)) s := by
    rw [hshape] at hwalk
    simpa only [List.append_assoc] using hwalk
  obtain ⟨v₁, hpre, htail⟩ :=
    (boundedGraphWalk_append_iff rules anchor P s s pre (cyc ++ post)).mp hwalk'
  have hv₁ : v₁ = v :=
    (boundedGraphWalk_last_state rules anchor P s v₁ e₁.2 pre₀ e₁.1
      (by simpa [pre] using hpre)).trans he₁
  subst v₁
  obtain ⟨v₂, hcyc, hpost⟩ :=
    (boundedGraphWalk_append_iff rules anchor P v s cyc post).mp htail
  have hv₂ : v₂ = v :=
    (boundedGraphWalk_last_state rules anchor P v v₂ e₂.2 mid e₂.1
      (by simpa [cyc] using hcyc)).trans he₂
  subst v₂
  have hcycshort : cyc.length < w.length := by
    rw [hshape]
    simp only [List.length_append]
    simp [pre, cyc]
    omega
  have hrestshort : (pre ++ post).length < w.length := by
    rw [hshape]
    simp only [List.length_append]
    simp [cyc]
  exact ⟨v, pre, cyc, post, hshape, hpre, hcyc, hpost,
    hcycshort, hrestshort⟩

/-- A closed subwalk can be excised while the remainder stays a walk. The
whole list of edge labels, including each exact split action, is permuted
between the original walk and the residual walk plus the removed cycle. -/
theorem boundedGraphWalk_cycleSurgery {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {s v : BoundedState rules anchor P}
    {pre cyc post : List (SplitAction k × BoundedState rules anchor P)}
    (hpre : BoundedGraphWalk rules anchor P s pre v)
    (hcyc : BoundedGraphWalk rules anchor P v cyc v)
    (hpost : BoundedGraphWalk rules anchor P v post s) :
    BoundedGraphWalk rules anchor P s (pre ++ cyc ++ post) s ∧
    BoundedGraphWalk rules anchor P s (pre ++ post) s ∧
    (pre ++ cyc ++ post).Perm ((pre ++ post) ++ cyc) ∧
    ((pre ++ cyc ++ post).map Prod.fst).Perm
      (((pre ++ post) ++ cyc).map Prod.fst) := by
  have horiginal : BoundedGraphWalk rules anchor P s
      (pre ++ cyc ++ post) s :=
    boundedGraphWalk_append rules anchor P
      (boundedGraphWalk_append rules anchor P hpre hcyc) hpost
  have hrest : BoundedGraphWalk rules anchor P s (pre ++ post) s :=
    boundedGraphWalk_append rules anchor P hpre hpost
  have hperm : (pre ++ cyc ++ post).Perm ((pre ++ post) ++ cyc) := by
    simpa only [List.append_assoc] using
      (List.Perm.append_left pre
        (List.perm_append_comm : (cyc ++ post).Perm (post ++ cyc)))
  exact ⟨horiginal, hrest, hperm, hperm.map Prod.fst⟩

/-- A nonempty closed walk with no repeated poststate or edge label is one
of the finite enumerated elementary cycle candidates. -/
theorem boundedGraphWalk_simple_mem {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P)
    (w : List (SplitAction k × BoundedState rules anchor P))
    (hne : w ≠ []) (hnodup : w.Nodup)
    (hstates : (w.map Prod.snd).Nodup)
    (hwalk : BoundedGraphWalk rules anchor P s w s) :
    (⟨w, hnodup⟩ : {w : List (SplitAction k ×
      BoundedState rules anchor P) // w.Nodup}) ∈
      boundedSimpleCycles rules anchor P s := by
  exact (mem_boundedSimpleCycles_iff rules anchor P s ⟨w, hnodup⟩).mpr
    ⟨hne, hstates, hwalk⟩

/-- A graph-simple cycle retains its base vertex, exact labelled word, and
the actual bounded-graph walk certificate. -/
structure BoundedSimpleCycleWitness {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) where
  base : BoundedState rules anchor P
  word : List (SplitAction k × BoundedState rules anchor P)
  nonempty : word ≠ []
  poststates_nodup : (word.map Prod.snd).Nodup
  walk : BoundedGraphWalk rules anchor P base word base

/-- Every finite closed bounded-graph walk decomposes, as an edge-labelled
multiset, into finitely many graph-simple cycles. Each output cycle carries
its own genuine graph-walk certificate. This statement intentionally uses
`List.Perm`: it does not claim that the reordered cycles compose as VAS runs. -/
theorem boundedGraphWalk_simpleCycle_decomposition {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P)
    (w : List (SplitAction k × BoundedState rules anchor P))
    (hwalk : BoundedGraphWalk rules anchor P s w s) :
    ∃ cs : List (BoundedSimpleCycleWitness rules anchor P),
      w.Perm (cs.flatMap (fun c => c.word)) := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w s with
  | ind n ih =>
      by_cases hnil : w = []
      · subst w
        exact ⟨[], by simp⟩
      by_cases hsimple : (w.map Prod.snd).Nodup
      · let c : BoundedSimpleCycleWitness rules anchor P :=
          ⟨s, w, hnil, hsimple, hwalk⟩
        refine ⟨[c], ?_⟩
        simp [c]
      · obtain ⟨v, pre, cyc, post, hshape, hpre, hcyc, hpost,
          hcycshort, hrestshort⟩ :=
          boundedGraphWalk_extract_cycle rules anchor P s w hwalk hsimple
        have hrest : BoundedGraphWalk rules anchor P s (pre ++ post) s :=
          boundedGraphWalk_append rules anchor P hpre hpost
        obtain ⟨restCycles, hrestperm⟩ :=
          ih (pre ++ post).length (by omega)
            s (pre ++ post) hrest (by rfl)
        obtain ⟨innerCycles, hinnerperm⟩ :=
          ih cyc.length (by omega) v cyc hcyc (by rfl)
        have hsurgery :
            (pre ++ cyc ++ post).Perm ((pre ++ post) ++ cyc) :=
          (boundedGraphWalk_cycleSurgery rules anchor P hpre hcyc hpost).2.2.1
        have hcat : ((pre ++ post) ++ cyc).Perm
            ((restCycles ++ innerCycles).flatMap (fun c => c.word)) := by
          simpa only [List.flatMap_append] using
            hrestperm.append hinnerperm
        refine ⟨restCycles ++ innerCycles, ?_⟩
        rw [hshape]
        exact hsurgery.trans hcat

#print axioms boundedGraphWalk_simpleCycle_decomposition

/-- A nested insertion certificate retains the exact edge order. In the
`insert` case, the inner closed walk occurs between a genuine prefix and
suffix at the same bounded state; both the residual and inserted walks have
smaller certificates. Unlike a list permutation, this records the position
at which the inner cycle occurred. -/
inductive BoundedCycleInsertion {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k)) :
    (s : BoundedState rules anchor P) →
    List (SplitAction k × BoundedState rules anchor P) → Prop where
  | empty (s : BoundedState rules anchor P) :
      BoundedCycleInsertion rules anchor P s []
  | simple (c : BoundedSimpleCycleWitness rules anchor P) :
      BoundedCycleInsertion rules anchor P c.base c.word
  | insert {s v : BoundedState rules anchor P}
      {pre cyc post : List (SplitAction k × BoundedState rules anchor P)}
      (hpre : BoundedGraphWalk rules anchor P s pre v)
      (hcyc : BoundedGraphWalk rules anchor P v cyc v)
      (hpost : BoundedGraphWalk rules anchor P v post s)
      (houter : BoundedCycleInsertion rules anchor P s (pre ++ post))
      (hinner : BoundedCycleInsertion rules anchor P v cyc) :
      BoundedCycleInsertion rules anchor P s (pre ++ cyc ++ post)

/-- Every ordered insertion certificate reconstructs an actual graph walk
with its original exact edge sequence. -/
theorem BoundedCycleInsertion.walk {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {s : BoundedState rules anchor P}
    {w : List (SplitAction k × BoundedState rules anchor P)}
    (h : BoundedCycleInsertion rules anchor P s w) :
    BoundedGraphWalk rules anchor P s w s := by
  induction h with
  | empty s => exact .nil s
  | simple c => exact c.walk
  | insert hpre hcyc hpost _ _ _ _ =>
      exact boundedGraphWalk_append rules anchor P
        (boundedGraphWalk_append rules anchor P hpre hcyc) hpost

/-- Every actual closed bounded graph walk has a nested insertion
certificate, including the exact position and base state of each inserted
cycle. The certificate keeps the original word order. -/
theorem boundedGraphWalk_ordered_cycle_insertion {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P)
    (w : List (SplitAction k × BoundedState rules anchor P))
    (hwalk : BoundedGraphWalk rules anchor P s w s) :
    BoundedCycleInsertion rules anchor P s w := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w s with
  | ind n ih =>
      by_cases hnil : w = []
      · subst w
        exact .empty s
      by_cases hsimple : (w.map Prod.snd).Nodup
      · exact .simple ⟨s, w, hnil, hsimple, hwalk⟩
      · obtain ⟨v, pre, cyc, post, hshape, hpre, hcyc, hpost,
          hcycshort, hrestshort⟩ :=
          boundedGraphWalk_extract_cycle rules anchor P s w hwalk hsimple
        have hrest : BoundedGraphWalk rules anchor P s (pre ++ post) s :=
          boundedGraphWalk_append rules anchor P hpre hpost
        have houter : BoundedCycleInsertion rules anchor P s (pre ++ post) :=
          ih (pre ++ post).length (by omega) s (pre ++ post) hrest (by rfl)
        have hinner : BoundedCycleInsertion rules anchor P v cyc :=
          ih cyc.length (by omega) v cyc hcyc (by rfl)
        rw [hshape]
        exact .insert hpre hcyc hpost houter hinner

#print axioms boundedGraphWalk_ordered_cycle_insertion
#print axioms BoundedCycleInsertion.walk

/-- Exact three-factor composition law for the bounded graph's word
transformer. The two intermediate states are explicit; an insertion
certificate specializes them to the same cycle base vertex. This concerns
the finite bounded graph, not the full unbounded VAS transformer. -/
theorem boundedGraphWalk_three_append_iff {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s t : BoundedState rules anchor P)
    (pre cyc post : List (SplitAction k × BoundedState rules anchor P)) :
    BoundedGraphWalk rules anchor P s (pre ++ cyc ++ post) t ↔
      ∃ u v : BoundedState rules anchor P,
        BoundedGraphWalk rules anchor P s pre u ∧
        BoundedGraphWalk rules anchor P u cyc v ∧
        BoundedGraphWalk rules anchor P v post t := by
  constructor
  · intro h
    obtain ⟨u, hp, htail⟩ :=
      (boundedGraphWalk_append_iff rules anchor P s t pre (cyc ++ post)).mp
        (by simpa only [List.append_assoc] using h)
    obtain ⟨v, hc, hs⟩ :=
      (boundedGraphWalk_append_iff rules anchor P u t cyc post).mp htail
    exact ⟨u, v, hp, hc, hs⟩
  · rintro ⟨u, v, hp, hc, hs⟩
    exact boundedGraphWalk_append rules anchor P
      (boundedGraphWalk_append rules anchor P hp hc) hs

#print axioms boundedGraphWalk_three_append_iff

theorem boundedGraphWalk_iff_ordered_cycle_insertion {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    (s : BoundedState rules anchor P)
    (w : List (SplitAction k × BoundedState rules anchor P)) :
    BoundedGraphWalk rules anchor P s w s ↔
      BoundedCycleInsertion rules anchor P s w :=
  ⟨boundedGraphWalk_ordered_cycle_insertion rules anchor P s w,
    BoundedCycleInsertion.walk rules anchor P⟩

#print axioms boundedGraphWalk_iff_ordered_cycle_insertion

private theorem map_eq_append_factor {α β : Type*} (f : α → β)
    (xs : List α) (u v : List β) (h : xs.map f = u ++ v) :
    ∃ xs₁ xs₂ : List α,
      xs = xs₁ ++ xs₂ ∧ xs₁.map f = u ∧ xs₂.map f = v := by
  refine ⟨xs.take u.length, xs.drop u.length,
    (List.take_append_drop u.length xs).symm, ?_, ?_⟩
  · rw [List.map_take, h]
    simp
  · rw [List.map_drop, h]
    simp

/-- A projected three-piece word factorization of an actual literal-VAS
trace lifts to three actual traces with the complete, unprojected markings
at both intermediate states. In particular, no unbounded coordinate is
discarded by the split. -/
theorem vasRunTrace_projected_three_factor {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {m n : VMarking d k} {trace : List (RunLabel d k)}
    (hrun : VASRunTrace rules m trace n)
    (pre cyc post : List (SplitAction k × BoundedState rules anchor P))
    (hword : trace.map (fun label =>
        (label.1, boundedProject rules anchor P label.2)) =
      pre ++ cyc ++ post) :
    ∃ m₁ m₂ : VMarking d k,
      ∃ tpre tcyc tpost : List (RunLabel d k),
        trace = tpre ++ tcyc ++ tpost ∧
        tpre.map (fun label =>
          (label.1, boundedProject rules anchor P label.2)) = pre ∧
        tcyc.map (fun label =>
          (label.1, boundedProject rules anchor P label.2)) = cyc ∧
        tpost.map (fun label =>
          (label.1, boundedProject rules anchor P label.2)) = post ∧
        VASRunTrace rules m tpre m₁ ∧
        VASRunTrace rules m₁ tcyc m₂ ∧
        VASRunTrace rules m₂ tpost n := by
  let f : RunLabel d k →
      SplitAction k × BoundedState rules anchor P :=
    fun label => (label.1, boundedProject rules anchor P label.2)
  have hword' : trace.map f = pre ++ (cyc ++ post) := by
    simpa only [f, List.append_assoc] using hword
  obtain ⟨tpre, rest, htrace, hpre, hrest⟩ :=
    map_eq_append_factor f trace pre (cyc ++ post) hword'
  obtain ⟨tcyc, tpost, hresttrace, hcyc, hpost⟩ :=
    map_eq_append_factor f rest cyc post hrest
  rw [htrace] at hrun
  obtain ⟨m₁, hrunpre, hrunrest⟩ :=
    vasRunTrace_append_split rules tpre rest hrun
  rw [hresttrace] at hrunrest
  obtain ⟨m₂, hruncyc, hrunpost⟩ :=
    vasRunTrace_append_split rules tcyc tpost hrunrest
  exact ⟨m₁, m₂, tpre, tcyc, tpost,
    by simp [htrace, hresttrace, List.append_assoc],
    hpre, hcyc, hpost, hrunpre, hruncyc, hrunpost⟩

#print axioms vasRunTrace_projected_three_factor

/-- An actual trace ending at `n` has the same bounded projection as the
last state of any graph walk with its exact projected trace labels. This
uses the full actual post-step markings carried by `RunLabel`. -/
theorem vasRunTrace_projected_walk_endpoint {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {m n : VMarking d k} {trace : List (RunLabel d k)}
    (hrun : VASRunTrace rules m trace n)
    {v : BoundedState rules anchor P}
    (hgraph : BoundedGraphWalk rules anchor P
      (boundedProject rules anchor P m)
      (trace.map (fun label =>
        (label.1, boundedProject rules anchor P label.2))) v) :
    boundedProject rules anchor P n = v := by
  induction hrun with
  | nil m =>
      cases hgraph
      rfl
  | cons a hstep htail ih =>
      cases hgraph with
      | cons _ _ htailgraph => exact ih htailgraph

/-- Exact insertion-boundary theorem for a real VAS trace. A closed cycle
in the bounded graph yields two actual intermediate markings with the same
bounded projection `v`; their unbounded coordinates are retained as distinct
full markings, and all three true VAS subtraces are preserved. -/
theorem vasRunTrace_projected_cycle_boundaries {d k : Nat}
    (rules : Fin k → PetriRule d) (anchor : VMarking d k)
    (P : AddSubmonoid (VMarking d k × VMarking d k))
    {m n : VMarking d k} {trace : List (RunLabel d k)}
    (hrun : VASRunTrace rules m trace n)
    (v : BoundedState rules anchor P)
    (pre cyc post : List (SplitAction k × BoundedState rules anchor P))
    (hword : trace.map (fun label =>
        (label.1, boundedProject rules anchor P label.2)) =
      pre ++ cyc ++ post)
    (hpre : BoundedGraphWalk rules anchor P
      (boundedProject rules anchor P m) pre v)
    (hcyc : BoundedGraphWalk rules anchor P v cyc v) :
    ∃ m₁ m₂ : VMarking d k,
      boundedProject rules anchor P m₁ = v ∧
      boundedProject rules anchor P m₂ = v ∧
      ∃ tpre tcyc tpost : List (RunLabel d k),
        trace = tpre ++ tcyc ++ tpost ∧
        tpre.map (fun label =>
          (label.1, boundedProject rules anchor P label.2)) = pre ∧
        tcyc.map (fun label =>
          (label.1, boundedProject rules anchor P label.2)) = cyc ∧
        tpost.map (fun label =>
          (label.1, boundedProject rules anchor P label.2)) = post ∧
        VASRunTrace rules m tpre m₁ ∧
        VASRunTrace rules m₁ tcyc m₂ ∧
        VASRunTrace rules m₂ tpost n := by
  obtain ⟨m₁, m₂, tpre, tcyc, tpost, htrace,
      hmapPre, hmapCyc, hmapPost, hrunPre, hrunCyc, hrunPost⟩ :=
    vasRunTrace_projected_three_factor rules anchor P hrun pre cyc post hword
  have hgraphPre : BoundedGraphWalk rules anchor P
      (boundedProject rules anchor P m)
      (tpre.map (fun label =>
        (label.1, boundedProject rules anchor P label.2))) v := by
    simpa only [hmapPre] using hpre
  have hproj₁ : boundedProject rules anchor P m₁ = v :=
    vasRunTrace_projected_walk_endpoint rules anchor P hrunPre hgraphPre
  have hgraphCyc : BoundedGraphWalk rules anchor P
      (boundedProject rules anchor P m₁)
      (tcyc.map (fun label =>
        (label.1, boundedProject rules anchor P label.2))) v := by
    simpa only [hproj₁, hmapCyc] using hcyc
  have hproj₂ : boundedProject rules anchor P m₂ = v :=
    vasRunTrace_projected_walk_endpoint rules anchor P hrunCyc hgraphCyc
  exact ⟨m₁, m₂, hproj₁, hproj₂, tpre, tcyc, tpost,
    htrace, hmapPre, hmapCyc, hmapPost, hrunPre, hrunCyc, hrunPost⟩

#print axioms vasRunTrace_projected_walk_endpoint
#print axioms vasRunTrace_projected_cycle_boundaries

/-- Exact integer effect of a complete actual split-action trace at one
place. It is computed from the original action labels and retains every
unbounded coordinate. -/
def actualTraceNetEffect {d k : Nat} (rules : Fin k → PetriRule d)
    (trace : List (RunLabel d k)) (z : VPlace d k) : Int :=
  (trace.map (fun label =>
    ((splitActionRule rules label.1).output z : Int) -
      ((splitActionRule rules label.1).input z : Int))).sum

theorem vasRunTrace_netEffect {d k : Nat}
    (rules : Fin k → PetriRule d)
    {m n : VMarking d k} {trace : List (RunLabel d k)}
    (hrun : VASRunTrace rules m trace n) (z : VPlace d k) :
    (n z : Int) = (m z : Int) + actualTraceNetEffect rules trace z := by
  induction hrun with
  | nil m => simp [actualTraceNetEffect]
  | cons a hstep htail ih =>
      have hs := hstep z
      have ht := ih
      simp only [actualTraceNetEffect, List.map_cons, List.sum_cons] at ht ⊢
      omega

#print axioms vasRunTrace_netEffect

#print axioms boundedGraphWalk_append
#print axioms boundedGraphWalk_append_iff
#print axioms boundedGraphWalk_duplicate_factor
#print axioms boundedGraphWalk_extract_cycle
#print axioms boundedGraphWalk_cycleSurgery
#print axioms boundedGraphWalk_simple_mem

end RTA101
