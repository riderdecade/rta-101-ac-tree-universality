import RTA101.FlatEndpoint

/-!
An executable sufficient certificate for all-marking coverage of an explicitly
given finite union of linear sets.  A component supplies a path to its base
and one pump word for each period.  The pump checks at the base; monotonicity
of the literal VAS then makes the word executable after any nonnegative
combination of periods.  This checker is sound but not complete for arbitrary
flat schemes or arbitrary semilinear containment.
-/

namespace RTA101

theorem displacementStep_add {d k : Nat} (r : VRule d k)
    {m n : VMarking d k} (h : DisplacementStep r m n)
    (v : VMarking d k) :
    DisplacementStep r (m + v) (n + v) := by
  intro z
  have hz := h z
  simp only [Pi.add_apply]
  omega

theorem dStep_add {d k : Nat} (rules : Fin k → PetriRule d)
    {m n : VMarking d k} (h : DStep rules m n)
    (v : VMarking d k) :
    DStep rules (m + v) (n + v) := by
  rcases h with ⟨i, h | h⟩
  · exact ⟨i, Or.inl (displacementStep_add _ h v)⟩
  · exact ⟨i, Or.inr (displacementStep_add _ h v)⟩

theorem reach_add {d k : Nat} (rules : Fin k → PetriRule d)
    {m n : VMarking d k} (h : Reach (DStep rules) m n)
    (v : VMarking d k) :
    Reach (DStep rules) (m + v) (n + v) := by
  induction h with
  | refl => exact .refl _
  | tail h hstep ih => exact .tail ih (dStep_add rules hstep v)

theorem reach_pump {d k : Nat} (rules : Fin k → PetriRule d)
    (base period v : VMarking d k)
    (h : Reach (DStep rules) base (base + period))
    (count : Nat) :
    Reach (DStep rules) (base + v) (base + v + count • period) := by
  induction count with
  | zero => simpa using (Reach.refl (R := DStep rules) (base + v))
  | succ count ih =>
      have hstep := reach_add rules h (v + count • period)
      have hsource : base + (v + count • period) =
          base + v + count • period := by abel
      have htarget : (base + period) + (v + count • period) =
          base + v + (count + 1) • period := by
        simp only [succ_nsmul]
        abel
      rw [hsource, htarget] at hstep
      exact Reach.trans ih hstep

structure PumpComponent (d k : Nat) where
  base : VMarking d k
  baseWord : List (SplitAction k)
  pumps : List (VMarking d k × List (SplitAction k))

def pumpSum {d k : Nat} :
    List (VMarking d k × List (SplitAction k)) → List Nat → VMarking d k
  | [], _ => 0
  | _, [] => 0
  | (period, _) :: rest, count :: counts =>
      count • period + pumpSum rest counts

def PumpMember {d k : Nat} (components : List (PumpComponent d k))
    (x : VMarking d k) : Prop :=
  ∃ c ∈ components, ∃ counts : List Nat,
    counts.length = c.pumps.length ∧
      x = c.base + pumpSum c.pumps counts

def checkPumps {d k : Nat} (rules : Fin k → PetriRule d)
    (base : VMarking d k) :
    List (VMarking d k × List (SplitAction k)) → Bool
  | [] => true
  | (period, word) :: rest =>
      decide (evalFixedWord? rules word base = some (base + period)) &&
        checkPumps rules base rest

def checkPumpComponent {d k : Nat} (rules : Fin k → PetriRule d)
    (start : VMarking d k) (c : PumpComponent d k) : Bool :=
  decide (evalFixedWord? rules c.baseWord start = some c.base) &&
    checkPumps rules c.base c.pumps

def checkPumpCoverage {d k : Nat} (rules : Fin k → PetriRule d)
    (start : VMarking d k) : List (PumpComponent d k) → Bool
  | [] => true
  | c :: cs => checkPumpComponent rules start c &&
      checkPumpCoverage rules start cs

def PumpCertificate {d k : Nat} (rules : Fin k → PetriRule d)
    (start : VMarking d k)
    (components : List (PumpComponent d k)) : Prop :=
  ∀ c ∈ components,
    FixedWordRun rules c.baseWord start c.base ∧
      ∀ pw ∈ c.pumps,
        FixedWordRun rules pw.2 c.base (c.base + pw.1)

theorem checkPumps_iff {d k : Nat} (rules : Fin k → PetriRule d)
    (base : VMarking d k)
    (pumps : List (VMarking d k × List (SplitAction k))) :
    checkPumps rules base pumps = true ↔
      ∀ pw ∈ pumps,
        FixedWordRun rules pw.2 base (base + pw.1) := by
  induction pumps with
  | nil => simp [checkPumps]
  | cons pw rest ih =>
      rcases pw with ⟨period, word⟩
      constructor
      · intro h q hq
        simp only [checkPumps, Bool.and_eq_true] at h
        have hb : decide (evalFixedWord? rules word base =
            some (base + period)) = true :=
          h.1
        have hr : checkPumps rules base rest = true :=
          h.2
        rcases List.mem_cons.mp hq with rfl | hrest
        · exact (evalFixedWord?_eq_some_iff rules word base (base + period)).mp
            (of_decide_eq_true hb)
        · exact ih.mp hr q hrest
      · intro h
        simp only [checkPumps, Bool.and_eq_true]
        constructor
        · apply decide_eq_true
          exact (evalFixedWord?_eq_some_iff rules word base (base + period)).mpr
            (h (period, word) (by simp))
        · apply ih.mpr
          intro q hq
          exact h q (by simp [hq])

theorem checkPumpCoverage_iff_certificate {d k : Nat}
    (rules : Fin k → PetriRule d) (start : VMarking d k)
    (components : List (PumpComponent d k)) :
    checkPumpCoverage rules start components = true ↔
      PumpCertificate rules start components := by
  induction components with
  | nil => simp [checkPumpCoverage, PumpCertificate]
  | cons c cs ih =>
      constructor
      · intro h q hq
        simp only [checkPumpCoverage, Bool.and_eq_true] at h
        obtain ⟨hc, hcs⟩ := h
        simp only [checkPumpComponent, Bool.and_eq_true] at hc
        obtain ⟨hb, hp⟩ := hc
        rcases List.mem_cons.mp hq with rfl | hrest
        · exact ⟨(evalFixedWord?_eq_some_iff rules q.baseWord start q.base).mp
            (of_decide_eq_true hb),
            (checkPumps_iff rules q.base q.pumps).mp hp⟩
        · exact (ih.mp hcs) q hrest
      · intro h
        simp only [checkPumpCoverage, Bool.and_eq_true]
        constructor
        · simp only [checkPumpComponent, Bool.and_eq_true]
          constructor
          · apply decide_eq_true
            exact (evalFixedWord?_eq_some_iff rules c.baseWord start c.base).mpr
              (h c (by simp)).1
          · exact (checkPumps_iff rules c.base c.pumps).mpr (h c (by simp)).2
        · apply ih.mpr
          intro q hq
          exact h q (by simp [hq])

theorem checkPumps_sound {d k : Nat} (rules : Fin k → PetriRule d)
    (base : VMarking d k)
    (pumps : List (VMarking d k × List (SplitAction k)))
    (h : checkPumps rules base pumps = true) :
    ∀ pw ∈ pumps,
      Reach (DStep rules) base (base + pw.1) := by
  induction pumps with
  | nil => simp
  | cons pw rest ih =>
      rcases pw with ⟨period, word⟩
      simp only [checkPumps, Bool.and_eq_true] at h
      intro pw hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact fixedWordRun_reach rules
          ((evalFixedWord?_eq_some_iff rules word base (base + period)).mp
            (of_decide_eq_true h.1))
      · exact ih h.2 pw hp

theorem pumpSum_reach {d k : Nat} (rules : Fin k → PetriRule d)
    (base v : VMarking d k)
    (pumps : List (VMarking d k × List (SplitAction k)))
    (h : ∀ pw ∈ pumps, Reach (DStep rules) base (base + pw.1))
    (counts : List Nat) (hlen : counts.length = pumps.length) :
    Reach (DStep rules) (base + v)
      (base + v + pumpSum pumps counts) := by
  induction pumps generalizing v counts with
  | nil => simpa [pumpSum] using
      (Reach.refl (R := DStep rules) (base + v))
  | cons pw rest ih =>
      cases counts with
      | nil => simp at hlen
      | cons count counts =>
          rcases pw with ⟨period, word⟩
          have hperiod : Reach (DStep rules) base (base + period) :=
            h (period, word) (by simp)
          have hrest : ∀ pw ∈ rest,
              Reach (DStep rules) base (base + pw.1) := by
            intro pw hp
            exact h pw (by simp [hp])
          have hlen' : counts.length = rest.length := by simpa using hlen
          have hfirst := reach_pump rules base period v hperiod count
          have htail := ih (v + count • period) hrest counts hlen'
          have hmid : base + (v + count • period) =
              base + v + count • period := by abel
          rw [hmid] at htail
          have hfinal : base + v + count • period +
              pumpSum rest counts =
              base + v + pumpSum ((period, word) :: rest) (count :: counts) := by
            simp only [pumpSum]
            abel
          rw [hfinal] at htail
          exact Reach.trans hfirst htail

theorem checkPumpCoverage_sound {d k : Nat}
    (rules : Fin k → PetriRule d) (start : VMarking d k)
    (components : List (PumpComponent d k))
    (h : checkPumpCoverage rules start components = true) :
    ∀ x, PumpMember components x →
      Reach (DStep rules) start x := by
  intro x hx
  obtain ⟨c, hc, counts, hlen, rfl⟩ := hx
  induction components with
  | nil => simp at hc
  | cons first rest ih =>
      simp only [checkPumpCoverage, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [checkPumpComponent, Bool.and_eq_true] at h
        have hbase := fixedWordRun_reach rules
          ((evalFixedWord?_eq_some_iff rules c.baseWord start c.base).mp
            (of_decide_eq_true h.1.1))
        have hpumps := checkPumps_sound rules c.base c.pumps h.1.2
        have hspan := pumpSum_reach rules c.base 0 c.pumps
          hpumps counts hlen
        simpa using Reach.trans hbase hspan
      · exact ih h.2 hc

#print axioms displacementStep_add
#print axioms reach_pump
#print axioms checkPumps_iff
#print axioms checkPumpCoverage_iff_certificate
#print axioms checkPumps_sound
#print axioms pumpSum_reach
#print axioms checkPumpCoverage_sound

end RTA101
