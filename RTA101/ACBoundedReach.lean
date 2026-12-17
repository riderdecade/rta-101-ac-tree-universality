import RTA101.ACFiniteTest

/-!
Computable finite-state primitives for the AC-root Petri test. A concrete
finite rule list can be supplied after choosing the available tags and states.
-/

namespace RTA101

def firesBool {d : Nat} (r : PetriRule d)
    (m n : Marking d) : Bool :=
  decide (∀ p : Fin d, r.input p ≤ m p) &&
    decide (n = fun p => m p - r.input p + r.output p)

theorem firesBool_eq_true_iff {d : Nat} (r : PetriRule d)
    (m n : Marking d) :
    firesBool r m n = true ↔ Fires r m n := by
  constructor
  · intro h
    have hpair :
        (∀ p : Fin d, r.input p ≤ m p) ∧
          n = (fun p => m p - r.input p + r.output p) := by
      simpa [firesBool] using h
    refine ⟨fun p => m p - r.input p, ?_, ?_⟩
    · funext p
      have hp := hpair.1 p
      simp [Pi.add_apply]
      omega
    · funext p
      have hn := congrFun hpair.2 p
      simpa [Pi.add_apply] using hn
  · rintro ⟨residual, hm, hn⟩
    have hinput : ∀ p : Fin d, r.input p ≤ m p := by
      intro p
      have hp := congrFun hm p
      simp only [Pi.add_apply] at hp
      omega
    have houtput : n = fun p => m p - r.input p + r.output p := by
      funext p
      have hp := congrFun hm p
      have hq := congrFun hn p
      simp only [Pi.add_apply] at hp hq
      omega
    simpa [firesBool] using And.intro hinput houtput

def petriStepBool {d k : Nat} (rules : Fin k → PetriRule d)
    (m n : Marking d) : Bool :=
  (List.finRange k).any fun i => firesBool (rules i) m n

theorem petriStepBool_eq_true_iff {d k : Nat}
    (rules : Fin k → PetriRule d) (m n : Marking d) :
    petriStepBool rules m n = true ↔ PetriStep rules m n := by
  simp [petriStepBool, PetriStep, firesBool_eq_true_iff]

def boundedUniverse (d bound : Nat) : Finset (Marking d) :=
  (Finset.univ : Finset (Fin d → Fin (bound + 1))).image
    (fun f p => (f p).val)

theorem mem_boundedUniverse_of_totalMass_le {d bound : Nat}
    (m : Marking d) (hm : totalMass m ≤ bound) :
    m ∈ boundedUniverse d bound := by
  let f : Fin d → Fin (bound + 1) := fun p => ⟨m p, by
    have hp : m p ≤ totalMass m := by
      exact Finset.single_le_sum
        (fun i hi => Nat.zero_le _) (Finset.mem_univ p)
    omega⟩
  apply Finset.mem_image.mpr
  refine ⟨f, Finset.mem_univ f, ?_⟩
  funext p
  rfl

def boundedClosureStep {d k : Nat} (rules : Fin k → PetriRule d)
    (bound : Nat) (seen : Finset (Marking d)) : Finset (Marking d) :=
  seen ∪ (boundedUniverse d bound).filter
    (fun n => ∃ m ∈ seen, petriStepBool rules m n = true)

def boundedClosure {d k : Nat} (rules : Fin k → PetriRule d)
    (bound : Nat) (start : Marking d) : Nat → Finset (Marking d)
  | 0 => {start}
  | fuel + 1 => boundedClosureStep rules bound (boundedClosure rules bound start fuel)

def boundedReachBool {d k : Nat} (rules : Fin k → PetriRule d)
    (start target : Marking d) : Bool :=
  decide (target ∈ boundedClosure rules (totalMass start) start
    ((boundedUniverse d (totalMass start)).card))

theorem boundedClosureStep_sound {d k : Nat}
    (rules : Fin k → PetriRule d) (bound : Nat)
    (start : Marking d) (seen : Finset (Marking d))
    (hseen : ∀ m ∈ seen, Reach (PetriStep rules) start m)
    {n : Marking d} (hn : n ∈ boundedClosureStep rules bound seen) :
    Reach (PetriStep rules) start n := by
  rcases Finset.mem_union.mp hn with hold | hnew
  · exact hseen n hold
  · obtain ⟨_, m, hm, hstep⟩ := Finset.mem_filter.mp hnew
    exact Reach.tail (hseen m hm)
      ((petriStepBool_eq_true_iff rules m n).mp hstep)

theorem boundedClosure_sound {d k : Nat}
    (rules : Fin k → PetriRule d) (start : Marking d)
    (fuel : Nat) {n : Marking d}
    (hn : n ∈ boundedClosure rules (totalMass start) start fuel) :
    Reach (PetriStep rules) start n := by
  induction fuel generalizing n with
  | zero =>
      have h : n = start := by simpa [boundedClosure] using hn
      subst n
      exact Reach.refl _
  | succ fuel ih =>
      exact boundedClosureStep_sound rules (totalMass start) start
        (boundedClosure rules (totalMass start) start fuel)
        (fun m hm => ih hm) (by simpa [boundedClosure] using hn)

theorem boundedReachBool_sound {d k : Nat}
    (rules : Fin k → PetriRule d) (start target : Marking d)
    (h : boundedReachBool rules start target = true) :
    Reach (PetriStep rules) start target := by
  apply boundedClosure_sound rules start
    ((boundedUniverse d (totalMass start)).card)
  simpa [boundedReachBool] using h

theorem petriStep_totalMass_le {d k : Nat}
    (rules : Fin k → PetriRule d)
    (hdec : ∀ i, totalMass (rules i).output ≤ totalMass (rules i).input)
    {m n : Marking d} (h : PetriStep rules m n) :
    totalMass n ≤ totalMass m := by
  obtain ⟨i, hi⟩ := h
  exact fires_totalMass_le (hdec i) hi

theorem petriReach_totalMass_le {d k : Nat}
    (rules : Fin k → PetriRule d)
    (hdec : ∀ i, totalMass (rules i).output ≤ totalMass (rules i).input)
    {m n : Marking d} (h : Reach (PetriStep rules) m n) :
    totalMass n ≤ totalMass m := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih =>
      exact (petriStep_totalMass_le rules hdec hstep).trans ih

theorem boundedClosure_subset_universe {d k : Nat}
    (rules : Fin k → PetriRule d) (start : Marking d) (fuel : Nat) :
    boundedClosure rules (totalMass start) start fuel ⊆
      boundedUniverse d (totalMass start) := by
  induction fuel with
  | zero =>
      intro n hn
      have h : n = start := by simpa [boundedClosure] using hn
      subst n
      exact mem_boundedUniverse_of_totalMass_le start (le_refl _)
  | succ fuel ih =>
      intro n hn
      have hmem : n ∈ boundedClosure rules (totalMass start) start fuel ∨
          n ∈ boundedUniverse d (totalMass start) ∧
            ∃ m ∈ boundedClosure rules (totalMass start) start fuel,
              petriStepBool rules m n = true := by
        simpa [boundedClosure, boundedClosureStep] using hn
      rcases hmem with
        hold | hnew
      · exact ih hold
      · exact hnew.1

theorem boundedClosure_mono_succ {d k : Nat}
    (rules : Fin k → PetriRule d) (start : Marking d) (fuel : Nat) :
    boundedClosure rules (totalMass start) start fuel ⊆
      boundedClosure rules (totalMass start) start (fuel + 1) := by
  intro n hn
  exact Finset.mem_union.mpr (Or.inl hn)

theorem boundedClosure_fixed_step {d k : Nat}
    (rules : Fin k → PetriRule d) (start : Marking d) (fuel : Nat)
    (h : boundedClosure rules (totalMass start) start fuel =
      boundedClosure rules (totalMass start) start (fuel + 1)) :
    boundedClosure rules (totalMass start) start (fuel + 1) =
      boundedClosure rules (totalMass start) start (fuel + 2) := by
  change boundedClosureStep rules (totalMass start)
      (boundedClosure rules (totalMass start) start fuel) =
    boundedClosureStep rules (totalMass start)
      (boundedClosure rules (totalMass start) start (fuel + 1))
  exact congrArg (boundedClosureStep rules (totalMass start)) h

theorem boundedClosure_exists_stable {d k : Nat}
    (rules : Fin k → PetriRule d) (start : Marking d) :
    ∃ fuel ≤ (boundedUniverse d (totalMass start)).card,
      boundedClosure rules (totalMass start) start fuel =
        boundedClosure rules (totalMass start) start (fuel + 1) := by
  let K := (boundedUniverse d (totalMass start)).card
  by_contra h
  push_neg at h
  have hstrict (fuel : Nat) (hfuel : fuel ≤ K) :
      (boundedClosure rules (totalMass start) start fuel).card <
        (boundedClosure rules (totalMass start) start (fuel + 1)).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨boundedClosure_mono_succ rules start fuel, h fuel hfuel⟩
  have hgrowth (fuel : Nat) (hfuel : fuel ≤ K + 1) :
      fuel + 1 ≤ (boundedClosure rules (totalMass start) start fuel).card := by
    induction fuel with
    | zero => simp [boundedClosure]
    | succ fuel ih =>
        have hprev := ih (by omega)
        have hnext := hstrict fuel (by omega)
        omega
  have hlarge := hgrowth (K + 1) (le_refl _)
  have hsmall :
      (boundedClosure rules (totalMass start) start (K + 1)).card ≤ K := by
    exact Finset.card_le_card (boundedClosure_subset_universe rules start (K + 1))
  omega

theorem boundedClosure_stable_at_bound {d k : Nat}
    (rules : Fin k → PetriRule d) (start : Marking d) :
    boundedClosure rules (totalMass start) start
      ((boundedUniverse d (totalMass start)).card) =
    boundedClosure rules (totalMass start) start
      ((boundedUniverse d (totalMass start)).card + 1) := by
  obtain ⟨fuel, hfuel, hstable⟩ := boundedClosure_exists_stable rules start
  have hstay (extra : Nat) :
      boundedClosure rules (totalMass start) start (fuel + extra) =
        boundedClosure rules (totalMass start) start fuel := by
    induction extra with
    | zero => simp
    | succ extra ih =>
        calc
          boundedClosure rules (totalMass start) start (fuel + (extra + 1)) =
              boundedClosure rules (totalMass start) start ((fuel + extra) + 1) := by congr 1
          _ = boundedClosureStep rules (totalMass start)
              (boundedClosure rules (totalMass start) start (fuel + extra)) := rfl
          _ = boundedClosureStep rules (totalMass start)
              (boundedClosure rules (totalMass start) start fuel) := by rw [ih]
          _ = boundedClosure rules (totalMass start) start (fuel + 1) := rfl
          _ = boundedClosure rules (totalMass start) start fuel := hstable.symm
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  rw [hextra]
  simpa only [Nat.add_assoc] using (hstay extra).trans (hstay (extra + 1)).symm

theorem boundedClosure_start_mem {d k : Nat}
    (rules : Fin k → PetriRule d) (start : Marking d) (fuel : Nat) :
    start ∈ boundedClosure rules (totalMass start) start fuel := by
  induction fuel with
  | zero => simp [boundedClosure]
  | succ fuel ih => exact boundedClosure_mono_succ rules start fuel ih

theorem boundedClosure_final_step_closed {d k : Nat}
    (rules : Fin k → PetriRule d) (start : Marking d)
    (hdec : ∀ i, totalMass (rules i).output ≤ totalMass (rules i).input)
    {m n : Marking d}
    (hm : m ∈ boundedClosure rules (totalMass start) start
      ((boundedUniverse d (totalMass start)).card))
    (hstep : PetriStep rules m n) :
    n ∈ boundedClosure rules (totalMass start) start
      ((boundedUniverse d (totalMass start)).card) := by
  let K := (boundedUniverse d (totalMass start)).card
  have hreach : Reach (PetriStep rules) start n :=
    Reach.tail (boundedClosure_sound rules start K hm) hstep
  have hmass : totalMass n ≤ totalMass start :=
    petriReach_totalMass_le rules hdec hreach
  have hnnext : n ∈ boundedClosure rules (totalMass start) start (K + 1) := by
    change n ∈ boundedClosureStep rules (totalMass start)
      (boundedClosure rules (totalMass start) start K)
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_filter.mpr
    exact ⟨mem_boundedUniverse_of_totalMass_le n hmass,
      ⟨m, hm, (petriStepBool_eq_true_iff rules m n).mpr hstep⟩⟩
  have hstable := boundedClosure_stable_at_bound rules start
  exact hstable.symm ▸ hnnext

theorem boundedReachBool_complete {d k : Nat}
    (rules : Fin k → PetriRule d) (start target : Marking d)
    (hdec : ∀ i, totalMass (rules i).output ≤ totalMass (rules i).input)
    (h : Reach (PetriStep rules) start target) :
    boundedReachBool rules start target = true := by
  let K := (boundedUniverse d (totalMass start)).card
  have hmem : target ∈ boundedClosure rules (totalMass start) start K := by
    induction h with
    | refl => exact boundedClosure_start_mem rules start K
    | tail hprev hstep ih =>
        exact boundedClosure_final_step_closed rules start hdec ih hstep
  simpa [boundedReachBool, K] using hmem

theorem boundedReachBool_correct {d k : Nat}
    (rules : Fin k → PetriRule d) (start target : Marking d)
    (hdec : ∀ i, totalMass (rules i).output ≤ totalMass (rules i).input) :
    boundedReachBool rules start target = true ↔
      Reach (PetriStep rules) start target := by
  exact ⟨boundedReachBool_sound rules start target,
    boundedReachBool_complete rules start target hdec⟩

private def oneTokenContract : PetriRule 1 :=
  ⟨fun _ => 1, fun _ => 0⟩

#eval boundedReachBool (fun _ : Fin 1 => oneTokenContract)
  (fun _ : Fin 1 => 2) (fun _ : Fin 1 => 0)
#eval boundedReachBool (fun _ : Fin 1 => oneTokenContract)
  (fun _ : Fin 1 => 2) (fun _ : Fin 1 => 3)

#print axioms firesBool_eq_true_iff
#print axioms petriStepBool_eq_true_iff
#print axioms mem_boundedUniverse_of_totalMass_le
#print axioms boundedReachBool_sound
#print axioms boundedReachBool_correct
#print axioms boundedReachBool
#print axioms boundedUniverse

end RTA101
