import RTA101.ReverseTarget

/-!
The literal one-start-place Petri net for a finite target choice. This first
module proves that every abstract initialized run has a concrete Petri run.
The reverse direction additionally needs a nonempty-input invariant for the
original rules, so the root cannot run before selecting a target.
-/

namespace RTA101

def initMarking {d : Nat} (b : Nat) (m : Marking d) : Marking (d + 1) :=
  Fin.cases b m

def initStart (d : Nat) : Marking (d + 1) :=
  initMarking 1 0

def initSelected {d : Nat} (m : Marking d) : Marking (d + 1) :=
  initMarking 0 m

def initLiftRule {d : Nat} (r : PetriRule d) : PetriRule (d + 1) :=
  ⟨initMarking 0 r.input, initMarking 0 r.output⟩

def initChooseRule {d : Nat} (target : Marking d) : PetriRule (d + 1) :=
  ⟨initStart d, initSelected target⟩

def initRuleAt {d k t : Nat} (rules : Fin k → PetriRule d)
    (targets : Fin t → Marking d) : Fin (k + t) → PetriRule (d + 1) :=
  Fin.addCases (fun i => initLiftRule (rules i))
    (fun j => initChooseRule (targets j))

def encodeInitialized {d : Nat} : Initialized d → Marking (d + 1)
  | .start => initStart d
  | .selected m => initSelected m

theorem initMarking_add {d : Nat} (b c : Nat)
    (m n : Marking d) :
    initMarking (b + c) (m + n) =
      initMarking b m + initMarking c n := by
  funext p
  cases p using Fin.cases with
  | zero => rfl
  | succ i => rfl

theorem initFires_lift {d : Nat} (r : PetriRule d)
    {m n : Marking d} (h : Fires r m n) :
    Fires (initLiftRule r) (initSelected m) (initSelected n) := by
  obtain ⟨residual, hm, hn⟩ := h
  refine ⟨initSelected residual, ?_, ?_⟩
  · calc
      initSelected m = initSelected (residual + r.input) :=
        congrArg initSelected hm
      _ = initSelected residual + (initLiftRule r).input := by
        simpa [initSelected, initLiftRule] using
          (initMarking_add 0 0 residual r.input)
  · calc
      initSelected n = initSelected (residual + r.output) :=
        congrArg initSelected hn
      _ = initSelected residual + (initLiftRule r).output := by
        simpa [initSelected, initLiftRule] using
          (initMarking_add 0 0 residual r.output)

theorem initFires_choose {d : Nat} (target : Marking d) :
    Fires (initChooseRule target) (initStart d) (initSelected target) := by
  refine ⟨0, ?_, ?_⟩ <;> simp [initChooseRule]

theorem initStep_to_petriStep {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d)
    {x y : Initialized d} (h : InitStep rules targets x y) :
    PetriStep (initRuleAt rules targets)
      (encodeInitialized x) (encodeInitialized y) := by
  cases h with
  | choose j =>
      exact ⟨Fin.natAdd k j, by
        simpa [initRuleAt, encodeInitialized] using
          initFires_choose (targets j)⟩
  | run hrun =>
      obtain ⟨i, hi⟩ := hrun
      exact ⟨Fin.castAdd t i, by
        simpa [initRuleAt, encodeInitialized] using
          initFires_lift (rules i) hi⟩

theorem initializedReach_to_initPetriReach {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d)
    {x y : Initialized d} (h : Reach (InitStep rules targets) x y) :
    Reach (PetriStep (initRuleAt rules targets))
      (encodeInitialized x) (encodeInitialized y) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih =>
      exact .tail ih (initStep_to_petriStep rules targets hstep)

theorem initFires_lift_iff {d : Nat} (r : PetriRule d)
    (m n : Marking d) :
    Fires (initLiftRule r) (initSelected m) (initSelected n) ↔
      Fires r m n := by
  constructor
  · rintro ⟨residual, hm, hn⟩
    refine ⟨(fun i => residual i.succ), ?_, ?_⟩
    · funext i
      have hi := congrFun hm i.succ
      simpa [initSelected, initLiftRule, initMarking, Pi.add_apply] using hi
    · funext i
      have hi := congrFun hn i.succ
      simpa [initSelected, initLiftRule, initMarking, Pi.add_apply] using hi
  · exact initFires_lift r

theorem initFires_choose_from_start {d : Nat}
    (target : Marking d) {n : Marking (d + 1)}
    (h : Fires (initChooseRule target) (initStart d) n) :
    n = initSelected target := by
  obtain ⟨residual, hm, hn⟩ := h
  have hzero : residual = 0 := by
    funext p
    have hp := congrFun hm p
    simp [initChooseRule, Pi.add_apply] at hp
    simp only [Pi.zero_apply]
    omega
  subst residual
  simpa [initChooseRule] using hn

theorem initFires_choose_from_selected_false {d : Nat}
    (m target : Marking d) (n : Marking (d + 1)) :
    ¬ Fires (initChooseRule target) (initSelected m) n := by
  rintro ⟨residual, hm, _⟩
  have hzero := congrFun hm (0 : Fin (d + 1))
  simp [initSelected, initChooseRule, initStart,
    initMarking, Pi.add_apply] at hzero

theorem initFires_lift_from_start_false {d : Nat}
    (r : PetriRule d) (hpositive : ∃ p, 0 < r.input p)
    (n : Marking (d + 1)) :
    ¬ Fires (initLiftRule r) (initStart d) n := by
  rintro ⟨residual, hm, _⟩
  obtain ⟨p, hp⟩ := hpositive
  have hcoord := congrFun hm p.succ
  simp [initStart, initLiftRule, initMarking, Pi.add_apply] at hcoord
  omega

theorem initPetriStep_from_start {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d)
    (hpositive : ∀ i, ∃ p, 0 < (rules i).input p)
    {n : Marking (d + 1)}
    (h : PetriStep (initRuleAt rules targets) (initStart d) n) :
    ∃ j : Fin t, n = initSelected (targets j) := by
  obtain ⟨i, hi⟩ := h
  cases i using Fin.addCases with
  | left i =>
      have hf : Fires (initLiftRule (rules i)) (initStart d) n := by
        simpa [initRuleAt] using hi
      exact False.elim (initFires_lift_from_start_false (rules i)
        (hpositive i) n hf)
  | right j =>
      refine ⟨j, ?_⟩
      apply initFires_choose_from_start (targets j)
      simpa [initRuleAt] using hi

theorem initPetriStep_from_selected {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d)
    (m : Marking d) {n : Marking (d + 1)}
    (h : PetriStep (initRuleAt rules targets) (initSelected m) n) :
    ∃ m' : Marking d, n = initSelected m' ∧ PetriStep rules m m' := by
  obtain ⟨i, hi⟩ := h
  cases i using Fin.addCases with
  | left i =>
      obtain ⟨residual, hm, hn⟩ :
          Fires (initLiftRule (rules i)) (initSelected m) n := by
        simpa [initRuleAt] using hi
      let m' : Marking d := fun p => n p.succ
      have hn' : n = initSelected m' := by
        funext p
        cases p using Fin.cases with
        | zero =>
            have hb := congrFun hm (0 : Fin (d + 1))
            have hb' := congrFun hn (0 : Fin (d + 1))
            simp [initSelected, initLiftRule, initMarking,
              Pi.add_apply] at hb hb' ⊢
            omega
        | succ p => rfl
      refine ⟨m', hn', i, ?_⟩
      rw [hn'] at hi
      exact (initFires_lift_iff (rules i) m m').mp (by
        simpa [initRuleAt] using hi)
  | right j =>
      have hf : Fires (initChooseRule (targets j)) (initSelected m) n := by
        simpa [initRuleAt] using hi
      exact False.elim (initFires_choose_from_selected_false m (targets j) n hf)

theorem initStart_ne_selected {d : Nat} (m : Marking d) :
    initStart d ≠ initSelected m := by
  intro h
  have hb := congrFun h (0 : Fin (d + 1))
  simp [initStart, initSelected, initMarking] at hb

theorem initPetriReach_from_start {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d)
    (hpositive : ∀ i, ∃ p, 0 < (rules i).input p)
    (n : Marking (d + 1)) :
    Reach (PetriStep (initRuleAt rules targets)) (initStart d) n ↔
      n = initStart d ∨
        ∃ j : Fin t, ∃ m : Marking d,
          n = initSelected m ∧ Reach (PetriStep rules) (targets j) m := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail hprev hstep ih =>
        rcases ih with hstart | ⟨j, m, hm, hreach⟩
        · subst hstart
          obtain ⟨j, hj⟩ := initPetriStep_from_start rules targets
            hpositive hstep
          exact Or.inr ⟨j, targets j, hj, Reach.refl _⟩
        · subst hm
          obtain ⟨m', hm', hstep'⟩ :=
            initPetriStep_from_selected rules targets m hstep
          exact Or.inr ⟨j, m', hm', Reach.tail hreach hstep'⟩
  · rintro (rfl | ⟨j, m, rfl, hreach⟩)
    · exact Reach.refl _
    · have hh := (initialized_reach_iff rules targets m).mpr ⟨j, hreach⟩
      simpa [encodeInitialized] using
        (initializedReach_to_initPetriReach rules targets hh)

theorem initPetriReach_selected_iff {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d)
    (hpositive : ∀ i, ∃ p, 0 < (rules i).input p)
    (m : Marking d) :
    Reach (PetriStep (initRuleAt rules targets))
      (initStart d) (initSelected m) ↔
        ∃ j : Fin t, Reach (PetriStep rules) (targets j) m := by
  rw [initPetriReach_from_start rules targets hpositive]
  constructor
  · rintro (h | ⟨j, m', hm', hreach⟩)
    · exact False.elim ((initStart_ne_selected m) h.symm)
    · have heq : m' = m := by
        funext p
        have hp := congrFun hm' p.succ
        simpa [initSelected, initMarking] using hp.symm
      subst m'
      exact ⟨j, hreach⟩
  · rintro ⟨j, hreach⟩
    exact Or.inr ⟨j, m, rfl, hreach⟩

theorem initPetriReach_selected_iff_initialized {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d)
    (hpositive : ∀ i, ∃ p, 0 < (rules i).input p)
    (m : Marking d) :
    Reach (PetriStep (initRuleAt rules targets))
      (initStart d) (initSelected m) ↔
      Reach (InitStep rules targets) .start (.selected m) := by
  rw [initPetriReach_selected_iff rules targets hpositive]
  exact (initialized_reach_iff rules targets m).symm

theorem initDisplacementReach_selected_iff {d k t : Nat}
    (rules : Fin k → PetriRule d) (targets : Fin t → Marking d)
    (hpositive : ∀ i, ∃ p, 0 < (rules i).input p)
    (m : Marking d) :
    Reach (DStep (initRuleAt rules targets))
      (readyVec (initStart d)) (readyVec (initSelected m)) ↔
        ∃ j : Fin t, Reach (PetriStep rules) (targets j) m := by
  exact (petriReach_iff_displacementVASReach
    (initRuleAt rules targets) (initStart d) (initSelected m)).symm.trans
      (initPetriReach_selected_iff rules targets hpositive m)

#print axioms initMarking_add
#print axioms initStep_to_petriStep
#print axioms initializedReach_to_initPetriReach
#print axioms initPetriReach_selected_iff
#print axioms initDisplacementReach_selected_iff

end RTA101
