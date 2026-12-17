import RTA101.PetriVASControl

/-! Literal finite-dimensional Petri/VAS encoding of the two-phase control net. -/

namespace RTA101

abbrev VPlace (d k : Nat) := Fin d ⊕ Option (Fin k)
abbrev VMarking (d k : Nat) := VPlace d k → Nat

structure VRule (d k : Nat) where
  input : VMarking d k
  output : VMarking d k

def VFires {d k : Nat} (r : VRule d k)
    (m n : VMarking d k) : Prop :=
  ∃ residual : VMarking d k,
    m = residual + r.input ∧ n = residual + r.output

def DisplacementStep {d k : Nat} (r : VRule d k)
    (m n : VMarking d k) : Prop :=
  ∀ z : VPlace d k,
    (m z : Int) - (r.input z : Int) + (r.output z : Int) = (n z : Int)

theorem vFires_iff_displacement_of_disjoint {d k : Nat}
    (r : VRule d k) (hdisj : ∀ z, r.input z = 0 ∨ r.output z = 0)
    (m n : VMarking d k) :
    VFires r m n ↔ DisplacementStep r m n := by
  constructor
  · rintro ⟨residual, hm, hn⟩ z
    have h₁ := congrArg (fun v : VMarking d k => v z) hm
    have h₂ := congrArg (fun v : VMarking d k => v z) hn
    simp only [Pi.add_apply] at h₁ h₂
    omega
  · intro h
    let residual : VMarking d k := fun z => m z - r.input z
    refine ⟨residual, ?_, ?_⟩
    · funext z
      have hz := h z
      rcases hdisj z with hzero | hzero
      · simp [residual, hzero]
      · simp only [Pi.add_apply]
        dsimp [residual]
        omega
    · funext z
      have hz := h z
      rcases hdisj z with hzero | hzero
      · simp only [Pi.add_apply]
        dsimp [residual]
        omega
      · simp only [Pi.add_apply]
        dsimp [residual]
        omega

def readyVec {d k : Nat} (m : Marking d) : VMarking d k
  | .inl p => m p
  | .inr none => 1
  | .inr (some _) => 0

def busyVec {d k : Nat} (i : Fin k) (m : Marking d) : VMarking d k
  | .inl p => m p
  | .inr none => 0
  | .inr (some j) => if j = i then 1 else 0

def plainVec {d k : Nat} (m : Marking d) : VMarking d k
  | .inl p => m p
  | .inr _ => 0

def startRule {d k : Nat} (rules : Fin k → PetriRule d) (i : Fin k) :
    VRule d k :=
  ⟨readyVec (rules i).input, busyVec i 0⟩

def finishRule {d k : Nat} (rules : Fin k → PetriRule d) (i : Fin k) :
    VRule d k :=
  ⟨busyVec i 0, readyVec (rules i).output⟩

private theorem startRule_disjoint {d k : Nat}
    (rules : Fin k → PetriRule d) (i : Fin k) :
    ∀ z, (startRule rules i).input z = 0 ∨
      (startRule rules i).output z = 0 := by
  intro z
  cases z with
  | inl p => exact Or.inr (by simp [startRule, busyVec])
  | inr o =>
      cases o with
      | none => exact Or.inr (by simp [startRule, busyVec])
      | some j => exact Or.inl (by simp [startRule, readyVec])

private theorem finishRule_disjoint {d k : Nat}
    (rules : Fin k → PetriRule d) (i : Fin k) :
    ∀ z, (finishRule rules i).input z = 0 ∨
      (finishRule rules i).output z = 0 := by
  intro z
  cases z with
  | inl p => exact Or.inl (by simp [finishRule, busyVec])
  | inr o =>
      cases o with
      | none => exact Or.inl (by simp [finishRule, busyVec])
      | some j => exact Or.inr (by simp [finishRule, readyVec])

def VStep {d k : Nat} (rules : Fin k → PetriRule d)
    (x y : VMarking d k) : Prop :=
  ∃ i, VFires (startRule rules i) x y ∨ VFires (finishRule rules i) x y

def DStep {d k : Nat} (rules : Fin k → PetriRule d)
    (x y : VMarking d k) : Prop :=
  ∃ i, DisplacementStep (startRule rules i) x y ∨
    DisplacementStep (finishRule rules i) x y

theorem vStep_iff_dStep {d k : Nat}
    (rules : Fin k → PetriRule d) (x y : VMarking d k) :
    VStep rules x y ↔ DStep rules x y := by
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨i, Or.inl ((vFires_iff_displacement_of_disjoint
          (startRule rules i) (startRule_disjoint rules i) x y).mp h)⟩
    · exact ⟨i, Or.inr ((vFires_iff_displacement_of_disjoint
          (finishRule rules i) (finishRule_disjoint rules i) x y).mp h)⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨i, Or.inl ((vFires_iff_displacement_of_disjoint
          (startRule rules i) (startRule_disjoint rules i) x y).mpr h)⟩
    · exact ⟨i, Or.inr ((vFires_iff_displacement_of_disjoint
          (finishRule rules i) (finishRule_disjoint rules i) x y).mpr h)⟩

def encodePhase {d k : Nat} : Phase d k → VMarking d k
  | .ready m => readyVec m
  | .busy i m => busyVec i m

private theorem start_of_ready {d k : Nat}
    (rules : Fin k → PetriRule d) (i : Fin k) (m : Marking d)
    {y : VMarking d k} (h : VFires (startRule rules i) (readyVec m) y) :
    ∃ residual : Marking d,
      m = residual + (rules i).input ∧ y = busyVec i residual := by
  obtain ⟨u, hs, ht⟩ := h
  let residual : Marking d := fun p => u (.inl p)
  have hm : m = residual + (rules i).input := by
    funext p
    have hp := congrArg (fun z : VMarking d k => z (.inl p)) hs
    simpa [readyVec, startRule, residual, Pi.add_apply] using hp
  have hr : u (.inr none) = 0 := by
    have hp := congrArg (fun z : VMarking d k => z (.inr none)) hs
    simp [readyVec, startRule, Pi.add_apply] at hp
    omega
  have hb (j : Fin k) : u (.inr (some j)) = 0 := by
    have hp := congrArg (fun z : VMarking d k => z (.inr (some j))) hs
    simpa [readyVec, startRule, Pi.add_apply] using hp.symm
  refine ⟨residual, hm, ?_⟩
  funext z
  cases z with
  | inl p =>
      have hp := congrArg (fun z : VMarking d k => z (.inl p)) ht
      simpa [busyVec, startRule, residual, Pi.add_apply] using hp
  | inr o =>
      cases o with
      | none =>
          have hp := congrArg (fun z : VMarking d k => z (.inr none)) ht
          simpa [busyVec, startRule, readyVec, Pi.add_apply, hr] using hp
      | some j =>
          have hp := congrArg (fun z : VMarking d k => z (.inr (some j))) ht
          simpa [busyVec, startRule, Pi.add_apply, hb j] using hp

private theorem finish_of_busy {d k : Nat}
    (rules : Fin k → PetriRule d) (i j : Fin k) (m : Marking d)
    {y : VMarking d k} (h : VFires (finishRule rules j) (busyVec i m) y) :
    i = j ∧ y = readyVec (m + (rules j).output) := by
  obtain ⟨u, hs, ht⟩ := h
  have hij : i = j := by
    have hp := congrArg (fun z : VMarking d k => z (.inr (some j))) hs
    by_contra hne
    have hj : j ≠ i := Ne.symm hne
    simp [busyVec, finishRule, Pi.add_apply, hj] at hp
  have ho (p : Fin d) : u (.inl p) = m p := by
    have hp := congrArg (fun z : VMarking d k => z (.inl p)) hs
    simpa [busyVec, finishRule, Pi.add_apply] using hp.symm
  have hr : u (.inr none) = 0 := by
    have hp := congrArg (fun z : VMarking d k => z (.inr none)) hs
    simpa [busyVec, finishRule, Pi.add_apply] using hp.symm
  have hb (l : Fin k) : u (.inr (some l)) = 0 := by
    have hp := congrArg (fun z : VMarking d k => z (.inr (some l))) hs
    subst i
    by_cases hl : l = j
    · subst l
      simp [busyVec, finishRule, Pi.add_apply] at hp
      omega
    · simpa [busyVec, finishRule, Pi.add_apply, hl] using hp.symm
  refine ⟨hij, ?_⟩
  funext z
  cases z with
  | inl p =>
      have hp := congrArg (fun z : VMarking d k => z (.inl p)) ht
      simpa [readyVec, finishRule, Pi.add_apply, ho p] using hp
  | inr o =>
      cases o with
      | none =>
          have hp := congrArg (fun z : VMarking d k => z (.inr none)) ht
          simpa [readyVec, finishRule, Pi.add_apply, hr] using hp
      | some l =>
          have hp := congrArg (fun z : VMarking d k => z (.inr (some l))) ht
          simpa [readyVec, finishRule, Pi.add_apply, hb l] using hp

theorem controlStep_to_vstep {d k : Nat}
    (rules : Fin k → PetriRule d) {a b : Phase d k}
    (h : ControlStep rules a b) :
    VStep rules (encodePhase a) (encodePhase b) := by
  cases h with
  | start i residual =>
      refine ⟨i, Or.inl ?_⟩
      refine ⟨plainVec residual, ?_, ?_⟩
      · funext z
        cases z with
        | inl p => simp [encodePhase, plainVec, readyVec, startRule, Pi.add_apply]
        | inr o => cases o <;> simp [encodePhase, plainVec, readyVec, startRule, Pi.add_apply]
      · funext z
        cases z with
        | inl p => simp [encodePhase, plainVec, busyVec, startRule, Pi.add_apply]
        | inr o => cases o <;> simp [encodePhase, plainVec, busyVec, startRule, Pi.add_apply]
  | finish i residual =>
      refine ⟨i, Or.inr ?_⟩
      refine ⟨plainVec residual, ?_, ?_⟩
      · funext z
        cases z with
        | inl p => simp [encodePhase, plainVec, busyVec, finishRule, Pi.add_apply]
        | inr o => cases o <;> simp [encodePhase, plainVec, busyVec, finishRule, Pi.add_apply]
      · funext z
        cases z with
        | inl p => simp [encodePhase, plainVec, finishRule, readyVec, Pi.add_apply]
        | inr o => cases o <;> simp [encodePhase, plainVec, finishRule, readyVec, Pi.add_apply]

private theorem no_finish_from_ready {d k : Nat}
    (rules : Fin k → PetriRule d) (i : Fin k) (m : Marking d)
    {y : VMarking d k} :
    ¬ VFires (finishRule rules i) (readyVec m) y := by
  rintro ⟨u, hs, _⟩
  have hp := congrArg (fun z : VMarking d k => z (.inr (some i))) hs
  simp [readyVec, finishRule, busyVec, Pi.add_apply] at hp

private theorem no_start_from_busy {d k : Nat}
    (rules : Fin k → PetriRule d) (i j : Fin k) (m : Marking d)
    {y : VMarking d k} :
    ¬ VFires (startRule rules j) (busyVec i m) y := by
  rintro ⟨u, hs, _⟩
  have hp := congrArg (fun z : VMarking d k => z (.inr none)) hs
  simp [busyVec, startRule, readyVec, Pi.add_apply] at hp

theorem vstep_from_encoded {d k : Nat}
    (rules : Fin k → PetriRule d) (a : Phase d k) {y : VMarking d k}
    (h : VStep rules (encodePhase a) y) :
    ∃ b : Phase d k, y = encodePhase b ∧ ControlStep rules a b := by
  obtain ⟨i, h⟩ := h
  cases a with
  | ready m =>
      rcases h with hstart | hfinish
      · obtain ⟨residual, hm, hy⟩ := start_of_ready rules i m hstart
        subst m
        exact ⟨.busy i residual, hy, .start i residual⟩
      · exact False.elim (no_finish_from_ready rules i m hfinish)
  | busy j m =>
      rcases h with hstart | hfinish
      · exact False.elim (no_start_from_busy rules j i m hstart)
      · obtain ⟨hji, hy⟩ := finish_of_busy rules j i m hfinish
        subst j
        exact ⟨.ready (m + (rules i).output), hy, .finish i m⟩

theorem controlReach_to_vReach {d k : Nat}
    (rules : Fin k → PetriRule d) {a b : Phase d k}
    (h : Reach (ControlStep rules) a b) :
    Reach (VStep rules) (encodePhase a) (encodePhase b) := by
  induction h with
  | refl => exact .refl _
  | tail hprev hstep ih => exact .tail ih (controlStep_to_vstep rules hstep)

theorem vReach_from_encoded {d k : Nat}
    (rules : Fin k → PetriRule d) (a : Phase d k) {y : VMarking d k}
    (h : Reach (VStep rules) (encodePhase a) y) :
    ∃ b : Phase d k,
      y = encodePhase b ∧ Reach (ControlStep rules) a b := by
  induction h with
  | refl => exact ⟨a, rfl, .refl _⟩
  | tail hprev hstep ih =>
      obtain ⟨b, rfl, hb⟩ := ih
      obtain ⟨c, rfl, hc⟩ := vstep_from_encoded rules b hstep
      exact ⟨c, rfl, .tail hb hc⟩

private theorem readyVec_injective {d k : Nat} :
    Function.Injective (readyVec (d := d) (k := k)) := by
  intro m n h
  funext p
  have hp := congrArg (fun z : VMarking d k => z (.inl p)) h
  simpa [readyVec] using hp

theorem controlReach_iff_literalVASReach {d k : Nat}
    (rules : Fin k → PetriRule d) (m n : Marking d) :
    Reach (ControlStep rules) (Phase.ready m) (Phase.ready n) ↔
      Reach (VStep rules) (readyVec m) (readyVec n) := by
  constructor
  · exact controlReach_to_vReach rules
  · intro h
    obtain ⟨b, hb, hreach⟩ := vReach_from_encoded rules (.ready m) h
    cases b with
    | ready n' =>
        have hn : n = n' := readyVec_injective hb
        subst n'
        exact hreach
    | busy i residual =>
        have hp := congrArg (fun z : VMarking d k => z (.inr none)) hb
        simp [encodePhase, readyVec, busyVec] at hp

theorem petriReach_iff_literalVASReach {d k : Nat}
    (rules : Fin k → PetriRule d) (m n : Marking d) :
    Reach (PetriStep rules) m n ↔
      Reach (VStep rules) (readyVec m) (readyVec n) := by
  rw [petriReach_iff_controlReach]
  exact controlReach_iff_literalVASReach rules m n

theorem vReach_iff_dReach {d k : Nat}
    (rules : Fin k → PetriRule d) (x y : VMarking d k) :
    Reach (VStep rules) x y ↔ Reach (DStep rules) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail hprev hstep ih =>
        exact .tail ih ((vStep_iff_dStep rules _ _).mp hstep)
  · intro h
    induction h with
    | refl => exact .refl _
    | tail hprev hstep ih =>
        exact .tail ih ((vStep_iff_dStep rules _ _).mpr hstep)

theorem petriReach_iff_displacementVASReach {d k : Nat}
    (rules : Fin k → PetriRule d) (m n : Marking d) :
    Reach (PetriStep rules) m n ↔
      Reach (DStep rules) (readyVec m) (readyVec n) := by
  rw [petriReach_iff_literalVASReach]
  exact vReach_iff_dReach rules (readyVec m) (readyVec n)

#print axioms petriReach_iff_literalVASReach
#print axioms petriReach_iff_displacementVASReach

end RTA101
