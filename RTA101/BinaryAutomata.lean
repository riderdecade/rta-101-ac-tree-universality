import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Binary derivatives of predicates on tuples of naturals. A state represents
a residual predicate, and reading a digit substitutes b + 2*x. The finite
closure algorithm explores reachable derivatives only. Finiteness of the
whole state space is used solely in the termination proof.
-/

namespace RTA101.Binary

variable {σ ι κ : Type}

abbrev Bits (ι : Type) := ι → Fin 2

def appendBit (b : Bits ι) (x : ι → Nat) : ι → Nat :=
  fun i => (b i).val + 2 * x i

structure Machine {ι : Type} (P : (ι → Nat) → Prop) where
  State : Type
  [finite : Finite State]
  [eqDec : DecidableEq State]
  seed : State
  step : State → Bits ι → State
  pred : State → (ι → Nat) → Prop
  final : ∀ s, Decidable (pred s (fun _ => 0))
  initial : ∀ x, pred seed x ↔ P x
  deriv : ∀ s b x, pred (step s b) x ↔ pred s (appendBit b x)

attribute [instance] Machine.finite Machine.eqDec

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Reachable subset together with a closure and an induction principle. -/
private def explore [Finite σ] [DecidableEq σ]
    (δ : σ → Bits ι → σ) (s : Finset σ) :
    {t : Finset σ // s ⊆ t ∧ (∀ q ∈ t, ∀ b, δ q b ∈ t) ∧
      ∀ P : σ → Prop, (∀ q ∈ s, P q) → (∀ q, P q → ∀ b, P (δ q b)) →
        ∀ q ∈ t, P q} := by
  let u := s ∪ s.biUnion fun q => Finset.univ.image (δ q)
  have sub : s ⊆ u := Finset.subset_union_left
  by_cases h : u ⊆ s
  · refine ⟨s, le_rfl, ?_, fun _ hs _ => hs⟩
    intro q hq b
    exact h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨q, hq, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩))
  · let t := explore δ u
    refine ⟨t.val, sub.trans t.property.1, t.property.2.1, ?_⟩
    intro P hs step
    apply t.property.2.2 P _ step
    intro q hq
    rcases Finset.mem_union.mp hq with old | fresh
    · exact hs q old
    obtain ⟨q', hq', h⟩ := Finset.mem_biUnion.mp fresh
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
    exact step q' (hs q' hq') b
termination_by Nat.card σ - s.card
decreasing_by
  let _ := Fintype.ofFinite σ
  have lt := Finset.card_lt_card (show s ⊂ u from ⟨sub, h⟩)
  have le := Finset.card_le_univ u
  rw [Nat.card_eq_fintype_card]
  change Fintype.card σ - u.card < Fintype.card σ - s.card
  omega

private def universal [Finite σ] [DecidableEq σ]
    (seed : σ) (δ : σ → Bits ι → σ) (P : σ → (ι → Nat) → Prop)
    (test : ∀ s, Decidable (P s (fun _ => 0)))
    (step : ∀ s b x, P (δ s b) x ↔ P s (appendBit b x)) :
    Decidable (∀ x, P seed x) := by
  let t := explore δ {seed}
  letI dec : DecidablePred (fun s => P s (fun _ => 0)) := test
  refine decidable_of_iff (∀ q ∈ t.val, P q (fun _ => 0)) ?_
  constructor
  · intro hz x
    have inductionBound : ∀ n : Nat, ∀ q ∈ t.val, ∀ y : ι → Nat,
        (∀ i, y i ≤ n) → P q y := by
      intro n
      induction n with
      | zero =>
        intro q hq y hy
        have eq : y = fun _ => 0 := funext fun i => Nat.eq_zero_of_le_zero (hy i)
        rw [eq]
        exact hz _ hq
      | succ n ih =>
        intro q hq y hy
        let b : Bits ι := fun i => ⟨y i % 2, Nat.mod_lt _ (by decide)⟩
        let rest := fun i => y i / 2
        have eq : appendBit b rest = y := funext fun i => Nat.mod_add_div _ _
        rw [← eq]
        apply (step q b rest).mp
        apply ih _ (t.property.2.1 q hq b)
        intro i
        have := hy i
        dsimp [rest]
        omega
    exact inductionBound (Finset.univ.sup x) seed
      (t.property.1 (Finset.mem_singleton_self _)) x
      (fun i => Finset.le_sup (f := x) (Finset.mem_univ i))
  · intro h q hq
    exact t.property.2.2 (fun s => ∀ x, P s x)
      (by simpa using h) (fun s hs b x => (step s b x).mpr (hs _)) q hq _

variable {P Q : (ι → Nat) → Prop}

def all (m : Machine P) : Decidable (∀ x, P x) := by
  letI := universal m.seed m.step m.pred m.final m.deriv
  exact decidable_of_iff (∀ x, m.pred m.seed x) (forall_congr' m.initial)

def neg (m : Machine P) : Machine (fun x => ¬ P x) where
  State := m.State
  seed := m.seed
  step := m.step
  pred q x := ¬ m.pred q x
  final q := by letI := m.final q; infer_instance
  initial x := not_congr (m.initial x)
  deriv q b x := not_congr (m.deriv q b x)

def conj (m : Machine P) (n : Machine Q) : Machine (fun x => P x ∧ Q x) where
  State := m.State × n.State
  seed := (m.seed, n.seed)
  step q b := (m.step q.1 b, n.step q.2 b)
  pred q x := m.pred q.1 x ∧ n.pred q.2 x
  final q := by letI := m.final q.1; letI := n.final q.2; infer_instance
  initial x := and_congr (m.initial x) (n.initial x)
  deriv q b x := and_congr (m.deriv q.1 b x) (n.deriv q.2 b x)

section Projection

variable {R : (ι ⊕ κ → Nat) → Prop} (m : Machine R)

/-- The witness tuple may have more binary digits than the visible tuple.
The final-state test therefore still quantifies over the hidden digits. -/
private def tailTest (s : m.State) :
    Decidable (∃ y : κ → Nat, m.pred s (Sum.elim (fun _ => 0) y)) := by
  let P' := fun (q : m.State) (y : κ → Nat) =>
    ¬ m.pred q (Sum.elim (fun _ => 0) y)
  let δ := fun (q : m.State) (b : Bits κ) =>
    m.step q (Sum.elim (fun _ => 0) b)
  have zeroEq : (Sum.elim (fun _ : ι => 0) (fun _ : κ => 0) : ι ⊕ κ → Nat) =
      (fun _ => 0) := by funext i; cases i <;> rfl
  let fin : ∀ q, Decidable (P' q (fun _ => 0)) := fun q => by
    dsimp only [P']
    rw [zeroEq]
    letI := m.final q
    infer_instance
  have spec : ∀ q b y, P' (δ q b) y ↔ P' q (appendBit b y) := by
    intro q b y
    apply not_congr
    unfold δ
    rw [m.deriv]
    apply iff_of_eq
    apply congrArg (m.pred q)
    funext i
    cases i <;> rfl
  letI := universal s δ P' fin spec
  exact decidable_of_iff (¬ ∀ y, P' s y) (by simp [P'])

private def projectStep (S : Finset m.State) (b : Bits ι) : Finset m.State :=
  S.biUnion fun q => Finset.univ.image fun z : Bits κ => m.step q (Sum.elim b z)

private def projectPred (S : Finset m.State) (x : ι → Nat) : Prop :=
  ∃ q ∈ S, ∃ y : κ → Nat, m.pred q (Sum.elim x y)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem combine (b : Bits ι) (c : Bits κ) (x : ι → Nat) (y : κ → Nat) :
    appendBit (Sum.elim b c) (Sum.elim x y) =
      Sum.elim (appendBit b x) (appendBit c y) := by
  funext i
  cases i <;> rfl

def project : Machine (fun x : ι → Nat => ∃ y : κ → Nat, R (Sum.elim x y)) where
  State := Finset m.State
  finite := by
    let _ := Fintype.ofFinite m.State
    infer_instance
  seed := {m.seed}
  step := projectStep m
  pred := projectPred m
  final S := by
    unfold projectPred
    letI : DecidablePred (fun q => ∃ y : κ → Nat,
        m.pred q (Sum.elim (fun _ => 0) y)) := tailTest m
    infer_instance
  initial x := by simp [projectPred, m.initial]
  deriv S b x := by
    constructor
    · rintro ⟨q, hq, y, hy⟩
      obtain ⟨s, hs, hit⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hit
      rw [m.deriv, combine] at hy
      exact ⟨s, hs, appendBit z y, hy⟩
    · rintro ⟨s, hs, y, hy⟩
      let z : Bits κ := fun i => ⟨y i % 2, Nat.mod_lt _ (by decide)⟩
      let rest := fun i => y i / 2
      have eq : appendBit z rest = y := funext fun i => Nat.mod_add_div _ _
      refine ⟨m.step s (Sum.elim b z), Finset.mem_biUnion.mpr
        ⟨s, hs, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩⟩, rest, ?_⟩
      rwa [m.deriv, combine, eq]

end Projection

section Affine

variable (c : Int) (a : ι → Int)

private def dot (b : Bits ι) : Int := ∑ i, a i * ((b i).val : Int)

private def cap : Nat := max c.natAbs (Finset.univ.sup fun b => (dot a b).natAbs)

private abbrev Carry := ↥(Finset.Icc (-(cap c a : Int)) (cap c a : Int))

private def shift (s : Carry c a) (b : Bits ι) : Carry c a :=
  ⟨(s.val + dot a b) / 2, by
    have h := Finset.mem_Icc.mp s.property
    have h' : (dot a b).natAbs ≤ cap c a :=
      (Finset.le_sup (f := fun b => (dot a b).natAbs) (Finset.mem_univ b)).trans
        (le_max_right _ _)
    apply Finset.mem_Icc.mpr
    omega⟩

private theorem affine_step (s : Carry c a) (b : Bits ι) (x : ι → Nat) :
    0 ≤ (shift c a s b).val + ∑ i, a i * (x i : Int) ↔
    0 ≤ s.val + ∑ i, a i * ((appendBit b x i : Nat) : Int) := by
  have h : (∑ i, a i * ((appendBit b x i : Nat) : Int)) =
      dot a b + 2 * ∑ i, a i * (x i : Int) := by
    unfold dot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [appendBit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [h]
  dsimp only [shift]
  omega

/-- For a nonnegative affine inequality, each derivative changes just its
constant by Euclidean division. This also handles negative coefficients. -/
def nonneg : Machine (fun x : ι → Nat => 0 ≤ c + ∑ i, a i * (x i : Int)) where
  State := Carry c a
  seed := ⟨c, by
    have h : c.natAbs ≤ cap c a := le_max_left _ _
    apply Finset.mem_Icc.mpr
    omega⟩
  step := shift c a
  pred s x := 0 ≤ s.val + ∑ i, a i * (x i : Int)
  final _ := inferInstance
  initial _ := Iff.rfl
  deriv := affine_step c a

end Affine

#print axioms nonneg
#print axioms project
#print axioms all

end RTA101.Binary
