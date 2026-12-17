import RTA101.TwoSearches

/-!
Compile the arithmetic at a fixed word scheme to a decision procedure for
natural-number tuples. The interface only needs integer half-spaces,
Boolean operations, projection, and a final universality test.
-/

namespace RTA101

structure ArithmeticKit : Type 2 where
  Rec : {ι : Type} → [Fintype ι] → [DecidableEq ι] → ((ι → Nat) → Prop) → Type 1
  nonneg : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : Int) (a : ι → Int),
    Rec (fun x : ι → Nat => 0 ≤ c + ∑ i, a i * (x i : Int))
  conj : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : (ι → Nat) → Prop},
    Rec P → Rec Q → Rec (fun x => P x ∧ Q x)
  neg : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : (ι → Nat) → Prop},
    Rec P → Rec (fun x => ¬ P x)
  project : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : (ι ⊕ κ → Nat) → Prop},
    Rec P → Rec (fun x : ι → Nat => ∃ y : κ → Nat, P (Sum.elim x y))
  all : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : (ι → Nat) → Prop},
    Rec P → Decidable (∀ x, P x)

namespace ArithmeticKit

variable (kit : ArithmeticKit) {ι : Type} [Fintype ι] [DecidableEq ι]

def reindex {P Q : (ι → Nat) → Prop}
    (h : kit.Rec P) (same : ∀ x, P x ↔ Q x) : kit.Rec Q :=
  (funext fun x => propext (same x) : P = Q) ▸ h

def disj {P Q : (ι → Nat) → Prop} (h : kit.Rec P) (g : kit.Rec Q) :
    kit.Rec (fun x => P x ∨ Q x) :=
  kit.reindex (kit.neg (kit.conj (kit.neg h) (kit.neg g))) (fun _ => by tauto)

def listForall {α : Type} (P : α → (ι → Nat) → Prop)
    (h : ∀ a, kit.Rec (P a)) :
    (l : List α) → kit.Rec (fun x => ∀ a ∈ l, P a x)
  | [] => kit.reindex (kit.nonneg (ι := ι) 0 (fun _ => 0)) (fun _ => by simp)
  | a :: l => kit.reindex (kit.conj (h a) (listForall P h l)) (fun _ => by simp)

private def places (d k : Nat) : List (VPlace d k) :=
  (List.finRange d).map Sum.inl ++
    Sum.inr none :: (List.finRange k).map (fun j => Sum.inr (some j))

private theorem places_full {d k : Nat} (z : VPlace d k) : z ∈ places d k := by
  rcases z with z | (_ | z) <;> simp [places]

def placeForall {d k : Nat} (P : VPlace d k → (ι → Nat) → Prop)
    (h : ∀ z, kit.Rec (P z)) :
    kit.Rec (fun x => ∀ z, P z x) :=
  kit.reindex (kit.listForall P h (places d k))
    (fun _ => ⟨fun f z => f z (places_full z), fun f z _ => f z⟩)

/-- A computable affine expression with a semantic specification. -/
structure AffineForm (f : (ι → Nat) → Int) where
  c : Int
  a : ι → Int
  eval : ∀ x, f x = c + ∑ i, a i * (x i : Int)

namespace AffineForm

variable {f g : (ι → Nat) → Int}

def const (c : Int) : AffineForm (fun _ : ι → Nat => c) :=
  ⟨c, fun _ => 0, fun _ => by simp⟩

def var (j : ι) : AffineForm (fun x : ι → Nat => (x j : Int)) :=
  ⟨0, fun i => if j = i then 1 else 0, fun _ => by simp⟩

def add (F : AffineForm f) (G : AffineForm g) :
    AffineForm (fun x => f x + g x) :=
  ⟨F.c + G.c, fun i => F.a i + G.a i, fun x => by
    rw [F.eval, G.eval]
    simp only [add_mul, Finset.sum_add_distrib]
    ring⟩

def sub (F : AffineForm f) (G : AffineForm g) :
    AffineForm (fun x => f x - g x) :=
  ⟨F.c - G.c, fun i => F.a i - G.a i, fun x => by
    rw [F.eval, G.eval]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring⟩

def scale (F : AffineForm f) (r : Int) :
    AffineForm (fun x => f x * r) :=
  ⟨F.c * r, fun i => F.a i * r, fun x => by
    rw [F.eval, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring⟩

def weaken (κ : Type) [Fintype κ] (F : AffineForm f) :
    AffineForm (fun x : ι ⊕ κ → Nat => f (fun i => x (.inl i))) :=
  ⟨F.c, Sum.elim F.a (fun _ => 0), fun x => by
    rw [F.eval, Fintype.sum_sum_type]
    simp⟩

end AffineForm

variable {f g : (ι → Nat) → Int}

def nonnegative (F : AffineForm f) : kit.Rec (fun x => 0 ≤ f x) :=
  kit.reindex (kit.nonneg F.c F.a) (fun x => by rw [F.eval])

def equal (F : AffineForm f) (G : AffineForm g) : kit.Rec (fun x => f x = g x) :=
  kit.reindex (kit.conj (kit.nonnegative (F.sub G)) (kit.nonnegative (G.sub F)))
    (fun x => by omega)

end ArithmeticKit

namespace ArithmeticKit

open AffineForm

variable (kit : ArithmeticKit) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The last-iteration guard is relevant only for a nonempty block. On
that branch, integer subtraction by one agrees with natural subtraction. -/
def guard {m t : (ι → Nat) → Nat}
    (M : AffineForm (fun x => (m x : Int))) (T : AffineForm (fun x => (t x : Int)))
    (deltas : List Int) :
    kit.Rec (fun x => t x = 0 ∨ ∀ p ∈ wordOffsets deltas,
      0 ≤ (m x : Int) + p ∧
      0 ≤ (m x : Int) + ((t x - 1 : Nat) : Int) * deltas.sum + p) := by
  let Z := kit.equal T (const 0)
  let H := kit.listForall
    (fun p x => 0 ≤ (m x : Int) + p ∧
      0 ≤ (m x : Int) + ((t x : Int) - 1) * deltas.sum + p)
    (fun p => kit.conj (kit.nonnegative (M.add (const p)))
      (kit.nonnegative ((M.add ((T.sub (const 1)).scale deltas.sum)).add (const p))))
    (wordOffsets deltas)
  refine kit.reindex (kit.disj Z H) ?_
  intro x
  by_cases h : t x = 0
  · simp [h]
  · have hpos : 1 ≤ t x := by omega
    simp [Nat.cast_sub hpos, h]

variable {d k : Nat}

def block {m n : (ι → Nat) → VMarking d k} {t : (ι → Nat) → Nat}
    (M : ∀ z, AffineForm (fun x => (m x z : Int)))
    (N : ∀ z, AffineForm (fun x => (n x z : Int)))
    (T : AffineForm (fun x => (t x : Int)))
    (rules : Fin k → PetriRule d) (w : List (SplitAction k)) :
    kit.Rec (fun x => LinearRepeatEndpointBlock rules w (t x) (m x) (n x)) :=
  kit.placeForall (d := d) (k := k)
    (fun z x =>
      (t x = 0 ∨ ∀ p ∈ wordOffsets (wordCoordinateDeltas rules w z),
        0 ≤ (m x z : Int) + p ∧
        0 ≤ (m x z : Int) + ((t x - 1 : Nat) : Int) *
          (wordCoordinateDeltas rules w z).sum + p) ∧
      (n x z : Int) = (m x z : Int) + (t x : Int) * (wordCoordinateDeltas rules w z).sum)
    (fun z => kit.conj
      (kit.guard (m := fun x => m x z) (M z) T (wordCoordinateDeltas rules w z))
      (kit.equal (N z) ((M z).add (T.scale (wordCoordinateDeltas rules w z).sum))))

end ArithmeticKit

namespace ArithmeticKit

open AffineForm

/-- Each new block binds a repetition count and a whole intermediate
marking. They share the new tuple indexed by Option (VPlace d k).
The old tuple survives in the left summand. -/
def endpoint (kit : ArithmeticKit) {d k : Nat} (rules : Fin k → PetriRule d)
    (ws : List (List (SplitAction k))) {ι : Type} [Fintype ι] [DecidableEq ι]
    (m n : (ι → Nat) → VMarking d k)
    (M : ∀ z, AffineForm (fun x => (m x z : Int)))
    (N : ∀ z, AffineForm (fun x => (n x z : Int))) :
    kit.Rec (fun x => EndpointScheme rules ws (m x) (n x)) :=
  match ws with
  | [] => by
    refine kit.reindex (kit.placeForall (d := d) (k := k)
      (fun z x => (m x z : Int) = (n x z : Int))
      (fun z => kit.equal (M z) (N z))) ?_
    intro x
    simp only [EndpointScheme, Int.ofNat_inj]
    exact funext_iff.symm
  | w :: tail => by
    let κ := Option (VPlace d k)
    let left := fun (x : ι ⊕ κ → Nat) (i : ι) => x (.inl i)
    let count := fun (x : ι ⊕ κ → Nat) => x (.inr none)
    let mid := fun (x : ι ⊕ κ → Nat) (z : VPlace d k) => x (.inr (some z))
    let h := kit.block (m := fun x => m (left x)) (n := mid) (t := count)
      (fun z => (M z).weaken κ) (fun z => var (ι := ι ⊕ κ) (.inr (some z)))
      (var (ι := ι ⊕ κ) (.inr none)) rules w
    let g := endpoint kit rules tail mid (fun x => n (left x))
      (fun z => var (ι := ι ⊕ κ) (.inr (some z))) (fun z => (N z).weaken κ)
    refine kit.reindex (kit.project (κ := κ) (kit.conj h g)) ?_
    intro x
    rw [EndpointScheme]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y none, (fun z => y (some z)), hy⟩
    · rintro ⟨t, v, hv⟩
      exact ⟨(fun z => match z with | none => t | some i => v i), hv⟩

/-- Linear target marking evaluated coordinate by coordinate. -/
def periodForm {d k r : Nat} (base : VMarking d k)
    (period : Fin r → VMarking d k) (z : VPlace d k) :
    AffineForm (fun x : Fin r → Nat => ((base + ∑ i, x i • period i) z : Int)) :=
  ⟨base z, fun i => period i z, fun x => by
    simp [Finset.sum_apply, mul_comm]⟩

end ArithmeticKit

/-- All repetition counts and intermediate markings are projected.
The remaining natural tuple contains precisely the period coefficients. -/
def verifiedSchemeTest (kit : ArithmeticKit) : SchemeTest :=
  fun _ _ _ rules start base period ws =>
    let recg := kit.endpoint rules ws (fun _ => start)
      (fun x => base + ∑ i, x i • period i)
      (fun z => .const (start z)) (ArithmeticKit.periodForm base period)
    @decide _ (kit.all recg)

theorem verifiedSchemeTest_correct (kit : ArithmeticKit) :
    SchemeTestCorrect (verifiedSchemeTest kit) := by
  intro d k r rules start base period ws
  simp only [verifiedSchemeTest, decide_eq_true_eq]

#print axioms verifiedSchemeTest
#print axioms verifiedSchemeTest_correct

end RTA101
