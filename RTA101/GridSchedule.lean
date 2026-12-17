import Mathlib

/-!
Bookkeeping for a countable family of choices. The rank is an injection
into the naturals. At stage n the new choice satisfies every requirement
issued by a smaller rank. The comparison relation on X need not be a
preorder.
-/

namespace RTA101.Grid

theorem scheduled {Y : Type} [Countable Y] {A : Type}
    (P : Y → A → ℕ → Prop) (Q : A → ℕ → Prop)
    (avail : ∀ y : Y, ∀ S : Finset ℕ, ∃ a k, P y a k ∧ ∀ m ∈ S, Q a m) :
    ∃ (a : Y → A) (k : Y → ℕ) (rank : Y → ℕ),
      (∀ y, P y (a y) (k y)) ∧ ∀ i j, rank i ≤ rank j → i ≠ j → Q (a j) (k i) := by
  classical
  cases isEmpty_or_nonempty Y with
  | inl empty =>
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun y => isEmptyElim y,
      fun i => isEmptyElim i⟩
  | inr inhabited =>
    obtain ⟨rank, inj⟩ := Countable.exists_injective_nat Y
    let item := Function.invFun rank
    have left : ∀ y, item (rank y) = y := Function.leftInverse_invFun inj
    choose a k ha hq using avail
    let seen : ℕ → Finset ℕ := Nat.rec ∅ (fun n S => insert (k (item n) S) S)
    have mono : Monotone seen :=
      monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
    refine ⟨fun y => a y (seen (rank y)), fun y => k y (seen (rank y)), rank,
      fun y => ha y _, ?_⟩
    intro i j le ne
    have lt := lt_of_le_of_ne le (fun eq => ne (inj eq))
    apply hq
    apply mono (Nat.succ_le_of_lt lt)
    change k i (seen (rank i)) ∈ insert (k (item (rank i)) (seen (rank i))) (seen (rank i))
    rw [left]
    exact Finset.mem_insert_self _ _

theorem wqo_lift {Y X B : Type} {R : X → X → Prop}
    (h : WellQuasiOrdered R) (g : Y → X) [Preorder B] [WellQuasiOrderedLE B]
    (b : Y → B) :
    WellQuasiOrdered (fun a a' => b a ≤ b a' ∧ R (g a) (g a')) :=
  fun seq => ((wellQuasiOrdered_le (α := B)).prod h) (fun i => (b (seq i), g (seq i)))

#print axioms scheduled
#print axioms wqo_lift

end RTA101.Grid
