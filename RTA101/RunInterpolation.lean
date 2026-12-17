import RTA101.RunWQO

/-!
A concrete run interpolation step for the literal controlled VAS.  If a
fixed word takes `base + u` to `base + v`, then its `n`-fold repetition takes
`base + n•u` to `base + n•v`.  The word may have negative net displacement;
the common lower anchor is what makes all repetitions valid.  This is the
single-gap pumping step needed to interpolate two embedded runs.  The general
decomposition of a Higman embedding into such gaps remains to be proved.
-/

namespace RTA101

theorem fixedWordRun_append {d k : Nat}
    (rules : Fin k → PetriRule d)
    {w₁ w₂ : List (SplitAction k)}
    {m mid n : VMarking d k}
    (h₁ : FixedWordRun rules w₁ m mid)
    (h₂ : FixedWordRun rules w₂ mid n) :
    FixedWordRun rules (w₁ ++ w₂) m n := by
  induction h₁ with
  | nil m => simpa using h₂
  | cons a hstep htail ih => exact .cons a hstep (ih h₂)

theorem fixedWordRun_add {d k : Nat}
    (rules : Fin k → PetriRule d)
    {w : List (SplitAction k)} {m n : VMarking d k}
    (h : FixedWordRun rules w m n) (v : VMarking d k) :
    FixedWordRun rules w (m + v) (n + v) := by
  induction h with
  | nil m => exact .nil _
  | cons a hstep htail ih =>
      exact .cons a (displacementStep_add _ hstep v) ih

theorem repeatedWordRun_gap_pump {d k : Nat}
    (rules : Fin k → PetriRule d)
    (word : List (SplitAction k))
    (base u v : VMarking d k)
    (h : FixedWordRun rules word (base + u) (base + v))
    (count : Nat) :
    RepeatedWordRun rules word count
      (base + count • u) (base + count • v) := by
  induction count with
  | zero =>
      simpa [RepeatedWordRun] using
        (FixedWordRun.nil (rules := rules) base)
  | succ count ih =>
      have hfirst := fixedWordRun_add rules h (count • u)
      have hsource : (base + u) + count • u =
          base + (count + 1) • u := by
        simp only [succ_nsmul]
        abel
      have hmid : (base + v) + count • u =
          (base + count • u) + v := by abel
      rw [hsource, hmid] at hfirst
      have htail := fixedWordRun_add rules ih v
      have htarget : (base + count • v) + v =
          base + (count + 1) • v := by
        simp only [succ_nsmul]
        abel
      rw [htarget] at htail
      have hboth := fixedWordRun_append rules hfirst htail
      simpa [RepeatedWordRun, List.replicate_succ] using hboth

theorem repeatedWordRun_gap_pump_tsub {d k : Nat}
    (rules : Fin k → PetriRule d)
    (word : List (SplitAction k))
    (base src tgt : VMarking d k)
    (hsrc : base ≤ src) (htgt : base ≤ tgt)
    (h : FixedWordRun rules word src tgt)
    (count : Nat) :
    RepeatedWordRun rules word count
      (base + count • (src - base))
      (base + count • (tgt - base)) := by
  have hsrcEq : base + (src - base) = src := by
    funext z
    simpa only [Pi.add_apply, Pi.sub_apply] using
      (Nat.add_sub_of_le (hsrc z))
  have htgtEq : base + (tgt - base) = tgt := by
    funext z
    simpa only [Pi.add_apply, Pi.sub_apply] using
      (Nat.add_sub_of_le (htgt z))
  exact repeatedWordRun_gap_pump rules word base (src - base)
    (tgt - base) (by simpa [hsrcEq, htgtEq] using h) count

theorem flatSchemeRun_gap_pump {d k : Nat}
    (rules : Fin k → PetriRule d)
    (word : List (SplitAction k))
    (base u v : VMarking d k)
    (h : FixedWordRun rules word (base + u) (base + v))
    (count : Nat) :
    FlatSchemeRun rules [word]
      (base + count • u) (base + count • v) := by
  exact .cons word count
    (repeatedWordRun_gap_pump rules word base u v h count)
    (.nil _)

theorem emptyRunEmbedding_gap_pump {d k : Nat}
    (rules : Fin k → PetriRule d)
    (base src tgt : VMarking d k)
    (trace : List (RunLabel d k))
    (htrace : VASRunTrace rules src trace tgt)
    (hemb : RunEmbedding base base [] src tgt trace)
    (count : Nat) :
    FlatSchemeRun rules [trace.map Prod.fst]
      (base + count • (src - base))
      (base + count • (tgt - base)) := by
  exact .cons (trace.map Prod.fst) count
    (repeatedWordRun_gap_pump_tsub rules (trace.map Prod.fst)
      base src tgt hemb.1 hemb.2.2
      (vasRunTrace_fixedWordRun rules htrace) count)
    (.nil _)

#print axioms fixedWordRun_append
#print axioms fixedWordRun_add
#print axioms repeatedWordRun_gap_pump
#print axioms repeatedWordRun_gap_pump_tsub
#print axioms flatSchemeRun_gap_pump
#print axioms emptyRunEmbedding_gap_pump

end RTA101
