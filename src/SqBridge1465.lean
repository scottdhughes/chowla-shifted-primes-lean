import SqEvalPlan

/-!
# Route step (1) of SqEval: `SqEvalPlan.Bridge`

Imports the frozen plan file only (its closure: SqEvalDefs and the 39 chain files); no pack file.
Fresh namespace `SqBridge1465`.

* `int_two_sq_iff` : for a natural `n`, `n = u^2 + v^2` with integers `u, v` iff `Sq.IsTwoSq n`
 (natural `u, v`); the same content as the top-level audit's `Sq.IntPin`, proved here inline.
* `term_true`, `term_false` : for a natural `p ≥ 1`, the indicator of "`p + ν` is a sum of two integer
 squares" equals `bAt ν p + [p + ν = 0]` (three cases: `p + ν < 0` never, `p + ν = 0` always with
 `u = v = 0`, `p + ν > 0` iff `b (p + ν) = 1`).
* `extra_eq` : the sum over the primes `p ≤ ⌊x⌋₊` of `[p + ν = 0]` is `[ν < 0 ∧ |ν| prime ∧ |ν| ≤ ⌊x⌋₊]`.
* `count_eq` : the count identity; `atInt_eq` : the real/complex bridge; then the seven pins.
-/

namespace SqBridge1465

open Finset SqEvalPlan

/-- Integer squares at a natural number are natural squares (the content of `Sq.IntPin`). -/
theorem int_two_sq_iff (n : ℕ) :
    (∃ u v : ℤ, (n : ℤ) = u ^ 2 + v ^ 2) ↔ Sq.IsTwoSq n := by
  constructor
  · rintro ⟨u, v, h⟩
    refine ⟨u.natAbs, v.natAbs, ?_⟩
    have h2 : ((u.natAbs ^ 2 + v.natAbs ^ 2 : ℕ) : ℤ) = u ^ 2 + v ^ 2 := by
      push_cast
      rw [sq_abs, sq_abs]
    exact_mod_cast h.trans h2.symm
  · rintro ⟨u, v, h⟩
    exact ⟨u, v, by exact_mod_cast h⟩

theorem b_eq_one {n : ℕ} (h : Sq.IsTwoSq n) : Sq.b n = 1 := by
  classical
  unfold Sq.b
  rw [ite_eq_left h]

theorem b_eq_zero {n : ℕ} (h : ¬ Sq.IsTwoSq n) : Sq.b n = 0 := by
  classical
  unfold Sq.b
  rw [ite_eq_right h]

/-- Case `p + ν` is a sum of two integer squares. -/
theorem term_true (ν : ℤ) (p : ℕ) (h : ∃ u v : ℤ, (p : ℤ) + ν = u ^ 2 + v ^ 2) :
    bAt ν p + (if (p : ℤ) + ν = 0 then (1 : ℝ) else 0) = 1 := by
  rcases lt_trichotomy ((p : ℤ) + ν) 0 with hneg | hzero | hpos
  · exfalso
    obtain ⟨u, v, huv⟩ := h
    nlinarith [sq_nonneg u, sq_nonneg v]
  · have hb : bAt ν p = 0 := by
      unfold bAt
      rw [ite_eq_right (by omega)]
    rw [hb, ite_eq_left hzero]
    norm_num
  · have hcast : (((p : ℤ) + ν).toNat : ℤ) = (p : ℤ) + ν := Int.toNat_of_nonneg hpos.le
    have hsq : Sq.IsTwoSq ((p : ℤ) + ν).toNat := by
      rw [← int_two_sq_iff, hcast]
      exact h
    have hb : bAt ν p = 1 := by
      unfold bAt
      rw [ite_eq_left hpos]
      exact b_eq_one hsq
    rw [hb, ite_eq_right hpos.ne']
    norm_num

/-- Case `p + ν` is not a sum of two integer squares. -/
theorem term_false (ν : ℤ) (p : ℕ) (h : ¬ ∃ u v : ℤ, (p : ℤ) + ν = u ^ 2 + v ^ 2) :
    bAt ν p + (if (p : ℤ) + ν = 0 then (1 : ℝ) else 0) = 0 := by
  have hz : (p : ℤ) + ν ≠ 0 := by
    intro hz
    exact h ⟨0, 0, by rw [hz]; norm_num⟩
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hb : bAt ν p = 0 := by
      unfold bAt
      rw [ite_eq_right (by omega)]
    rw [hb, ite_eq_right hz]
    norm_num
  · have hcast : (((p : ℤ) + ν).toNat : ℤ) = (p : ℤ) + ν := Int.toNat_of_nonneg hpos.le
    have hsq : ¬ Sq.IsTwoSq ((p : ℤ) + ν).toNat := by
      rw [← int_two_sq_iff, hcast]
      exact h
    have hb : bAt ν p = 0 := by
      unfold bAt
      rw [ite_eq_left hpos]
      exact b_eq_zero hsq
    rw [hb, ite_eq_right hz]
    norm_num

/-- The boundary term: the only prime `p` with `p + ν = 0` is `p = |ν|`, for `ν < 0`. -/
theorem extra_eq (ν : ℤ) (x : ℝ) :
    (if ν < 0 ∧ ν.natAbs.Prime ∧ ν.natAbs ≤ ⌊x⌋₊ then (1 : ℝ) else 0) =
      ∑ p ∈ Icc 1 ⌊x⌋₊, (if p.Prime then (if (p : ℤ) + ν = 0 then (1 : ℝ) else 0) else 0) := by
  have h1 : ∀ p ∈ Icc 1 ⌊x⌋₊,
      (if p.Prime then (if (p : ℤ) + ν = 0 then (1 : ℝ) else 0) else 0) =
        (if p = ν.natAbs then (if ν < 0 ∧ ν.natAbs.Prime then (1 : ℝ) else 0) else 0) := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
    by_cases hpn : p = ν.natAbs
    · subst hpn
      by_cases hν : ν < 0
      · have hz : ((ν.natAbs : ℕ) : ℤ) + ν = 0 := by omega
        by_cases hpr : ν.natAbs.Prime
        · rw [ite_eq_left hpr, ite_eq_left hz, ite_eq_left (rfl : ν.natAbs = ν.natAbs),
            ite_eq_left (show ν < 0 ∧ ν.natAbs.Prime from ⟨hν, hpr⟩)]
        · rw [ite_eq_right hpr, ite_eq_left (rfl : ν.natAbs = ν.natAbs),
            ite_eq_right (show ¬ (ν < 0 ∧ ν.natAbs.Prime) from fun h => hpr h.2)]
      · have hz : ((ν.natAbs : ℕ) : ℤ) + ν ≠ 0 := by omega
        rw [ite_eq_left (rfl : ν.natAbs = ν.natAbs),
          ite_eq_right (show ¬ (ν < 0 ∧ ν.natAbs.Prime) from fun h => hν h.1)]
        by_cases hpr : ν.natAbs.Prime
        · rw [ite_eq_left hpr, ite_eq_right hz]
        · rw [ite_eq_right hpr]
    · have hz : (p : ℤ) + ν ≠ 0 := by omega
      rw [ite_eq_right hpn]
      by_cases hpr : p.Prime
      · rw [ite_eq_left hpr, ite_eq_right hz]
      · rw [ite_eq_right hpr]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  by_cases hν : ν < 0 ∧ ν.natAbs.Prime ∧ ν.natAbs ≤ ⌊x⌋₊
  · have hmem : ν.natAbs ∈ Icc 1 ⌊x⌋₊ := Finset.mem_Icc.2 ⟨hν.2.1.one_lt.le, hν.2.2⟩
    rw [ite_eq_left hν, ite_eq_left hmem,
      ite_eq_left (show ν < 0 ∧ ν.natAbs.Prime from ⟨hν.1, hν.2.1⟩)]
  · rw [ite_eq_right hν]
    by_cases hmem : ν.natAbs ∈ Icc 1 ⌊x⌋₊
    · rw [ite_eq_left hmem, ite_eq_right (show ¬ (ν < 0 ∧ ν.natAbs.Prime) from
        fun h => hν ⟨h.1, h.2, (Finset.mem_Icc.1 hmem).2⟩)]
    · rw [ite_eq_right hmem]

/-- The count identity of route step (1), for every integer `ν` and real `x`. -/
theorem count_eq (ν : ℤ) (x : ℝ) :
    (SqEval.count ν x : ℝ) = primeSum (bAt ν) x +
      (if ν < 0 ∧ ν.natAbs.Prime ∧ ν.natAbs ≤ ⌊x⌋₊ then 1 else 0) := by
  unfold SqEval.count primeSum
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter, extra_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hpr : p.Prime
  · rw [ite_eq_left hpr, ite_eq_left hpr]
    by_cases hE : ∃ u v : ℤ, (p : ℤ) + ν = u ^ 2 + v ^ 2
    · rw [ite_eq_left (show p.Prime ∧ ∃ u v : ℤ, (p : ℤ) + ν = u ^ 2 + v ^ 2 from ⟨hpr, hE⟩), term_true ν p hE]
      norm_num
    · rw [ite_eq_right (show ¬ (p.Prime ∧ ∃ u v : ℤ, (p : ℤ) + ν = u ^ 2 + v ^ 2) from fun h => hE h.2),
        term_false ν p hE]
      norm_num
  · rw [ite_eq_right (show ¬ (p.Prime ∧ ∃ u v : ℤ, (p : ℤ) + ν = u ^ 2 + v ^ 2) from fun h => hpr h.1),
      ite_eq_right hpr, ite_eq_right hpr]
    norm_num

/-- The real/complex bridge: `Mob.atInt SqModel.bC (p + ν)` is the real `bAt ν p`. -/
theorem atInt_eq (ν : ℤ) (p : ℕ) :
    Mob.atInt SqModel.bC ((p : ℤ) + ν) = ((bAt ν p : ℝ) : ℂ) := by
  unfold Mob.atInt bAt SqModel.bC
  by_cases h : 0 < (p : ℤ) + ν
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero]

theorem not_two_sq_three : ¬ Sq.IsTwoSq 3 := by
  rintro ⟨u, v, h⟩
  have hu : u < 2 := by
    by_contra hc
    have hc' : 2 ≤ _ := Nat.le_of_not_lt hc
    nlinarith
  have hv : v < 2 := by
    by_contra hc
    have hc' : 2 ≤ _ := Nat.le_of_not_lt hc
    nlinarith
  interval_cases u <;> interval_cases v <;> omega

theorem bAt_one_two : bAt 1 2 = 0 := by
  unfold bAt
  rw [ite_eq_left (by norm_num)]
  have : (((2 : ℕ) : ℤ) + 1).toNat = 3 := by norm_num
  rw [this]
  exact b_eq_zero not_two_sq_three

theorem bAt_one_three : bAt 1 3 = 1 := by
  unfold bAt
  rw [ite_eq_left (by norm_num)]
  have : (((3 : ℕ) : ℤ) + 1).toNat = 4 := by norm_num
  rw [this]
  exact b_eq_one ⟨2, 0, by norm_num⟩

theorem bAt_m2_two : bAt (-2) 2 = 0 := by
  unfold bAt
  rw [ite_eq_right (by norm_num)]

theorem bAt_m2_three : bAt (-2) 3 = 1 := by
  unfold bAt
  rw [ite_eq_left (by norm_num)]
  have : (((3 : ℕ) : ℤ) + -2).toNat = 1 := by norm_num
  rw [this]
  exact b_eq_one ⟨1, 0, by norm_num⟩

theorem bAt_m5_three : bAt (-5) 3 = 0 := by
  unfold bAt
  rw [ite_eq_right (by norm_num)]

theorem primes_le_three : (Icc 1 ⌊(3 : ℝ)⌋₊).filter Nat.Prime = {2, 3} := by
  have h3 : ⌊(3 : ℝ)⌋₊ = 3 := Nat.floor_ofNat 3
  rw [h3]
  decide

theorem primeSum_pin : primeSum (bAt (-2)) 3 = 1 := by
  unfold primeSum
  rw [primes_le_three, Finset.sum_pair (by norm_num), bAt_m2_two, bAt_m2_three]
  norm_num

theorem theta_pin : theta (bAt (-2)) 3 = Real.log 3 := by
  unfold theta
  rw [primes_le_three, Finset.sum_pair (by norm_num), bAt_m2_two, bAt_m2_three]
  push_cast
  ring

/-- `SqEvalPlan.Bridge`, route step (1). -/
theorem bridge : SqEvalPlan.Bridge :=
  ⟨count_eq, atInt_eq, bAt_one_two, bAt_one_three, bAt_m2_two, bAt_m2_three, bAt_m5_three,
    primeSum_pin, theta_pin⟩

end SqBridge1465
