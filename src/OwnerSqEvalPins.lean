import SqEvalDefs

/-!
# Audit proofs of the four pins of SqEval

`multPin : SqEval.MultPin`, `klPin : SqEval.KLPin`, `cnuPin : SqEval.CnuPin`, `countPin : SqEval.CountPin`, with the
lemmas behind them on `SqEval.kFac`, `SqEval.aFac`, `SqEval.KL`, `SqEval.Cnu`. Imports the frozen `SqEvalDefs` only.
-/

namespace OwnerSqEvalPins

open Finset SqEval

lemma reciprocal_sum (m n : ℕ) (hm : 2 ≤ m) :
    (∑ i ∈ range n, 1 / (((i + m : ℕ) : ℝ) * (((i + m : ℕ) : ℝ) - 1))) =
      1 / ((m : ℝ) - 1) - 1 / (((n + m : ℕ) : ℝ) - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h0 : (n : ℝ) + m - 1 ≠ 0 := by linarith
    have h1 : (n : ℝ) + m ≠ 0 := by linarith
    have hm0 : (m : ℝ) - 1 ≠ 0 := by linarith
    have heq : (n : ℝ) + 1 + m - 1 = (n : ℝ) + m := by ring
    rw [heq]
    field_simp [h0, h1, hm0]
    ring

lemma reciprocal_tail (m : ℕ) (hm : 2 ≤ m) :
    Summable (fun q : ℕ => if m ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) ∧
    (∑' q : ℕ, if m ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) ≤
      1 / ((m : ℝ) - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : ∀ n : ℕ, 0 ≤ 1 / (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) - 1)) := by
    intro n
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact le_of_lt (one_div_pos.mpr (mul_pos (by linarith) (by linarith)))
  have hsum : ∀ n : ℕ, (∑ i ∈ range n,
      1 / (((i + m : ℕ) : ℝ) * (((i + m : ℕ) : ℝ) - 1))) ≤ 1 / ((m : ℝ) - 1) := by
    intro n
    rw [reciprocal_sum m n hm]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 0 ≤ 1 / (((n + m : ℕ) : ℝ) - 1) := by
      apply le_of_lt
      apply one_div_pos.mpr
      push_cast
      linarith
    linarith
  have hs := summable_of_sum_range_le hpos hsum
  have hshift : (fun n : ℕ => if m ≤ n + m then 1 / (((n + m : ℕ) : ℝ) *
      (((n + m : ℕ) : ℝ) - 1)) else 0) =
      (fun n : ℕ => 1 / (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) - 1))) := by
    funext n
    simp
  have ht : Summable (fun q : ℕ => if m ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) :=
    (summable_nat_add_iff m).mp (hshift ▸ hs)
  refine ⟨ht, ?_⟩
  have hsplit := ht.sum_add_tsum_nat_add m
  have hzero : (∑ q ∈ range m, if m ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) = 0 := by
    apply sum_eq_zero
    intro q hq
    simp [not_le.mpr (mem_range.mp hq)]
  rw [hzero, zero_add, hshift] at hsplit
  rw [← hsplit]
  exact hs.tsum_le_of_sum_range_le hsum

lemma reciprocal_tail_nonneg (m q : ℕ) (hm : 2 ≤ m) :
    0 ≤ (if m ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) := by
  split_ifs with h
  · have hx : (2 : ℝ) ≤ q := by exact_mod_cast (hm.trans h)
    exact le_of_lt (one_div_pos.mpr (mul_pos (by linarith) (by linarith)))
  · rfl

lemma relevant_ge_three (q : ℕ) (h : q % 4 = 3) : 3 ≤ q := by omega

lemma factor_base_pos (q : ℕ) (hq : 3 ≤ q) : 0 < 1 - 1 / (q : ℝ) ^ 2 := by
  have hx : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : (1 : ℝ) < (q : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (q : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hs
  linarith

lemma kFac_one_le (q : ℕ) : 1 ≤ kFac q := by
  unfold kFac
  split_ifs with h
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (factor_base_pos q (relevant_ge_three q h.2))
      (by have := one_div_nonneg.mpr (sq_nonneg (q : ℝ)); linarith) (by norm_num)
  · rfl

lemma kFac_pos (q : ℕ) : 0 < kFac q := lt_of_lt_of_le zero_lt_one (kFac_one_le q)

lemma kFac_log_bound (q : ℕ) :
    Real.log (kFac q) ≤ (1 / 2 : ℝ) *
      (if 3 ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) := by
  by_cases h : q.Prime ∧ q % 4 = 3
  · have hq := relevant_ge_three q h.2
    rw [kFac, ite_eq_left h, ite_eq_left hq]
    have hx : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hb := factor_base_pos q hq
    rw [Real.log_rpow hb]
    have hl := Real.one_sub_inv_le_log_of_pos hb
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hb0 : 1 - 1 / (q : ℝ) ^ 2 ≠ 0 := ne_of_gt hb
    have hm : (q : ℝ) - 1 > 0 := by linarith
    have hs : (q : ℝ) ^ 2 - 1 > 0 := by nlinarith
    calc
      -(1 / 2 : ℝ) * Real.log (1 - 1 / (q : ℝ) ^ 2) ≤
          ((1 - 1 / (q : ℝ) ^ 2)⁻¹ - 1) / 2 := by linarith only [hl]
      _ = 1 / (2 * ((q : ℝ) ^ 2 - 1)) := by
        field_simp
        ring
      _ ≤ (1 / 2 : ℝ) * (1 / ((q : ℝ) * ((q : ℝ) - 1))) := by
        calc
          _ ≤ 1 / (2 * ((q : ℝ) * ((q : ℝ) - 1))) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          _ = _ := by simp only [one_div, mul_inv_rev]; ring
  · rw [kFac, ite_eq_right h, Real.log_one]
    exact mul_nonneg (by norm_num) (reciprocal_tail_nonneg 3 q (by norm_num))

lemma kFac_log_summable : Summable (fun q : ℕ => Real.log (kFac q)) := by
  exact Summable.of_nonneg_of_le (fun q => Real.log_nonneg (kFac_one_le q))
    kFac_log_bound ((reciprocal_tail 3 (by norm_num)).1.mul_left (1 / 2 : ℝ))

lemma kFac_multipliable : Multipliable kFac :=
  Real.multipliable_of_summable_log kFac_pos kFac_log_summable

lemma aFac_bounds (ν : ℤ) (q : ℕ) : 0 < aFac ν q ∧ aFac ν q ≤ 1 := by
  unfold aFac
  split_ifs with h
  · have hq := relevant_ge_three q h.2.1
    have hx : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hd : (1 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
    have hi : 1 / ((q : ℝ) * ((q : ℝ) - 1)) < 1 :=
      (div_lt_one (by linarith)).mpr hd
    constructor
    · linarith
    · have : 0 ≤ 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by positivity
      linarith
  · norm_num

lemma aFac_defect_bound (ν : ℤ) (q : ℕ) :
    0 ≤ 1 - aFac ν q ∧ 1 - aFac ν q ≤
      (if 3 ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) := by
  refine ⟨sub_nonneg.mpr (aFac_bounds ν q).2, ?_⟩
  by_cases h : q.Prime ∧ q % 4 = 3 ∧ ¬ (q : ℤ) ∣ ν
  · rw [aFac, ite_eq_left h, ite_eq_left (relevant_ge_three q h.2.1)]
    linarith
  · rw [aFac, ite_eq_right h, sub_self]
    exact reciprocal_tail_nonneg 3 q (by norm_num)

lemma aFac_multipliable (ν : ℤ) : Multipliable (aFac ν) := by
  have hs : Summable (fun q : ℕ => 1 - aFac ν q) :=
    Summable.of_nonneg_of_le (fun q => (aFac_defect_bound ν q).1)
      (fun q => (aFac_defect_bound ν q).2) (reciprocal_tail 3 (by norm_num)).1
  simpa only [neg_sub, add_sub_cancel] using Real.multipliable_one_add_of_summable hs.neg

lemma kFac_log_tsum_le : (∑' q : ℕ, Real.log (kFac q)) ≤ 1 / 4 := by
  have ht := reciprocal_tail 3 (by norm_num)
  calc
    _ ≤ ∑' q : ℕ, (1 / 2 : ℝ) *
        (if 3 ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) :=
      kFac_log_summable.tsum_le_tsum kFac_log_bound (ht.1.mul_left _)
    _ = (1 / 2 : ℝ) * (∑' q : ℕ,
        if 3 ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) := tsum_mul_left
    _ ≤ (1 / 2 : ℝ) * (1 / ((3 : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left ht.2 (by norm_num)
    _ = 1 / 4 := by norm_num

lemma kFac_tprod_le : (∏' q : ℕ, kFac q) ≤ 4 / 3 := by
  have hlog : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at h
    exact h
  rw [← Real.rexp_tsum_eq_tprod kFac_pos kFac_log_summable]
  calc
    _ ≤ Real.exp (Real.log (4 / 3)) := Real.exp_le_exp.mpr (kFac_log_tsum_le.trans hlog)
    _ = 4 / 3 := Real.exp_log (by norm_num)

lemma kFac_sq (q : ℕ) (hq : q.Prime ∧ q % 4 = 3) :
    (kFac q) ^ 2 = (1 - 1 / (q : ℝ) ^ 2)⁻¹ := by
  rw [kFac, ite_eq_left hq, ← Real.rpow_mul_natCast (factor_base_pos q
    (relevant_ge_three q hq.2)).le]
  norm_num [Real.rpow_neg_one]

lemma KL_bounds : 3 / 4 < KL ∧ KL < 1 := by
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · have hp : kFac 3 * kFac 7 ≤ ∏' q : ℕ, kFac q := by
      simpa using kFac_multipliable.prod_le_tprod_of_nonneg (s := {3, 7})
        (fun q _ => (kFac_pos q).le) (fun q _ => kFac_one_le q)
    have hk3 := kFac_sq 3 (by norm_num)
    have hk7 := kFac_sq 7 (by norm_num)
    norm_num at hk3 hk7
    have hpair : (kFac 3 * kFac 7) ^ 2 = 441 / 384 := by rw [mul_pow, hk3, hk7]; norm_num
    have hpairpos : 0 < kFac 3 * kFac 7 := mul_pos (kFac_pos 3) (kFac_pos 7)
    have hlt : 3 / 4 * Real.sqrt 2 < kFac 3 * kFac 7 := by nlinarith
    rw [KL, one_div_mul_eq_div]
    exact (lt_div_iff₀ hspos).mpr (hlt.trans_le hp)
  · have hlt : (4 / 3 : ℝ) < Real.sqrt 2 := by nlinarith
    rw [KL, one_div_mul_eq_div]
    apply (div_lt_iff₀ hspos).mpr
    simpa using kFac_tprod_le.trans_lt hlt

lemma finite_prod_lower (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (s : Finset ℕ) :
    1 - ∑ q ∈ s, (1 - f q) ≤ ∏ q ∈ s, f q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hp := mul_le_mul_of_nonneg_left ih (hf a).1
    have hd : 0 ≤ ∑ q ∈ s, (1 - f q) :=
      sum_nonneg (fun q _ => sub_nonneg.mpr (hf q).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hf a).2) hd]

lemma aFac_three_defect_bound (q : ℕ) :
    1 - aFac 3 q ≤ (if 7 ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) := by
  by_cases h : q.Prime ∧ q % 4 = 3 ∧ ¬ (q : ℤ) ∣ 3
  · have hne : q ≠ 3 := by intro heq; subst q; norm_num at h
    have hq : 7 ≤ q := by omega
    rw [aFac, ite_eq_left h, ite_eq_left hq]
    linarith
  · rw [aFac, ite_eq_right h, sub_self]
    exact reciprocal_tail_nonneg 7 q (by norm_num)

lemma aFac_three_tprod_bounds :
    (5 / 6 : ℝ) ≤ ∏' q : ℕ, aFac 3 q ∧ (∏' q : ℕ, aFac 3 q) ≤ 1 := by
  constructor
  · apply le_hasProd_of_le_prod (aFac_multipliable 3).hasProd
    intro s
    have ht := reciprocal_tail 7 (by norm_num)
    have hsum : (∑ q ∈ s, (1 - aFac 3 q)) ≤ 1 / 6 := by
      calc
        _ ≤ ∑ q ∈ s, (if 7 ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) :=
          sum_le_sum (fun q _ => aFac_three_defect_bound q)
        _ ≤ ∑' q : ℕ, (if 7 ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) :=
          ht.1.sum_le_tsum s (fun q _ => reciprocal_tail_nonneg 7 q (by norm_num))
        _ ≤ 1 / 6 := by
          simpa only [Nat.cast_ofNat, show (7 : ℝ) - 1 = 6 by norm_num] using ht.2
    have hp := finite_prod_lower (aFac 3) (fun q => ⟨(aFac_bounds 3 q).1.le,
      (aFac_bounds 3 q).2⟩) s
    linarith
  · apply hasProd_le_of_prod_le (aFac_multipliable 3).hasProd
    intro s
    exact prod_le_one₀ (fun q _ => (aFac_bounds 3 q).1.le) (fun q _ => (aFac_bounds 3 q).2)

lemma relevant_not_dvd_one (q : ℕ) (hq : q.Prime ∧ q % 4 = 3) : ¬ (q : ℤ) ∣ 1 := by
  intro h
  have hd : q ∣ 1 := by exact_mod_cast h
  have hle : q ≤ 1 := Nat.le_of_dvd (by norm_num) hd
  have hge := relevant_ge_three q hq.2
  omega

lemma aFac_three_eq_one_off (q : ℕ) (hne : q ≠ 3) : aFac 3 q = aFac 1 q := by
  by_cases hq : q.Prime ∧ q % 4 = 3
  · have hdiv : ¬ (q : ℤ) ∣ 3 := by
      intro hd
      have hd' : q ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd' with h | h
      · have hge := relevant_ge_three q hq.2
        omega
      · exact hne h
    simp only [aFac, hq.1, hq.2, hdiv, relevant_not_dvd_one q hq, not_false_eq_true,
      and_self, ite_true]
  · have hq' : ¬ q.Prime ∨ q % 4 ≠ 3 := not_and_or.mp hq
    rcases hq' with hp | hm
    · simp [aFac, hp]
    · simp [aFac, hm]

lemma aFac_one_tprod : (∏' q : ℕ, aFac 1 q) = (∏' q : ℕ, aFac 3 q) * (5 / 6) := by
  have h := (aFac_multipliable 3).tsum_congr_cofinite₀ (g := aFac 1) (s := {3})
    (by intro q hq; have : q = 3 := mem_singleton.mp hq; subst q; norm_num [aFac])
    (by intro q hq; exact aFac_three_eq_one_off q (by simpa using hq))
  have h13 : aFac 1 3 = (5 / 6 : ℝ) := by norm_num [aFac]
  have h33 : aFac 3 3 = 1 := by norm_num [aFac]
  simpa only [prod_singleton, h13, h33, div_one] using h

lemma aFac_five : aFac 5 = aFac 1 := by
  funext q
  by_cases hq : q.Prime ∧ q % 4 = 3
  · have hdiv : ¬ (q : ℤ) ∣ 5 := by
      intro hd
      have hd' : q ∣ 5 := by exact_mod_cast hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd' with h | h
      · have hge := relevant_ge_three q hq.2
        omega
      · subst q
        norm_num at hq
    simp only [aFac, hq.1, hq.2, hdiv, relevant_not_dvd_one q hq, not_false_eq_true,
      and_self, ite_true]
  · rcases not_and_or.mp hq with hp | hm
    · simp [aFac, hp]
    · simp [aFac, hm]

lemma aFac_neg (ν : ℤ) : aFac (-ν) = aFac ν := by
  funext q
  simp only [aFac, Int.dvd_neg]

lemma aFac_nine : aFac 9 = aFac 3 := by
  funext q
  by_cases hq : q.Prime
  · have hd : (q : ℤ) ∣ (9 : ℤ) ↔ (q : ℤ) ∣ (3 : ℤ) := by
      change (q : ℤ) ∣ (((3 : ℕ) ^ 2 : ℕ) : ℤ) ↔ (q : ℤ) ∣ ((3 : ℕ) : ℤ)
      rw [Int.natCast_dvd_natCast, Int.natCast_dvd_natCast]
      exact ⟨fun h => hq.dvd_of_dvd_pow h, fun h => h.trans (by norm_num)⟩
    simp only [aFac, hd]
  · simp [aFac, hq]

lemma Cnu_one_value : Cnu 1 = KL * ∏' q : ℕ, aFac 1 q := by
  simp [Cnu]

lemma Cnu_three_value : Cnu 3 = KL * (∏' q : ℕ, aFac 3 q) * (4 / 3) := by
  have hf : (3 : ℤ).natAbs.primeFactors.filter (fun q : ℕ => q % 4 = 3) = {3} := by
    change (3 : ℕ).primeFactors.filter (fun q : ℕ => q % 4 = 3) = {3}
    rw [(show Nat.Prime 3 by norm_num).primeFactors]
    norm_num
  rw [Cnu, hf, prod_singleton]
  norm_num

lemma Cnu_five_value : Cnu 5 = Cnu 1 := by
  have hf : (5 : ℤ).natAbs.primeFactors.filter (fun q : ℕ => q % 4 = 3) = ∅ := by
    change (5 : ℕ).primeFactors.filter (fun q : ℕ => q % 4 = 3) = ∅
    rw [(show Nat.Prime 5 by norm_num).primeFactors]
    norm_num
  rw [Cnu, hf, prod_empty, mul_one, aFac_five, Cnu_one_value]

lemma Cnu_neg_value (ν : ℤ) : Cnu (-ν) = Cnu ν := by
  rw [Cnu, Cnu, aFac_neg, Int.natAbs_neg]

lemma Cnu_nine_value : Cnu 9 = Cnu 3 := by
  have hf : (9 : ℤ).natAbs.primeFactors.filter (fun q : ℕ => q % 4 = 3) = {3} := by
    change (9 : ℕ).primeFactors.filter (fun q : ℕ => q % 4 = 3) = {3}
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_pow 3 (by norm_num),
      (show Nat.Prime 3 by norm_num).primeFactors]
    norm_num
  rw [Cnu, hf, prod_singleton, aFac_nine, Cnu_three_value]
  norm_num

lemma Cnu_bounds_and_values : CnuPin := by
  have hK : 0 ≤ KL := by linarith only [KL_bounds.1]
  have hlow : (25 / 36 : ℝ) ≤ ∏' q : ℕ, aFac 1 q := by
    rw [aFac_one_tprod]
    have h := aFac_three_tprod_bounds.1
    linarith
  have hupp : (∏' q : ℕ, aFac 1 q) ≤ 5 / 6 := by
    rw [aFac_one_tprod]
    have h := aFac_three_tprod_bounds.2
    linarith
  refine ⟨?_, ?_, ?_, Cnu_five_value, Cnu_neg_value 3, Cnu_nine_value⟩
  · rw [Cnu_one_value]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlow hK
  · rw [Cnu_one_value]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hupp hK
  · rw [Cnu_three_value, Cnu_one_value, aFac_one_tprod]
    ring

lemma no_square_sum (n : ℤ) (hn : n = -1 ∨ n = 3 ∨ n = 6) :
    ¬ ∃ u v : ℤ, n = u ^ 2 + v ^ 2 := by
  rintro ⟨u, v, h⟩
  have hmax : n ≤ 6 := by rcases hn with rfl | rfl | rfl <;> norm_num
  have hu : -3 ≤ u ∧ u ≤ 3 := by
    constructor <;> nlinarith [sq_nonneg v, sq_nonneg (u + 3), sq_nonneg (u - 3)]
  have hv : -3 ≤ v ∧ v ≤ 3 := by
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg (v + 3), sq_nonneg (v - 3)]
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  interval_cases u <;> interval_cases v <;> norm_num at h <;> omega

lemma square_sums_small :
    (∃ u v : ℤ, (0 : ℤ) = u ^ 2 + v ^ 2) ∧
    (∃ u v : ℤ, (1 : ℤ) = u ^ 2 + v ^ 2) ∧
    (∃ u v : ℤ, (4 : ℤ) = u ^ 2 + v ^ 2) ∧
    (∃ u v : ℤ, (8 : ℤ) = u ^ 2 + v ^ 2) := by
  refine ⟨⟨0, 0, ?_⟩, ⟨0, 1, ?_⟩, ⟨0, 2, ?_⟩, ⟨2, 2, ?_⟩⟩ <;> norm_num

theorem multPin : MultPin := by
  exact ⟨kFac_multipliable, fun ν _ => aFac_multipliable ν⟩

theorem klPin : KLPin := by
  exact KL_bounds

theorem cnuPin : CnuPin := by
  exact Cnu_bounds_and_values

theorem countPin : CountPin := by
  have hminus := no_square_sum (-1) (by simp)
  have hthree := no_square_sum 3 (by simp)
  have hsix := no_square_sum 6 (by simp)
  obtain ⟨hzero, hone, hfour, height⟩ := square_sums_small
  have h10 : Icc 1 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  have h3 : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  norm_num [CountPin, count, h10, h3, filter_insert, filter_singleton, hminus, hthree, hsix,
    hzero, hone, hfour, height]

end OwnerSqEvalPins
