import SqEvalPlan
import OwnerSqEvalPins

/-!
# Proof of `SqEvalPlan.Constant` (route step (6) of SqEval)

Write `k = ⌊w⌋₊` and `I = Icc 1 k`.

(i) Under `ν ≠ 0` and `Covers ν w`:
* `UU ν w = (1/2) ∏_{p ∈ Qset ν w} (1 + cw ν p / p^{ep p})` (expand the product over the
 powerset, `Finset.prod_one_add`; the sum over `a < 2` of `eps2 ν a / 2^a` is `1/2`);
* `Qset ν w` is the set of the primes `p ∈ I` with `p ≠ 2`, the primes `q ≡ 3 (4)` of `|ν|`
 lie in `I`, and `2 ∈ I` (all by `Covers`);
* so `vw ν w 1`, `UU ν w` and `finiteConstant ν w` are products over `I` of explicit factors,
 and the identity is checked prime by prime: `p = 2`; `p` odd dividing `ν`
 (`p ≡ 1` or `3 (4)`); `p` odd not dividing `ν` (`p ≡ 1` or `3 (4)`).

(ii) Under also `3 ≤ w`, with `P = ∏_{q ≤ k} aFac ν q` and `A = ∏' q, aFac ν q`:
* `P (1 - 1/k) ≤ A ≤ P`: the partial products `∏_{q < n} aFac ν q` (`n ≥ k + 1`) are
 `P` times a finite product of factors in `[0, 1]` whose defects sum to at most
 `∑_{q > k} 1/(q(q-1)) ≤ 1/k` (top-level audit's `finite_prod_lower`, `reciprocal_tail`), and they
 tend to `A` (`HasProd.tendsto_prod_nat`, top-level audit's `aFac_multipliable`);
* `KL * vw * UU - Cnu = KL * F * (P - A)` with `F ≥ 0` the finite product over the primes
 `q ≡ 3 (4)` of `ν`, and `KL > 0` (top-level audit's `KL_bounds`);
* `P - A ≤ P / k` and `A ≥ P (k - 1)/k`, and `w < k + 1 ≤ 2 (k - 1)` as `k ≥ 3`.

(iii) The pins are evaluated directly.
-/

namespace SqConst1462

open Finset SqEvalPlan

/-! ### (i) The finite identity -/

theorem eps2_sum (ν : ℤ) : ∑ a ∈ range 2, eps2 ν a / (2 : ℝ) ^ a = 1 / 2 := by
  simp only [sum_range_succ, range_zero, sum_empty]
  by_cases h : ν % 2 = 0 <;> simp [eps2, h]
  norm_num

theorem atom_ratio (ν : ℤ) (a : ℕ) (S : Finset ℕ) :
    atomW ν a S / (atomM a S : ℝ) =
      eps2 ν a / (2 : ℝ) ^ a * ∏ p ∈ S, (cw ν p / (p : ℝ) ^ ep p) := by
  unfold atomW atomM
  push_cast
  rw [prod_div_distrib]
  ring

/-- `UU` as a finite Euler product. No hypothesis on `ν` or `w`. -/
theorem UU_eq (ν : ℤ) (w : ℝ) :
    UU ν w = 1 / 2 * ∏ p ∈ Qset ν w, (1 + cw ν p / (p : ℝ) ^ ep p) := by
  unfold UU
  simp_rw [atom_ratio, ← mul_sum, ← prod_one_add]
  rw [← sum_mul, eps2_sum]

theorem two_mul_natAbs_ne_zero {ν : ℤ} (hν : ν ≠ 0) : 2 * ν.natAbs ≠ 0 :=
  Nat.mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.mpr hν)

/-- Under `Covers`, a prime factor of `|ν|` is at most `⌊w⌋₊`. -/
theorem le_floor_of_dvd {ν : ℤ} {w : ℝ} (hν : ν ≠ 0) (hC : Covers ν w) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ 2 * ν.natAbs) : p ≤ ⌊w⌋₊ :=
  Nat.le_floor (hC p (Nat.mem_primeFactors.mpr ⟨hp, hd, two_mul_natAbs_ne_zero hν⟩))

theorem Qset_eq {ν : ℤ} {w : ℝ} (hν : ν ≠ 0) (hC : Covers ν w) :
    Qset ν w = (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≠ 2) := by
  ext p
  unfold Qset oddP PP
  simp only [mem_union, mem_filter, Nat.mem_primeFactors, mem_Icc]
  constructor
  · rintro (⟨⟨hp, hd, -⟩, h2⟩ | ⟨⟨h1, hk⟩, hp, hnd⟩)
    · exact ⟨⟨hp.one_lt.le, le_floor_of_dvd hν hC hp (dvd_mul_of_dvd_right hd 2)⟩, hp, h2⟩
    · refine ⟨⟨h1, hk⟩, hp, ?_⟩
      rintro rfl
      exact hnd (dvd_mul_right 2 _)
  · rintro ⟨⟨h1, hk⟩, hp, h2⟩
    by_cases hd : p ∣ ν.natAbs
    · exact Or.inl ⟨⟨hp, hd, Int.natAbs_ne_zero.mpr hν⟩, h2⟩
    · refine Or.inr ⟨⟨h1, hk⟩, hp, ?_⟩
      intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
      · exact hd h'

theorem pf_eq {ν : ℤ} {w : ℝ} (hν : ν ≠ 0) (hC : Covers ν w) :
    ν.natAbs.primeFactors.filter (fun q : ℕ => q % 4 = 3) =
      (Icc 1 ⌊w⌋₊).filter (fun q : ℕ => q.Prime ∧ q ∣ ν.natAbs ∧ q % 4 = 3) := by
  ext q
  simp only [mem_filter, Nat.mem_primeFactors, mem_Icc]
  constructor
  · rintro ⟨⟨hp, hd, -⟩, h3⟩
    exact ⟨⟨hp.one_lt.le, le_floor_of_dvd hν hC hp (dvd_mul_of_dvd_right hd 2)⟩, hp, hd, h3⟩
  · rintro ⟨-, hp, hd, h3⟩
    exact ⟨⟨hp, hd, Int.natAbs_ne_zero.mpr hν⟩, h3⟩

theorem two_le_floor {ν : ℤ} {w : ℝ} (hν : ν ≠ 0) (hC : Covers ν w) : 2 ≤ ⌊w⌋₊ :=
  le_floor_of_dvd hν hC Nat.prime_two (dvd_mul_right 2 _)

theorem prod_range_aFac (ν : ℤ) (k : ℕ) :
    ∏ q ∈ range (k + 1), SqEval.aFac ν q = ∏ q ∈ Icc 1 k, SqEval.aFac ν q := by
  symm
  apply prod_subset
  · intro q hq
    rw [mem_Icc] at hq
    rw [mem_range]
    omega
  · intro q hq hq'
    rw [mem_range] at hq
    rw [mem_Icc] at hq'
    have h0 : q = 0 := by omega
    subst h0
    unfold SqEval.aFac
    simp [Nat.not_prime_zero]

/-- The identity prime by prime (no hypothesis). -/
theorem pointwise (ν : ℤ) (p : ℕ) :
    ((if p.Prime then (p : ℝ) / ((p : ℝ) - 1) else 1) *
        (if p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ 1 then (1 - 1 / ((p : ℝ) - 1)) else 1)) *
      ((if p = 2 then (1 / 2 : ℝ) else 1) *
        (if p.Prime ∧ p ≠ 2 then (1 + cw ν p / (p : ℝ) ^ ep p) else 1)) =
    (if p.Prime ∧ p ∣ ν.natAbs ∧ p % 4 = 3 then 1 + 1 / (p : ℝ) else 1) *
      SqEval.aFac ν p := by
  by_cases hp : p.Prime
  swap
  · have h2 : p ≠ 2 := by
      rintro rfl
      exact hp Nat.prime_two
    simp [hp, h2, SqEval.aFac]
  by_cases h2 : p = 2
  · subst h2
    have hd : (2 : ℕ) ∣ 2 * ν.natAbs := dvd_mul_right 2 _
    simp [SqEval.aFac, hd]
    norm_num
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have h1 : ¬ p ∣ 1 := hp.not_dvd_one
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hz : ((p : ℤ) ∣ ν) ↔ p ∣ ν.natAbs := Int.natCast_dvd
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpm2 : (p : ℝ) - 2 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  by_cases hd : p ∣ ν.natAbs
  · have hd2 : p ∣ 2 * ν.natAbs := dvd_mul_of_dvd_right hd 2
    have hcw : cw ν p = -1 := by
      unfold cw
      rw [ite_eq_left hd]
    rcases hmod with h | h
    · have hep : ep p = 1 := by
        unfold ep
        rw [ite_eq_right (by omega)]
      have ha : SqEval.aFac ν p = 1 := by
        unfold SqEval.aFac
        rw [ite_eq_right (by omega)]
      rw [ite_eq_left hp, ite_eq_right (by tauto), ite_eq_right h2, ite_eq_left ⟨hp, h2⟩, ite_eq_right (by omega), ha,
        hcw, hep]
      field_simp
      ring
    · have hep : ep p = 2 := by
        unfold ep
        rw [ite_eq_left h]
      have ha : SqEval.aFac ν p = 1 := by
        unfold SqEval.aFac
        rw [ite_eq_right (by tauto)]
      rw [ite_eq_left hp, ite_eq_right (by tauto), ite_eq_right h2, ite_eq_left ⟨hp, h2⟩, ite_eq_left ⟨hp, hd, h⟩, ha,
        hcw, hep]
      field_simp
      ring
  · have hnd2 : ¬ p ∣ 2 * ν.natAbs := by
      intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
      · exact hd h'
    have hcw : cw ν p = 1 / ((p : ℝ) - 2) := by
      unfold cw
      rw [ite_eq_right hd]
    rcases hmod with h | h
    · have hep : ep p = 1 := by
        unfold ep
        rw [ite_eq_right (by omega)]
      have ha : SqEval.aFac ν p = 1 := by
        unfold SqEval.aFac
        rw [ite_eq_right (by omega)]
      rw [ite_eq_left hp, ite_eq_left ⟨hp, hnd2, h1⟩, ite_eq_right h2, ite_eq_left ⟨hp, h2⟩, ite_eq_right (by tauto), ha,
        hcw, hep]
      field_simp
      ring
    · have hep : ep p = 2 := by
        unfold ep
        rw [ite_eq_left h]
      have ha : SqEval.aFac ν p = 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        unfold SqEval.aFac
        rw [ite_eq_left ⟨hp, h, by rw [hz]; exact hd⟩]
      rw [ite_eq_left hp, ite_eq_left ⟨hp, hnd2, h1⟩, ite_eq_right h2, ite_eq_left ⟨hp, h2⟩, ite_eq_right (by tauto), ha,
        hcw, hep]
      field_simp
      ring

/-- Step (6), the finite identity. -/
theorem identity (ν : ℤ) (w : ℝ) (hν : ν ≠ 0) (hC : Covers ν w) :
    SqModel.vw ν w 1 * UU ν w = finiteConstant ν w := by
  have h2 : 2 ∈ Icc 1 ⌊w⌋₊ := mem_Icc.mpr ⟨by norm_num, two_le_floor hν hC⟩
  have hvw : SqModel.vw ν w 1 =
      (∏ p ∈ Icc 1 ⌊w⌋₊, (if p.Prime then (p : ℝ) / ((p : ℝ) - 1) else 1)) *
        ∏ p ∈ Icc 1 ⌊w⌋₊,
          (if p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ 1 then (1 - 1 / ((p : ℝ) - 1)) else 1) := by
    unfold SqModel.vw Rough.cZ
    rw [prod_filter, prod_filter]
  have hUU : UU ν w =
      (∏ p ∈ Icc 1 ⌊w⌋₊, (if p = 2 then (1 / 2 : ℝ) else 1)) *
        ∏ p ∈ Icc 1 ⌊w⌋₊,
          (if p.Prime ∧ p ≠ 2 then (1 + cw ν p / (p : ℝ) ^ ep p) else 1) := by
    rw [UU_eq, Qset_eq hν hC, prod_filter, prod_ite_eq' (Icc 1 ⌊w⌋₊) 2 (fun _ => (1 / 2 : ℝ)),
      ite_eq_left h2]
  have hF : finiteConstant ν w =
      (∏ p ∈ Icc 1 ⌊w⌋₊,
          (if p.Prime ∧ p ∣ ν.natAbs ∧ p % 4 = 3 then 1 + 1 / (p : ℝ) else 1)) *
        ∏ p ∈ Icc 1 ⌊w⌋₊, SqEval.aFac ν p := by
    unfold finiteConstant
    rw [pf_eq hν hC, prod_filter, prod_range_aFac]
  rw [hvw, hUU, hF]
  simp only [← prod_mul_distrib]
  exact prod_congr rfl (fun p _ => pointwise ν p)

/-! ### (ii) The tail -/

theorem aFac_nonneg (ν : ℤ) (q : ℕ) : 0 ≤ SqEval.aFac ν q :=
  (OwnerSqEvalPins.aFac_bounds ν q).1.le

/-- `P (1 - 1/k) ≤ ∏' aFac ≤ P` with `P` the product over `q ≤ k`. -/
theorem tail_bounds (ν : ℤ) (k : ℕ) (hk : 2 ≤ k) :
    (∏ q ∈ range (k + 1), SqEval.aFac ν q) * (1 - 1 / (k : ℝ)) ≤ ∏' q : ℕ, SqEval.aFac ν q ∧
      ∏' q : ℕ, SqEval.aFac ν q ≤ ∏ q ∈ range (k + 1), SqEval.aFac ν q := by
  have ht := (OwnerSqEvalPins.aFac_multipliable ν).hasProd.tendsto_prod_nat
  set P := ∏ q ∈ range (k + 1), SqEval.aFac ν q with hPdef
  have hP : 0 ≤ P := prod_nonneg (fun q _ => aFac_nonneg ν q)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have key : ∀ n : ℕ, k + 1 ≤ n →
      P * (1 - 1 / (k : ℝ)) ≤ ∏ q ∈ range n, SqEval.aFac ν q ∧
        ∏ q ∈ range n, SqEval.aFac ν q ≤ P := by
    intro n hn
    rw [← prod_sdiff (range_subset_range.mpr hn)]
    set s := range n \ range (k + 1) with hs
    have hmem : ∀ q ∈ s, k + 1 ≤ q := by
      intro q hq
      rw [hs, mem_sdiff, mem_range, mem_range] at hq
      omega
    have hle1 : ∏ q ∈ s, SqEval.aFac ν q ≤ 1 :=
      prod_le_one₀ (fun q _ => aFac_nonneg ν q) (fun q _ => (OwnerSqEvalPins.aFac_bounds ν q).2)
    have hrt := OwnerSqEvalPins.reciprocal_tail (k + 1) (by omega)
    have hsum : ∑ q ∈ s, (1 - SqEval.aFac ν q) ≤ 1 / (k : ℝ) := by
      calc ∑ q ∈ s, (1 - SqEval.aFac ν q)
          ≤ ∑ q ∈ s, (if k + 1 ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) := by
            apply sum_le_sum
            intro q hq
            have hq1 := hmem q hq
            have hd := (OwnerSqEvalPins.aFac_defect_bound ν q).2
            rw [ite_eq_left (show 3 ≤ q by omega)] at hd
            rw [ite_eq_left hq1]
            exact hd
        _ ≤ ∑' q : ℕ, (if k + 1 ≤ q then 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 0) :=
            hrt.1.sum_le_tsum s
              (fun q _ => OwnerSqEvalPins.reciprocal_tail_nonneg (k + 1) q (by omega))
        _ ≤ 1 / (((k + 1 : ℕ) : ℝ) - 1) := hrt.2
        _ = 1 / (k : ℝ) := by
            push_cast
            ring_nf
    have hlow := OwnerSqEvalPins.finite_prod_lower (SqEval.aFac ν)
      (fun q => ⟨aFac_nonneg ν q, (OwnerSqEvalPins.aFac_bounds ν q).2⟩) s
    have hge : 1 - 1 / (k : ℝ) ≤ ∏ q ∈ s, SqEval.aFac ν q := by linarith
    constructor
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hge hP
    · calc (∏ q ∈ s, SqEval.aFac ν q) * P ≤ 1 * P := mul_le_mul_of_nonneg_right hle1 hP
        _ = P := one_mul P
  constructor
  · exact ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨k + 1, fun n hn => (key n hn).1⟩)
  · exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨k + 1, fun n hn => (key n hn).2⟩)

/-- The arithmetic of the tail estimate, for abstract reals. -/
theorem tail_core (KL F P A w : ℝ) (k : ℕ) (hk3 : (3 : ℝ) ≤ k) (hwk : w < (k : ℝ) + 1)
    (hw : 3 ≤ w) (hKL : 0 ≤ KL) (hF : 0 ≤ F) (hP : 0 ≤ P)
    (hA1 : P * (1 - 1 / (k : ℝ)) ≤ A) (hA2 : A ≤ P) :
    0 ≤ KL * (F * P) - KL * A * F ∧ KL * (F * P) - KL * A * F ≤ 2 * (KL * A * F) / w := by
  have hw0 : 0 < w := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hc : 0 ≤ KL * F := mul_nonneg hKL hF
  have e1 : KL * (F * P) - KL * A * F = KL * F * (P - A) := by ring
  rw [e1]
  constructor
  · exact mul_nonneg hc (by linarith)
  · have hPA : P - A ≤ P / k := by
      have : P * (1 - 1 / (k : ℝ)) = P - P / k := by ring
      linarith
    have hA : P / k * (2 * ((k : ℝ) - 1)) ≤ 2 * A := by
      have e : P / k * (2 * ((k : ℝ) - 1)) = 2 * (P * (1 - 1 / (k : ℝ))) := by
        field_simp
      rw [e]
      linarith
    have hw2 : w ≤ 2 * ((k : ℝ) - 1) := by linarith
    have hPk : 0 ≤ P / k := div_nonneg hP hk0.le
    rw [le_div_iff₀ hw0]
    calc KL * F * (P - A) * w
        = KL * F * ((P - A) * w) := by ring
      _ ≤ KL * F * (P / k * (2 * ((k : ℝ) - 1))) := by
          apply mul_le_mul_of_nonneg_left _ hc
          calc (P - A) * w ≤ P / k * w := mul_le_mul_of_nonneg_right hPA hw0.le
            _ ≤ P / k * (2 * ((k : ℝ) - 1)) := mul_le_mul_of_nonneg_left hw2 hPk
      _ ≤ KL * F * (2 * A) := mul_le_mul_of_nonneg_left hA hc
      _ = 2 * (KL * A * F) := by ring

/-- Step (6), the tail estimate. -/
theorem tail (ν : ℤ) (w : ℝ) (hν : ν ≠ 0) (hw : 3 ≤ w) (hC : Covers ν w) :
    0 ≤ SqEval.KL * SqModel.vw ν w 1 * UU ν w - SqEval.Cnu ν ∧
      SqEval.KL * SqModel.vw ν w 1 * UU ν w - SqEval.Cnu ν ≤ 2 * SqEval.Cnu ν / w := by
  have hk3 : 3 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  obtain ⟨hA1, hA2⟩ := tail_bounds ν ⌊w⌋₊ (by omega)
  rw [mul_assoc, identity ν w hν hC]
  unfold finiteConstant SqEval.Cnu
  exact tail_core _ _ _ _ w ⌊w⌋₊ (by exact_mod_cast hk3) (Nat.lt_floor_add_one w) hw
    (by linarith [OwnerSqEvalPins.KL_bounds.1])
    (prod_nonneg (fun q _ => by positivity)) (prod_nonneg (fun q _ => aFac_nonneg ν q)) hA1 hA2

/-! ### (iii) The pins -/

theorem Qset_3_2 : Qset 3 2 = {3} := by
  ext p
  simp only [Qset, oddP, PP, mem_union, mem_filter, Nat.mem_primeFactors, mem_Icc,
    mem_singleton, Nat.floor_ofNat]
  constructor
  · rintro (⟨⟨hp, hd, -⟩, -⟩ | ⟨⟨-, h2⟩, hp, hnd⟩)
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by simpa using hd)
    · exfalso
      have h22 : p = 2 := by
        have := hp.two_le
        omega
      subst h22
      exact hnd (by decide)
  · rintro rfl
    exact Or.inl ⟨⟨Nat.prime_three, by decide, by decide⟩, by decide⟩

theorem Qset_7_3 : Qset 7 3 = {7, 3} := by
  ext p
  simp only [Qset, oddP, PP, mem_union, mem_filter, Nat.mem_primeFactors, mem_Icc,
    mem_insert, mem_singleton, Nat.floor_ofNat]
  have h7 : Nat.Prime 7 := by norm_num
  constructor
  · rintro (⟨⟨hp, hd, -⟩, -⟩ | ⟨⟨-, h3⟩, hp, hnd⟩)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp h7).mp (by simpa using hd))
    · rcases (show p = 2 ∨ p = 3 by have := hp.two_le; omega) with rfl | rfl
      · exact absurd (by decide) hnd
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨⟨h7, by decide, by decide⟩, by decide⟩
    · exact Or.inr ⟨⟨by norm_num, by norm_num⟩, Nat.prime_three, by decide⟩

theorem UU_3_2 : UU 3 2 = 4 / 9 := by
  rw [UU_eq, Qset_3_2, prod_singleton]
  have hcw : cw 3 3 = -1 := by
    unfold cw
    rw [ite_eq_left (by decide)]
  have hep : ep 3 = 2 := by decide
  rw [hcw, hep]
  norm_num

theorem UU_7_3 : UU 7 3 = 80 / 147 := by
  rw [UU_eq, Qset_7_3, prod_insert (by decide), prod_singleton]
  have hcw7 : cw 7 7 = -1 := by
    unfold cw
    rw [ite_eq_left (by decide)]
  have hcw3 : cw 7 3 = 1 / ((3 : ℝ) - 2) := by
    unfold cw
    rw [ite_eq_right (by decide)]
    norm_num
  have hep7 : ep 7 = 2 := by decide
  have hep3 : ep 3 = 2 := by decide
  rw [hcw7, hcw3, hep7, hep3]
  norm_num

theorem aFac_off (ν : ℤ) (q : ℕ) (h : ¬ (q.Prime ∧ q % 4 = 3)) : SqEval.aFac ν q = 1 := by
  unfold SqEval.aFac
  rw [ite_eq_right (by tauto)]

theorem finiteConstant_3_2 : finiteConstant 3 2 = 4 / 3 := by
  unfold finiteConstant
  have hpf : (Int.natAbs 3).primeFactors.filter (fun q : ℕ => q % 4 = 3) = {3} := by
    rw [show Int.natAbs 3 = 3 by rfl, Nat.Prime.primeFactors Nat.prime_three]
    decide
  rw [hpf, prod_singleton, Nat.floor_ofNat, prod_range_succ, prod_range_succ, prod_range_succ,
    prod_range_zero, aFac_off 3 0 (by norm_num), aFac_off 3 1 (by norm_num),
    aFac_off 3 2 (by norm_num)]
  norm_num

theorem finiteConstant_7_3 : finiteConstant 7 3 = 20 / 21 := by
  unfold finiteConstant
  have h7 : Nat.Prime 7 := by norm_num
  have hpf : (Int.natAbs 7).primeFactors.filter (fun q : ℕ => q % 4 = 3) = {7} := by
    rw [show Int.natAbs 7 = 7 by rfl, Nat.Prime.primeFactors h7]
    decide
  have ha3 : SqEval.aFac 7 3 = 1 - 1 / ((3 : ℝ) * ((3 : ℝ) - 1)) := by
    unfold SqEval.aFac
    rw [ite_eq_left ⟨Nat.prime_three, by decide, by decide⟩]
    norm_num
  rw [hpf, prod_singleton, Nat.floor_ofNat, prod_range_succ, prod_range_succ, prod_range_succ,
    prod_range_succ, prod_range_zero, aFac_off 7 0 (by norm_num), aFac_off 7 1 (by norm_num),
    aFac_off 7 2 (by norm_num), ha3]
  norm_num

theorem covers_2_2 : Covers 2 2 := by
  intro p hp
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hp
  have hd' : p ∣ 2 ^ 2 := by simpa using hd
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hd'
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  exact_mod_cast hle

theorem not_covers_3_2 : ¬ Covers 3 2 := by
  intro h
  have h3 := h 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by decide⟩)
  norm_num at h3

theorem not_covers_7_3 : ¬ Covers 7 3 := by
  intro h
  have h7 := h 7 (Nat.mem_primeFactors.mpr ⟨by norm_num, by decide, by decide⟩)
  norm_num at h7

/-- Route step (6): `SqEvalPlan.Constant`. -/
theorem constant : SqEvalPlan.Constant :=
  ⟨fun ν w hν hC => identity ν w hν hC, fun ν w hν hw hC => tail ν w hν hw hC,
    UU_3_2, UU_7_3, finiteConstant_3_2, finiteConstant_7_3, covers_2_2, not_covers_3_2,
    not_covers_7_3⟩

end SqConst1462
