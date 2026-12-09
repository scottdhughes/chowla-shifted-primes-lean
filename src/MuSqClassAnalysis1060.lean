import MuSqClassArithmetic1060

namespace MuSqClassAnalysis1060
open Finset Filter MuSqFinite1060 MuSqClassArithmetic1060
local notation "μ" => fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℝ)

lemma log_rpow_threshold (A : ℝ) :
    ∃ X : ℝ, 4 ≤ X ∧ ∀ x : ℝ, X ≤ x → Real.log x ^ A ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X 4, le_max_right _ _, ?_⟩
  intro x hx
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hh := hX x ((le_max_left _ _).trans hx)
  have hh' : |Real.log x ^ A| ≤ x := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (show 0 ≤ x by linarith)] using hh
  exact (le_abs_self _).trans hh'

lemma decay_compare {x y A : ℝ} (hx : 1 < x) (hy : 1 < y) (hA : 0 ≤ A)
    (hlog : Real.log x ≤ 2 * Real.log y) :
    Real.log y ^ (-A) ≤ (2 : ℝ)^A * Real.log x ^ (-A) := by
  have hLx : 0 < Real.log x := Real.log_pos hx
  have hLy : 0 < Real.log y := Real.log_pos hy
  have hp := Real.rpow_le_rpow hLx.le hlog hA
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hLy.le] at hp
  rw [Real.rpow_neg hLy.le, Real.rpow_neg hLx.le]
  have hdiv : (1 : ℝ) / (Real.log y ^ A) ≤ (2 : ℝ)^A / (Real.log x ^ A) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hLy A) (Real.rpow_pos_of_pos hLx A)).mpr
    simpa only [one_mul] using hp
  simpa only [div_eq_mul_inv, one_mul] using hdiv


lemma trivial_from_coefficient (d c : ℕ) {x A C : ℝ} (hx : 2 ≤ x)
    (hcoef : Real.log x ^ A ≤ C * (d : ℝ)^6) :
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ c [MOD d^2]), μ n| ≤
      C * (d : ℝ)^6 * x * Real.log x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  calc
    _ ≤ (⌊x⌋₊ : ℝ) := class_trivial d c ⌊x⌋₊
    _ ≤ x := Nat.floor_le hx0.le
    _ ≤ _ := by
      rw [Real.rpow_neg hL.le]
      change x ≤ C * (d : ℝ)^6 * x / (Real.log x ^ A)
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hL A)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hcoef hx0.le]

lemma small_gcd_bound {A K : ℝ} (hA : 0 < A)
    (hK : ∀ q c : ℕ, 1 ≤ q → Nat.Coprime c q → ∀ y : ℝ, 2 ≤ y →
      |∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n : ℕ => n ≡ c [MOD q]), μ n| ≤
        K * (q : ℝ)^3 * y * Real.log y ^ (-A))
    (hK0 : 0 ≤ K) (d c : ℕ) (hd : 1 ≤ d) {x : ℝ} (hx : 4 ≤ x)
    (htsmall : (Nat.gcd c (d^2) : ℝ) ≤ Real.sqrt x) :
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ c [MOD d^2]), μ n| ≤
      (K * (2 : ℝ)^A) * (d : ℝ)^6 * x * Real.log x ^ (-A) := by
  let t := Nat.gcd c (d^2)
  let Q := d^2/t
  let a := c/t
  let y := x/(t : ℝ)
  have ht : 0 < t := gcd_pos hd c
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hx0 : 0 < x := by linarith
  have hsq : (Real.sqrt x)^2 = x := Real.sq_sqrt hx0.le
  have hys : Real.sqrt x ≤ y := by
    apply (le_div_iff₀ ht0).mpr
    nlinarith [mul_le_mul_of_nonneg_left htsmall (Real.sqrt_nonneg x)]
  have hy2 : 2 ≤ y := by nlinarith [Real.sqrt_nonneg x]
  have hy0 : 0 ≤ y := by linarith
  have hyx : y ≤ x := div_le_self hx0.le ht1
  have hQpos : 1 ≤ Q := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (pow_pos (by omega : 0 < d) 2) (Nat.gcd_dvd_right c (d^2))
    · exact ht
  have hQ : (Q : ℝ)^3 ≤ (d : ℝ)^6 := by
    have hq : Q ≤ d^2 := Nat.div_le_self _ _
    have hr : (Q : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast hq
    calc
      _ ≤ ((d : ℝ)^2)^3 := pow_le_pow_left₀ (by positivity) hr 3
      _ = _ := by ring
  have hlog : Real.log x ≤ 2*Real.log y := by
    have hxy : x ≤ y^2 := by nlinarith [Real.sqrt_nonneg x]
    have hh := Real.log_le_log hx0 hxy
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hdec := decay_compare (by linarith : 1 < x) (by linarith : 1 < y) hA.le hlog
  have hAP := hK Q a hQpos (reduced_coprime hd c) y hy2
  rw [real_prefix_reindex d c hd x, abs_mul]
  calc
    _ ≤ 1 * |∑ m ∈ (Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m ≡ a [MOD Q]), μ m| :=
      mul_le_mul_of_nonneg_right (mu_abs t) (abs_nonneg _)
    _ ≤ K * (Q : ℝ)^3 * y * Real.log y ^ (-A) := by simpa only [one_mul] using hAP
    _ ≤ K * (d : ℝ)^6 * x * ((2 : ℝ)^A * Real.log x ^ (-A)) := by
      apply mul_le_mul _ hdec (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
      apply mul_le_mul _ hyx hy0 (by positivity)
      exact mul_le_mul_of_nonneg_left hQ hK0
    _ = _ := by ring

theorem main : TwoPlan.MuSqClass := by
  intro hap A hA
  obtain ⟨K, hK⟩ := hap A hA
  obtain ⟨X, hX4, hX⟩ := log_rpow_threshold A
  let K0 := max K 0
  let C := max (K0 * (2 : ℝ)^A) (max (Real.log X ^ A) 1)
  have hK0 : 0 ≤ K0 := le_max_right _ _
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCX : Real.log X ^ A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : K0 * (2 : ℝ)^A ≤ C := le_max_left _ _
  have hK' : ∀ q c : ℕ, 1 ≤ q → Nat.Coprime c q → ∀ y : ℝ, 2 ≤ y →
      |∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n : ℕ => n ≡ c [MOD q]), μ n| ≤
        K0 * (q : ℝ)^3 * y * Real.log y ^ (-A) := by
    intro q c hq hc y hy
    apply (hK q c hq hc y hy).trans
    have hKK : K ≤ K0 := le_max_left _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKK (by positivity)) (by linarith))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  refine ⟨C, ?_⟩
  intro d c hd x hx
  have hx0 : 0 < x := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd6 : (1 : ℝ) ≤ (d : ℝ)^6 := one_le_pow₀ hd1
  by_cases hlarge : X ≤ x
  · have hx4 : 4 ≤ x := hX4.trans hlarge
    by_cases hts : (Nat.gcd c (d^2) : ℝ) ≤ Real.sqrt x
    · apply (small_gcd_bound hA hK' hK0 d c hd hx4 hts).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCK (by positivity)) hx0.le)
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    · apply trivial_from_coefficient d c hx
      have htlarge : Real.sqrt x < (Nat.gcd c (d^2) : ℝ) := lt_of_not_ge hts
      have htq : (Nat.gcd c (d^2) : ℝ) ≤ (d : ℝ)^2 := by
        exact_mod_cast Nat.le_of_dvd (pow_pos (by omega : 0 < d) 2) (Nat.gcd_dvd_right c (d^2))
      have hxd4 : x ≤ (d : ℝ)^4 := by
        have hsq := Real.sq_sqrt hx0.le
        have hs := pow_le_pow_left₀ (Real.sqrt_nonneg x) (htlarge.le.trans htq) 2
        nlinarith
      have hd46 : (d : ℝ)^4 ≤ (d : ℝ)^6 := pow_le_pow_right₀ hd1 (by norm_num : 4 ≤ 6)
      exact (hX x hlarge).trans (hxd4.trans (hd46.trans (le_mul_of_one_le_left (by positivity) hC1)))
  · apply trivial_from_coefficient d c hx
    have hl : Real.log x ≤ Real.log X := Real.log_le_log hx0 (le_of_not_ge hlarge)
    have hp := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hl hA.le
    exact hp.trans (hCX.trans (le_mul_of_one_le_right (by linarith : 0 ≤ C) hd6))

end MuSqClassAnalysis1060
