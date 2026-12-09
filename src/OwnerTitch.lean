import TitchDefs

/-! Consistency checks of `TitchDefs`: the product defining `A_{k,h}` converges absolutely
for `Re s > 0` (`Titch.MultPin`). -/

namespace OwnerTitch

open Finset Titch

lemma pow_sub_one_bound (z : ℂ) (hz : ‖z‖ ≤ 1) (k : ℕ) : ‖(1 - z) ^ k - 1‖ ≤ (2 ^ k - 1) * ‖z‖ := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : (1 - z) ^ (n + 1) - 1 = (1 - z) * ((1 - z) ^ n - 1) - z := by ring
    have h2 : ‖1 - z‖ ≤ 2 := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have h3 : (0 : ℝ) ≤ (2 ^ n - 1) * ‖z‖ :=
      mul_nonneg (by have := one_le_pow₀ (M₀ := ℝ) (n := n) one_le_two; linarith) (norm_nonneg _)
    calc ‖(1 - z) ^ (n + 1) - 1‖ = ‖(1 - z) * ((1 - z) ^ n - 1) - z‖ := by rw [h1]
      _ ≤ ‖(1 - z) * ((1 - z) ^ n - 1)‖ + ‖z‖ := norm_sub_le _ _
      _ = ‖1 - z‖ * ‖(1 - z) ^ n - 1‖ + ‖z‖ := by rw [norm_mul]
      _ ≤ 2 * ((2 ^ n - 1) * ‖z‖) + ‖z‖ := by
          have := mul_le_mul h2 ih (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
          linarith
      _ = (2 ^ (n + 1) - 1) * ‖z‖ := by ring

/-- The factor at a prime `q ∤ h` is `1 + O_k(q^{-1-σ} + q^{-2})`. -/
lemma factor_bound (k : ℕ) (h : ℤ) (s : ℂ) (hs : 0 < s.re) (q : ℕ) (hq : q.Prime) (hqh : ¬ (q : ℤ) ∣ h) :
    ‖locFactor k h q s - 1‖ ≤ 2 ^ (k + 2) * ((q : ℝ) ^ (-s.re) / q) + 4 * (1 / (q : ℝ) ^ 2) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq0 : (0 : ℝ) < q := by linarith
  set z : ℂ := (q : ℂ) ^ (-s) with hz
  have hzn : ‖z‖ = (q : ℝ) ^ (-s.re) := by
    rw [hz, Complex.norm_natCast_cpow_of_pos hq.pos]; simp
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hzn]; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hq1 : (q : ℂ) - 1 ≠ 0 := by
    have : ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by linarith : (q : ℝ) - 1 ≠ 0)
  have hF : locFactor k h q s - 1 = ((q : ℂ) * (1 - (1 - z) ^ k) - 1) / ((q : ℂ) - 1) ^ 2 := by
    unfold locFactor; rw [if_neg hqh]; field_simp; ring
  have hden : ‖((q : ℂ) - 1) ^ 2‖ = ((q : ℝ) - 1) ^ 2 := by
    have : ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_pow, this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hnum : ‖(q : ℂ) * (1 - (1 - z) ^ k) - 1‖ ≤ (q : ℝ) * (2 ^ k * ‖z‖) + 1 := by
    have h1 : ‖(1 : ℂ) - (1 - z) ^ k‖ ≤ 2 ^ k * ‖z‖ := by
      rw [← norm_neg]; simp only [neg_sub]
      have := pow_sub_one_bound z hz1 k
      have h0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg _
      nlinarith
    calc ‖(q : ℂ) * (1 - (1 - z) ^ k) - 1‖ ≤ ‖(q : ℂ) * (1 - (1 - z) ^ k)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = (q : ℝ) * ‖(1 : ℂ) - (1 - z) ^ k‖ + 1 := by rw [norm_mul, Complex.norm_natCast, norm_one]
      _ ≤ (q : ℝ) * (2 ^ k * ‖z‖) + 1 := by gcongr
  have hden2 : (q : ℝ) ^ 2 / 4 ≤ ((q : ℝ) - 1) ^ 2 := by nlinarith
  have hden3 : (0 : ℝ) < ((q : ℝ) - 1) ^ 2 := by nlinarith
  rw [hF, norm_div, hden, hzn] at *
  rw [div_le_iff₀ hden3]
  have hzpos : (0 : ℝ) ≤ (q : ℝ) ^ (-s.re) := Real.rpow_nonneg hq0.le _
  have e1 : 2 ^ (k + 2) * ((q : ℝ) ^ (-s.re) / q) + 4 * (1 / (q : ℝ) ^ 2) =
      (4 * ((q : ℝ) * (2 ^ k * (q : ℝ) ^ (-s.re)) + 1)) / (q : ℝ) ^ 2 := by
    field_simp; ring
  rw [e1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hnum' : ‖(q : ℂ) * (1 - (1 - z) ^ k) - 1‖ ≤ (q : ℝ) * (2 ^ k * (q : ℝ) ^ (-s.re)) + 1 := by
    simpa [hzn] using hnum
  have hpos : (0 : ℝ) ≤ (q : ℝ) * (2 ^ k * (q : ℝ) ^ (-s.re)) + 1 := by positivity
  calc ‖(q : ℂ) * (1 - (1 - z) ^ k) - 1‖ * (q : ℝ) ^ 2
      ≤ ((q : ℝ) * (2 ^ k * (q : ℝ) ^ (-s.re)) + 1) * (q : ℝ) ^ 2 := by gcongr
    _ ≤ 4 * ((q : ℝ) * (2 ^ k * (q : ℝ) ^ (-s.re)) + 1) * ((q : ℝ) - 1) ^ 2 := by nlinarith

lemma summable_majorant (k : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun n : ℕ => 2 ^ (k + 2) * ((n : ℝ) ^ (-σ) / n) + 4 * (1 / (n : ℝ) ^ 2)) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (1 + σ)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have h2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
    have := Real.summable_one_div_nat_pow (p := 2); exact this.mpr (by norm_num)
  have e : (fun n : ℕ => (n : ℝ) ^ (-σ) / n) = fun n : ℕ => 1 / (n : ℝ) ^ (1 + σ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by linarith : (1 + σ) ≠ 0)]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.rpow_add hn0, Real.rpow_one, Real.rpow_neg hn0.le]; field_simp
  exact ((e ▸ h1).mul_left _).add (h2.mul_left _)

theorem multPin : Titch.MultPin := by
  intro k h s hh hs
  have hsum : Summable (fun q : Nat.Primes => ‖locFactor k h (q : ℕ) s - 1‖) := by
    classical
    -- majorant: the bound of `factor_bound` plus the finitely many terms with `q ∣ h`
    set g : ℕ → ℝ := fun n => 2 ^ (k + 2) * ((n : ℝ) ^ (-s.re) / n) + 4 * (1 / (n : ℝ) ^ 2) with hg
    set e : ℕ → ℝ := fun n => if (n : ℤ) ∣ h ∧ n.Prime then ‖locFactor k h n s - 1‖ else 0 with he
    have hgs : Summable g := summable_majorant k s.re hs
    have hes : Summable e := by
      apply summable_of_ne_finset_zero (s := Finset.Icc 0 h.natAbs)
      intro n hn
      by_contra hc
      have hn' : (n : ℤ) ∣ h ∧ n.Prime := by
        by_contra hc'; exact hc (by simp [he, hc'])
      have : n ∣ h.natAbs := Int.natCast_dvd.mp hn'.1
      exact hn (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_dvd (Int.natAbs_pos.mpr hh) this⟩)
    have hge : Summable (fun n : ℕ => g n + e n) := hgs.add hes
    have hinj : Function.Injective (fun q : Nat.Primes => (q : ℕ)) := Nat.Primes.coe_nat_injective
    refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) (hge.comp_injective hinj)
    by_cases hd : ((q : ℕ) : ℤ) ∣ h
    · have : e (q : ℕ) = ‖locFactor k h (q : ℕ) s - 1‖ := by simp [he, hd, q.prop]
      have hg0 : 0 ≤ g (q : ℕ) := by
        simp only [hg]
        have : (0 : ℝ) ≤ ((q : ℕ) : ℝ) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        positivity
      simp only [Function.comp]; linarith
    · have h1 := factor_bound k h s hs (q : ℕ) q.prop hd
      have : e (q : ℕ) = 0 := by simp [he, hd]
      simp only [Function.comp]; rw [this]; simpa [hg] using h1
  refine ⟨hsum, ?_⟩
  have := multipliable_one_add_of_summable (f := fun q : Nat.Primes => locFactor k h (q : ℕ) s - 1) hsum
  simpa using this


end OwnerTitch
