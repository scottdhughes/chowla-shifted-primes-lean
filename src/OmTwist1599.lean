import OwnerOmModelPins
import SqTwistPlan
import OmTwistCert1599

/-! Local route (A) prework. No gate submission.
The only theorem hypotheses are the two unchanged closed plan statements.
The range `2 ≤ Y < exp 1` is handled by the trivial bound. -/
namespace OmTwist1599
open Finset ArithmeticFunction

noncomputable def f {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (n : ℕ) : ℂ :=
  OmModel.zOm z n * χ n
noncomputable def lam {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (n : ℕ) : ℂ :=
  f χ z n * (vonMangoldt n : ℂ)

lemma f_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖f χ z n‖ ≤ 1 := by
  simpa [f, norm_mul, OwnerOmModelPins.zOm_norm z n hz] using χ.norm_le_one n

lemma f_mul {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (m n : ℕ)
    (hm : m ≠ 0) (hn : n ≠ 0) : f χ z (m * n) = f χ z m * f χ z n := by
  simp only [f, OwnerOmModelPins.zOm_mul z m n hm hn, Nat.cast_mul, map_mul]
  ring

lemma lam_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖lam χ z n‖ ≤ 2 * vonMangoldt n := by
  have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have h := mul_le_mul_of_nonneg_right (f_norm χ z hz n) hv
  simp only [one_mul] at h
  simpa only [lam, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv,
    one_mul] using h.trans (by linarith : vonMangoldt n ≤ 2 * vonMangoldt n)

lemma convolution {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (n : ℕ) (_hn : 1 ≤ n) :
    f χ z n * (Real.log n : ℂ) =
      ∑ a ∈ n.divisorsAntidiagonal, lam χ z a.1 * f χ z a.2 := by
  calc
    _ = ∑ a ∈ n.divisorsAntidiagonal, f χ z n * (vonMangoldt a.1 : ℂ) := by
      rw [← mul_sum, Nat.sum_divisorsAntidiagonal (fun a _ : ℕ => (vonMangoldt a : ℂ))]
      congr 1
      exact_mod_cast (vonMangoldt_sum (n := n)).symm
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      rw [← (Nat.mem_divisorsAntidiagonal.mp ha).1,
        f_mul χ z a.1 a.2 (Nat.left_ne_zero_of_mem_divisorsAntidiagonal ha)
          (Nat.right_ne_zero_of_mem_divisorsAntidiagonal ha)]
      simp only [lam]
      ring

lemma prime_power_error {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (hz : ‖z‖ = 1)
    (t : ℝ) :
    ‖∑ n ∈ Icc 1 ⌊t⌋₊, lam χ z n - z * ∑ n ∈ Icc 1 ⌊t⌋₊, χ n * (vonMangoldt n : ℂ)‖ ≤
      2 * (Chebyshev.psi t - Chebyshev.theta t) := by
  classical
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have hset : Ioc 0 ⌊t⌋₊ = Icc 1 ⌊t⌋₊ := by ext n; simp; omega
  rw [hset, sum_filter, mul_sum, ← sum_sub_distrib, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · simp [hp, lam, f, OmModel.zOm, cardFactors_apply_prime hp, mul_assoc]
  · simp only [hp, not_false_eq_true, ite_true]
    have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hnorm : ‖OmModel.zOm z n - z‖ ≤ 2 := by
      calc
        _ ≤ ‖OmModel.zOm z n‖ + ‖z‖ := norm_sub_le _ _
        _ = 2 := by rw [OwnerOmModelPins.zOm_norm z n hz, hz]; norm_num
    have heq : lam χ z n - z * (χ n * (vonMangoldt n : ℂ)) =
        (OmModel.zOm z n - z) * χ n * (vonMangoldt n : ℂ) := by
      simp only [lam, f]; ring
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans
        (by nlinarith [χ.norm_le_one n])) hv

/-- A completely explicit uniform absorption bound; no asymptotic cutoff. -/
lemma sqrt_absorb (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
      Real.sqrt x ≤ K * x * Real.log x ^ (-B) := by
  refine ⟨(2 * B) ^ B, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have he : 0 < (2 * B)⁻¹ := by positivity
  have h := Real.log_le_rpow_div hx0.le he
  have hp := Real.rpow_le_rpow hL.le h hB.le
  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx0.le, inv_inv] at hp
  have heq : (2 * B)⁻¹ * B = (1 / 2 : ℝ) :=
    OmTwistCert1599.half_exponent B (2 * B)⁻¹ (mul_inv_cancel₀ (by positivity))
  rw [heq, ← Real.sqrt_eq_rpow] at hp
  have hc : Real.log x ^ B * Real.log x ^ (-B) = 1 := by
    rw [← Real.rpow_add hL]; simp
  have hh := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ Real.sqrt x * Real.log x ^ (-B) by positivity)
  have hs := Real.sq_sqrt hx0.le
  calc
    Real.sqrt x = Real.log x ^ B * (Real.sqrt x * Real.log x ^ (-B)) := by
      calc
        _ = Real.sqrt x * (Real.log x ^ B * Real.log x ^ (-B)) := by rw [hc, mul_one]
        _ = _ := by ring
    _ ≤ (Real.sqrt x * (2 * B) ^ B) * (Real.sqrt x * Real.log x ^ (-B)) := hh
    _ = (2 * B) ^ B * x * Real.log x ^ (-B) :=
      OmTwistCert1599.product_absorb _ _ _ _ (by nlinarith [hs])

lemma lam_bound (hP : SqTwistPlan.PsiNonprincipal) (hPsi : Sq.PsiBody)
    (B : ℝ) (hB : 0 < B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → χ.conductor ≠ 1 →
      ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℝ, 2 ≤ t →
        ‖∑ n ∈ Icc 1 ⌊t⌋₊, lam χ z n‖ ≤ D * q * t * Real.log t ^ (-B) := by
  obtain ⟨C, hC⟩ := hP hPsi B hB
  obtain ⟨E, hE⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨K, hK, hKx⟩ := sqrt_absorb B hB
  let D := max C 0 + 2 * max E 0 * K + 1
  have hD : 1 ≤ D := by
    have h0 : 0 ≤ 2 * max E 0 * K := by positivity
    dsimp [D]; linarith [le_max_right C 0]
  refine ⟨D, hD, ?_⟩
  intro q χ hq hc z hz t ht
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht0 : 0 ≤ t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hw : 0 ≤ t * Real.log t ^ (-B) := by positivity
  have hp := hC q χ hq hc t ht
  have he := prime_power_error χ z hz t
  have hEs : Chebyshev.psi t - Chebyshev.theta t ≤ max E 0 * Real.sqrt t :=
    (hE t).trans (mul_le_mul_of_nonneg_right (le_max_left E 0) (Real.sqrt_nonneg t))
  have herr : ‖∑ n ∈ Icc 1 ⌊t⌋₊, lam χ z n -
      z * ∑ n ∈ Icc 1 ⌊t⌋₊, χ n * (vonMangoldt n : ℂ)‖ ≤
      (2 * max E 0 * K) * t * Real.log t ^ (-B) := by
    have h := mul_le_mul_of_nonneg_left (hKx t ht) (show 0 ≤ 2 * max E 0 by positivity)
    nlinarith
  have htri := norm_le_norm_sub_add (∑ n ∈ Icc 1 ⌊t⌋₊, lam χ z n)
    (z * ∑ n ∈ Icc 1 ⌊t⌋₊, χ n * (vonMangoldt n : ℂ))
  rw [norm_mul, hz, one_mul] at htri
  have hcoeff : C * (q : ℝ) + 2 * max E 0 * K ≤ D * q := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    have h2 := mul_le_mul_of_nonneg_left hqR (show 0 ≤ 2 * max E 0 * K by positivity)
    dsimp [D]; nlinarith
  have hm := mul_le_mul_of_nonneg_right hcoeff hw
  nlinarith

lemma trivial {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (hz : ‖z‖ = 1)
    (Y : ℝ) (hY : 0 ≤ Y) : ‖∑ n ∈ Icc 1 ⌊Y⌋₊, f χ z n‖ ≤ Y := by
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, (1 : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum fun n _ => f_norm χ z hz n)
    _ = (⌊Y⌋₊ : ℝ) := by simp
    _ ≤ Y := Nat.floor_le hY

/-- Gate interface: hypotheses occur in exactly the future `--uses` order. -/
theorem main_of (hP : SqTwistPlan.PsiNonprincipal) (hM : SqTwistPlan.MeanFromLam) :
    OmModel.MainOmTwist := by
  intro hPsi A hA
  let a := max A 1
  have ha : 1 ≤ a := le_max_right _ _
  have hAa : A ≤ a := le_max_left _ _
  obtain ⟨D, hD, hLam⟩ := lam_bound hP hPsi (a + 1) (by linarith)
  obtain ⟨C, hC⟩ := hM a ha
  let R := max (C * D) 1
  refine ⟨R, ?_⟩
  intro q χ hq hc z hz Y hY
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hY0 : 0 ≤ Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos (by linarith)
  have hR : 1 ≤ R := le_max_right _ _
  change ‖∑ n ∈ Icc 1 ⌊Y⌋₊, f χ z n‖ ≤ _
  by_cases hlog : 1 ≤ Real.log Y
  · have hM0 : 1 ≤ D * (q : ℝ) := by nlinarith
    have h := hC (f χ z) (lam χ z) (D * q) hM0
      (f_norm χ z hz) (lam_norm χ z hz) (convolution χ z)
      (fun t ht => hLam q χ hq hc z hz t ht) Y hY
    have hp : Real.log Y ^ (-a) ≤ Real.log Y ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hlog (neg_le_neg hAa)
    have hCD : C * D ≤ R := le_max_left _ _
    have hfac : 0 ≤ (q : ℝ) * Y * Real.log Y ^ (-a) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hCD hfac
    have h2 := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ R * (q : ℝ) * Y by positivity)
    nlinarith
  · have hpow : 1 ≤ Real.log Y ^ (-A) := by
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hL (lt_of_not_ge hlog).le (by linarith)
    have htr := trivial χ z hz Y hY0
    have hrq : 1 ≤ R * (q : ℝ) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ R * (q : ℝ) * Y by positivity)
    nlinarith
end OmTwist1599
