import SqVrReindex1431
import SqVrPolynomial1431

noncomputable section
open Classical Finset ArithmeticFunction SqVrArithmetic1431 SqVrReindex1431
namespace SqVrTail1431

def tail (ν : ℤ) (w E : ℝ) (r N : ℕ) : ℝ :=
  ∑ d ∈ (primorial ν w r N).divisors.filter (fun d => E < ((r*d : ℕ) : ℝ)),
    Cof2Plan.mu d / (d.totient : ℝ)

lemma vr_tail (y : ℝ) (hy : 1 ≤ y) (ν : ℤ) (w : ℝ) (r N : ℕ)
    (hr : Cof2Plan.Pfr 1 ν w r) (hrN : Nat.Coprime r N) :
    TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊
      (fun e => ((Cof2Plan.Wmod y 1 ν w e : ℝ) : ℂ)) r N =
    ((Rough.cZ w * Cof2Plan.mu r / (r.totient : ℝ) *
      (SqPlan.Gr ν w r N - tail ν w (y ^ (1 / 100 : ℝ)) r N) : ℝ) : ℂ) := by
  rw [vr_real y hy, reindex ν w _ r N hr hrN]
  have hs := Finset.sum_filter_add_sum_filter_not (primorial ν w r N).divisors
    (fun d => ((r*d : ℕ) : ℝ) ≤ y ^ (1 / 100 : ℝ))
    (fun d => Cof2Plan.mu d / (d.totient : ℝ))
  simp only [not_le] at hs
  rw [full_sum] at hs
  have ht : (∑ d ∈ (primorial ν w r N).divisors.filter
      (fun d => ((r*d : ℕ) : ℝ) ≤ y ^ (1 / 100 : ℝ)), Cof2Plan.mu d / (d.totient : ℝ)) =
      SqPlan.Gr ν w r N - tail ν w (y ^ (1 / 100 : ℝ)) r N := by
    unfold tail
    linarith
  rw [ht]
  congr 1
  ring

lemma mu_abs_le_one (n : ℕ) : |Cof2Plan.mu n| ≤ 1 := by
  unfold Cof2Plan.mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

lemma rankin (ν : ℤ) (w E σ : ℝ) (r N : ℕ) (hE : 0 < E) (hσ : 0 ≤ σ) :
    |tail ν w E r N| ≤ ((r : ℝ) / E)^σ *
      ∏ p ∈ primes ν w r N, (1 + (p : ℝ)^σ / ((p : ℝ) - 1)) := by
  let D := (primorial ν w r N).divisors
  let T := D.filter (fun d => E < ((r*d : ℕ) : ℝ))
  have hA : 0 ≤ ((r : ℝ) / E)^σ := Real.rpow_nonneg (by positivity) _
  calc
    |tail ν w E r N| ≤ ∑ d ∈ T, |Cof2Plan.mu d / (d.totient : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ T, ((r : ℝ) / E)^σ * ((d : ℝ)^σ / (d.totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hEd : E < (r : ℝ) * (d : ℝ) := by simpa using (mem_filter.mp hd).2
      have hφ : 0 ≤ (d.totient : ℝ) := Nat.cast_nonneg _
      have hm : 1 ≤ (((r : ℝ) / E) * (d : ℝ))^σ := by
        apply Real.one_le_rpow _ hσ
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ hE).mpr (by simpa using hEd.le)
      rw [Real.mul_rpow (by positivity) (by positivity)] at hm
      rw [abs_div, abs_of_nonneg hφ, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((mu_abs_le_one d).trans hm) hφ
    _ ≤ ∑ d ∈ D, ((r : ℝ) / E)^σ * ((d : ℝ)^σ / (d.totient : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro d hd _
      positivity
    _ = ((r : ℝ) / E)^σ * ∑ d ∈ D, (d : ℝ)^σ / (d.totient : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [euler_pow (prod_squarefree ν w r N), prod_factors]

lemma cz_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  exact div_nonneg (by positivity) (by linarith)

lemma prime_power_le (w : ℝ) (hw : 1 < w) (p : ℕ) (hp : p.Prime) (hpw : (p : ℝ) ≤ w) :
    (p : ℝ)^(1 / Real.log w) ≤ Real.exp 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hwlog := Real.log_pos hw
  rw [Real.rpow_def_of_pos hp0]
  apply Real.exp_le_exp.mpr
  rw [mul_one_div, div_le_one hwlog]
  exact Real.log_le_log hp0 hpw

lemma prime_envelope (p : ℕ) (hp : p.Prime) (u : ℝ) (hu : u ≤ Real.exp 1) :
    1 + u / ((p : ℝ) - 1) ≤ ((p : ℝ) / ((p : ℝ) - 1))^3 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have ht : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
  have he : u ≤ 3 := hu.trans Real.exp_one_lt_three.le
  have hid : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp
    ring
  rw [hid]
  simpa only [div_eq_mul_inv, one_mul] using
    SqVrPolynomial1431.cube_envelope u (1 / ((p : ℝ) - 1)) he ht

lemma product_envelope (ν : ℤ) (w : ℝ) (r N : ℕ) (hw : 1 < w) :
    (∏ p ∈ primes ν w r N, (1 + (p : ℝ)^(1 / Real.log w) / ((p : ℝ) - 1))) ≤
      Rough.cZ w ^ 3 := by
  let P := (Icc 1 ⌊w⌋₊).filter Nat.Prime
  have hsub : primes ν w r N ⊆ P := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, prime_mem hp⟩
  have hlocal : ∀ p ∈ P, (1 + (p : ℝ)^(1 / Real.log w) / ((p : ℝ) - 1)) ≤
      ((p : ℝ) / ((p : ℝ) - 1))^3 := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    apply prime_envelope p hp'
    exact prime_power_le w hw p hp' ((Nat.le_floor_iff' hp'.ne_zero).mp
      (mem_Icc.mp (mem_filter.mp hp).1).2)
  have hnonneg : ∀ p ∈ P, 0 ≤ 1 + (p : ℝ)^(1 / Real.log w) / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    exact add_nonneg zero_le_one (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))
  calc
    _ ≤ ∏ p ∈ P, (1 + (p : ℝ)^(1 / Real.log w) / ((p : ℝ) - 1)) := by
      apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp => hnonneg p (hsub hp))
      intro p hp _
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have : 0 ≤ (p : ℝ)^(1 / Real.log w) / ((p : ℝ) - 1) := by
        apply div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
      linarith
    _ ≤ ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1))^3 := Finset.prod_le_prod₀ hnonneg hlocal
    _ = _ := Finset.prod_pow _ _ _

lemma cz_log (hPB : Cof2Plan.PrimeBounds) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : ℝ, 3 ≤ w → Rough.cZ w ≤ C * Real.log w := by
  obtain ⟨C, hC⟩ := hPB.2
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro w hw
  have hEq : Rough.cZ w = ∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime,
      (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hEq]
  exact (hC w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg (by linarith)))

end SqVrTail1431
