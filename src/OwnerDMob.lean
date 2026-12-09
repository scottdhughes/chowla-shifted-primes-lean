import OwnerWPins
import T3Moments1099

/-!
Audit check after freezing WeightedDefs: `Weighted.MainDMob` (thm:divisor from thm:weighted, the form of
thm:mobius) is provable as frozen, from `TruncPlan.RecipAbs`.
-/

namespace OwnerDMob

open Finset

theorem tauR_multNN (C : ℕ) : Trunc.MultNN (fun n : ℕ => (TypeI.tau C n : ℝ)) := by
  refine ⟨?_, ?_, fun n => Nat.cast_nonneg _⟩
  · show ((TypeI.tau C 1 : ℕ) : ℝ) = 1
    rw [TruncPinsPf1211.tau_at_one]
    norm_num
  · intro m n h
    show ((TypeI.tau C (m * n) : ℕ) : ℝ) = (TypeI.tau C m : ℝ) * (TypeI.tau C n : ℝ)
    have hmul : TypeI.tau C (m * n) = TypeI.tau C m * TypeI.tau C n := by
      unfold TypeI.tau
      exact (ArithmeticFunction.isMultiplicative_zeta.pow (k := C)).map_mul_of_coprime h
    rw [hmul]
    push_cast
    ring

theorem tau_prime (C p : ℕ) (hC : 1 ≤ C) (hp : p.Prime) : TypeI.tau C p = C := by
  obtain ⟨k, rfl⟩ : ∃ k, C = k + 1 := ⟨C - 1, by omega⟩
  have h := CofT3Moments1099.tau_prime_choose k 1 p hp
  rw [pow_one] at h
  rw [h, Nat.add_comm 1 k, Nat.choose_succ_self_right]

theorem sum_tau (C : ℕ) (hC : 1 ≤ C) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    ∑ q ∈ s, (TypeI.tau C q : ℝ) / (q : ℝ) = (C : ℝ) * ∑ q ∈ s, (1 : ℝ) / (q : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [tau_prime C q hC (hs q hq)]
  ring

/-- (eq:density) for `F = d_C`, `δ = C`, with `E0 = 2DC`, at every `x`. -/
theorem density_tau (C : ℕ) (hC : 1 ≤ C) (D : ℝ)
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D) (x : ℝ) :
    Weighted.Density (fun n : ℕ => (TypeI.tau C n : ℝ)) C (2 * D * C) x := by
  intro y y' hy hyy' hx
  have h1 := OwnerWPins.density_one D hD x y y' hy hyy' hx
  have h2 : ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), (TypeI.tau C q : ℝ) / (q : ℝ) =
      (C : ℝ) * ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), (1 : ℝ) / (q : ℝ) :=
    sum_tau C hC _ (fun q hq => (Finset.mem_filter.mp hq).2.1)
  show _ ≤ ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), (TypeI.tau C q : ℝ) / (q : ℝ)
  rw [h2]
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have h3 := mul_le_mul_of_nonneg_left h1 hC0
  simp only at h3
  linarith

theorem log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

/-- The end: `K x L^{-1-C/2+η} exp(∑_{q≤x} C/q) ≤ |K| e^{CD} x L^{C(1/2+η)-1}`. -/
theorem finish (C : ℕ) (hC : 1 ≤ C) (D K x η T : ℝ) (hη : 0 < η)
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D)
    (hx : 3 ≤ x)
    (hT : T ≤ K * x * Real.log x ^ (-1 - (C : ℝ) / 2 + η) *
      Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (TypeI.tau C q : ℝ) / (q : ℝ))) :
    T ≤ |K| * Real.exp ((C : ℝ) * D) * x * Real.log x ^ ((C : ℝ) * (1 / 2 + η) - 1) := by
  have hL1 : 1 < Real.log x := log_three.trans_le (Real.log_le_log (by norm_num) hx)
  have hL : 0 < Real.log x := by linarith
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hs : ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (TypeI.tau C q : ℝ) / (q : ℝ) =
      (C : ℝ) * ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) :=
    sum_tau C hC _ (fun q hq => (Finset.mem_filter.mp hq).2)
  have hsum : (C : ℝ) * ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      (C : ℝ) * Real.log (Real.log x) + (C : ℝ) * D := by
    have := (abs_le.mp (hD x (by linarith))).2
    nlinarith
  have hexp : Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (TypeI.tau C q : ℝ) / (q : ℝ)) ≤
      Real.log x ^ (C : ℝ) * Real.exp ((C : ℝ) * D) := by
    rw [hs]
    calc Real.exp ((C : ℝ) * ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))
        ≤ Real.exp ((C : ℝ) * Real.log (Real.log x) + (C : ℝ) * D) := Real.exp_le_exp.mpr hsum
      _ = Real.log x ^ (C : ℝ) * Real.exp ((C : ℝ) * D) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hL, mul_comm (C : ℝ) (Real.log (Real.log x))]
  have hpow : Real.log x ^ (-1 - (C : ℝ) / 2 + η) * Real.log x ^ (C : ℝ) ≤
      Real.log x ^ ((C : ℝ) * (1 / 2 + η) - 1) := by
    rw [← Real.rpow_add hL]
    apply Real.rpow_le_rpow_of_exponent_le hL1.le
    nlinarith
  have hA : 0 ≤ x * Real.log x ^ (-1 - (C : ℝ) / 2 + η) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hL.le _)
  have hE : 0 ≤ Real.exp ((C : ℝ) * D) := (Real.exp_pos _).le
  calc T ≤ K * x * Real.log x ^ (-1 - (C : ℝ) / 2 + η) *
        Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (TypeI.tau C q : ℝ) / (q : ℝ)) := hT
    _ = K * ((x * Real.log x ^ (-1 - (C : ℝ) / 2 + η)) *
        Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (TypeI.tau C q : ℝ) / (q : ℝ))) := by ring
    _ ≤ |K| * ((x * Real.log x ^ (-1 - (C : ℝ) / 2 + η)) *
        Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (TypeI.tau C q : ℝ) / (q : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg hA (Real.exp_pos _).le)
    _ ≤ |K| * ((x * Real.log x ^ (-1 - (C : ℝ) / 2 + η)) *
        (Real.log x ^ (C : ℝ) * Real.exp ((C : ℝ) * D))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hA) (abs_nonneg K)
    _ = |K| * Real.exp ((C : ℝ) * D) * x *
        (Real.log x ^ (-1 - (C : ℝ) / 2 + η) * Real.log x ^ (C : ℝ)) := by ring
    _ ≤ |K| * Real.exp ((C : ℝ) * D) * x * Real.log x ^ ((C : ℝ) * (1 / 2 + η) - 1) :=
        mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (mul_nonneg (abs_nonneg K) hE) (by linarith))

/-- thm:divisor from thm:weighted (the form of thm:mobius), as frozen. -/
theorem mainDMob (hR : TruncPlan.RecipAbs) : Weighted.MainDMob := by
  intro hW C η a1 a2 b1 b2 hC hη hη2 ha1 ha2 hab
  obtain ⟨D, hD⟩ := hR
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 2 le_rfl)
  obtain ⟨K, x0, hK⟩ := hW C (2 * D * C) η a1 a2 b1 b2 hC (by positivity) hη hη2 ha1 ha2 hab
  refine ⟨|K| * Real.exp ((C : ℝ) * D), max x0 3, ?_⟩
  intro x hx f g hf hfb hg hgp
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hmain := hK x hx0 (fun n : ℕ => (TypeI.tau C n : ℝ)) (C : ℝ) f g (tauR_multNN C)
    (fun n _ => le_rfl) (Nat.cast_nonneg C) le_rfl (density_tau C hC D hD x) hf hfb hg hgp
  exact finish C hC D K x η _ hη hD hx3 hmain

theorem mainDMob' : Weighted.MainDMob := mainDMob AuditTR.n54

end OwnerDMob
