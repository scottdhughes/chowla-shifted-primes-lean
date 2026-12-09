import SqConvInverse1436

noncomputable section
open Finset ArithmeticFunction Classical
namespace SqConv1436

def Smooth (P : ℕ → Prop) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, P p

@[simp] theorem smooth_one (P : ℕ → Prop) : Smooth P 1 := by simp [Smooth]

theorem smooth_mul {P : ℕ → Prop} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Smooth P (m * n) ↔ Smooth P m ∧ Smooth P n := by
  simp only [Smooth, Nat.primeFactors_mul hm hn, mem_union, or_imp, forall_and]

theorem smooth_of_dvd {P : ℕ → Prop} {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hs : Smooth P n) : Smooth P d := by
  intro p hp
  exact hs p ((Nat.primeFactors_mono hd hn) hp)

theorem smooth_pow {P : ℕ → Prop} {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Smooth P (p ^ k) ↔ P p := by
  simp [Smooth, Nat.primeFactors_prime_pow hk hp]

open Classical in
def cut (P : ℕ → Prop) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if Smooth P n then f n else 0, by simp⟩

theorem cut_apply (P : ℕ → Prop) (f : ArithmeticFunction ℂ) (n : ℕ) :
    cut P f n = if Smooth P n then f n else 0 := rfl

@[simp] theorem cut_apply_one (P : ℕ → Prop) (f : ArithmeticFunction ℂ) :
    cut P f 1 = f 1 := by simp [cut_apply]

theorem cut_mul (P : ℕ → Prop) (f g : ArithmeticFunction ℂ) :
    cut P (f * g) = cut P f * cut P g := by
  classical
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [cut_apply, conv_apply, conv_apply]
  by_cases hs : Smooth P n
  · simp only [hs, ite_true]
    apply sum_congr rfl
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    simp only [cut_apply, smooth_of_dvd hn hdn hs,
      smooth_of_dvd hn (Nat.div_dvd_of_dvd hdn) hs, ite_true]
  · simp only [hs, ite_false]
    symm
    apply sum_eq_zero
    intro d hd
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    have hdn := Nat.dvd_of_mem_divisors hd
    have hn0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)
      (Nat.pos_of_mem_divisors hd)).ne'
    have hbad : ¬ (Smooth P d ∧ Smooth P (n / d)) := by
      intro hh
      have := (smooth_mul hd0 hn0).mpr hh
      rw [Nat.mul_div_cancel' hdn] at this
      exact hs this
    simp only [cut_apply]
    split_ifs <;> simp_all

@[simp] theorem cut_one (P : ℕ → Prop) : cut P 1 = 1 := by
  classical
  ext n
  by_cases hn : n = 1
  · simp [hn]
  simp [cut_apply, one_apply_ne hn]

theorem cut_mult (P : ℕ → Prop) {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) :
    (cut P f).IsMultiplicative := by
  classical
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simpa using hf.1, ?_⟩
  intro m n hm hn hmn
  simp only [cut_apply, smooth_mul hm hn, hf.2 hmn]
  split_ifs <;> simp_all

theorem cut_pow {P : ℕ → Prop} (f : ArithmeticFunction ℂ) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    cut P f (p ^ k) = if P p then f (p ^ k) else 0 := by
  classical
  simp only [cut_apply, smooth_pow hp hk]

theorem cut_complement_mul (P : ℕ → Prop) {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) : cut P f * cut (fun p => ¬ P p) f = f := by
  classical
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((cut_mult P hf).mul (cut_mult _ hf)) _ hf).mpr
  intro p k hp
  by_cases hk : k = 0
  · simp [hk, hf.1]
  rw [prime_conv _ _ hp k]
  by_cases hP : P p
  · rw [sum_eq_single k]
    · simp [cut_pow f hp hk, hP, hf.1]
    · intro i hi hik
      have hki : k - i ≠ 0 := by have := mem_range.mp hi; omega
      simp [cut_pow f hp hki, hP]
    · simp
  · rw [sum_eq_single 0]
    · simp [cut_pow f hp hk, hP, hf.1]
    · intro i hi hi0
      simp [cut_pow f hp hi0, hP]
    · simp

def smoothInput {r : ℕ} (P : ℕ → Prop) (ψ : DirichletCharacter ℂ r)
    (u : ℕ → ℂ) : ArithmeticFunction ℂ := cut P (af (fun n => base ψ n * u n))

def smoothCoeff {r : ℕ} (P : ℕ → Prop) (ψ : DirichletCharacter ℂ r)
    (u : ℕ → ℂ) : ArithmeticFunction ℂ := smoothInput P ψ u * cut P (inverse ψ)

theorem smoothCoeff_mul {r : ℕ} (P : ℕ → Prop) (ψ : DirichletCharacter ℂ r)
    (u : ℕ → ℂ) : smoothCoeff P ψ u * cut P (base ψ) = smoothInput P ψ u := by
  rw [smoothCoeff, mul_assoc, ← cut_mul, inverse_mul_base, cut_one, mul_one]

theorem norm_cut_le (P : ℕ → Prop) (f : ArithmeticFunction ℂ) (n : ℕ) :
    ‖cut P f n‖ ≤ ‖f n‖ := by
  rw [cut_apply]
  split_ifs <;> simp

theorem smoothCoeff_cut {r : ℕ} (P : ℕ → Prop) (ψ : DirichletCharacter ℂ r)
    (u : ℕ → ℂ) : cut P (smoothCoeff P ψ u) = smoothCoeff P ψ u := by
  classical
  have hc (f : ArithmeticFunction ℂ) : cut P (cut P f) = cut P f := by
    ext n
    by_cases h : Smooth P n <;> simp [cut_apply, h]
  rw [smoothCoeff, cut_mul, smoothInput, hc, hc]

theorem norm_smoothCoeff {r : ℕ} (P : ℕ → Prop) (ψ : DirichletCharacter ℂ r)
    (hr : 1 ≤ r) (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (n : ℕ) :
    ‖smoothCoeff P ψ u n‖ ≤ n.divisors.card := by
  classical
  rw [smoothCoeff, conv_apply]
  calc
    ‖∑ d ∈ n.divisors, smoothInput P ψ u d * cut P (inverse ψ) (n / d)‖
      ≤ ∑ d ∈ n.divisors, ‖smoothInput P ψ u d * cut P (inverse ψ) (n / d)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [norm_mul]
      apply mul_le_one₀ _ (norm_nonneg _) ((norm_cut_le _ _ _).trans (norm_inverse_le ψ hr _))
      calc
        ‖smoothInput P ψ u d‖ ≤ ‖af (fun n => base ψ n * u n) d‖ := norm_cut_le _ _ _
        _ = ‖base ψ d‖ * ‖u d‖ := by rw [af_apply (Nat.pos_of_mem_divisors hd).ne', norm_mul]
        _ ≤ 1 := mul_le_one₀ (norm_base_le ψ hr _) (norm_nonneg _) (hu _)
    _ = _ := by simp

end SqConv1436
