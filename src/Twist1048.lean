import Convolution1048
import Primitive1048

namespace MuPrice1048

open Finset ArithmeticFunction

noncomputable def twist {q : ℕ} (ψ : DirichletCharacter ℂ q)
    (f : ArithmeticFunction ℤ) : ArithmeticFunction ℂ :=
  ⟨fun n => ψ n * (f n : ℂ), by simp⟩

theorem twist_mul {q : ℕ} (ψ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℤ) : twist ψ (f * g) = twist ψ f * twist ψ g := by
  ext n
  change ψ n * (((f * g) n : ℤ) : ℂ) =
    ∑ d ∈ n.divisorsAntidiagonal,
      (ψ d.1 * (f d.1 : ℂ)) * (ψ d.2 * (g d.2 : ℂ))
  rw [ArithmeticFunction.mul_apply]
  simp only [Int.cast_sum, Int.cast_mul, mul_sum]
  apply sum_congr rfl
  intro d hd
  have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
  rw [← he, Nat.cast_mul, map_mul]
  ring

theorem twisted_smooth_sum {r q : ℕ} (hr : r ≠ 0)
    (ψ : DirichletCharacter ℂ q) (N : ℕ) :
    (∑ n ∈ Icc 1 N, if n.Coprime r then ψ n * (moebius n : ℂ) else 0) =
      ∑ d ∈ Icc 1 N, if d ∈ Nat.factoredNumbers r.primeFactors then
        ψ d * ∑ m ∈ Icc 1 (N / d), ψ m * (moebius m : ℂ) else 0 := by
  have hconv : twist ψ (roughMu r) = twist ψ (smooth r) * twist ψ moebius := by
    rw [← smooth_convolution hr, mul_comm, twist_mul]
  have hsum := congrArg (fun f : ArithmeticFunction ℂ => ∑ n ∈ Ioc 0 N, f n) hconv
  rw [sum_Ioc_mul_eq_sum_sum] at hsum
  have hinterval (M : ℕ) : Ioc 0 M = Icc 1 M := by
    ext m
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [hinterval, twist, ArithmeticFunction.coe_mk, roughMu, smooth,
    Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_zero, mul_one,
    ite_mul] at hsum
  simpa only [zero_mul] using hsum

theorem induced_character_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ℕ) :
    (∑ n ∈ Icc 1 N, χ n * (moebius n : ℂ)) =
      ∑ d ∈ Icc 1 N, if d ∈ Nat.factoredNumbers q.primeFactors then
        χ.primitiveCharacter d *
          ∑ m ∈ Icc 1 (N / d), χ.primitiveCharacter m * (moebius m : ℂ) else 0 := by
  rw [← twisted_smooth_sum (NeZero.ne q) χ.primitiveCharacter N]
  apply sum_congr rfl
  intro n hn
  rw [primitive_with_mask χ n]
  split_ifs <;> simp

theorem induced_character_sum_real {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (moebius n : ℂ)) =
      ∑ d ∈ Icc 1 ⌊x⌋₊, if d ∈ Nat.factoredNumbers q.primeFactors then
        χ.primitiveCharacter d *
          ∑ m ∈ Icc 1 ⌊x / d⌋₊, χ.primitiveCharacter m * (moebius m : ℂ) else 0 := by
  simpa only [Nat.floor_div_natCast] using induced_character_sum χ ⌊x⌋₊

end MuPrice1048
