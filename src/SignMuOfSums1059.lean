import TwoPlan

/-!
# SignMuOfSums: `PairBody mu → MuSqShiftBody → SignMuBody`, from SignMuExpand (node n54)

The theorem `TwoSignMuOfSums.signMuOfSums` assumes exactly `TwoPlan.SignMuExpand` (node n54) and proves
`TwoPlan.SignMuOfSums`. Given `η > 0`, `ν ≠ 0`, `e1, e2 ∈ {1, -1}`:
* `MuSqShiftBody` at `ν` gives `C1, x1` for the sums `A = ∑ μ(n) μ²(n+ν)` and `B = ∑ μ²(n) μ(n+ν)`;
* `PairBody mu` at `(a1, a2, b1, b2) = (1, 1, 0, ν)` (allowed: `1·ν ≠ 1·0`) gives `C2, x2` for the cross sum,
 which equals the filtered integer sum `X = ∑ μ(n) μ(n+ν)` over `n + ν ≥ 1` (`Mob.atInt` is `0` at `≤ 0`);
* SignMuExpand at `N = ⌊x⌋`: `4·cnt = sq + e1 A + e2 B + e1 e2 X`, so
 `|cnt - sq/4| ≤ (|A| + |B| + |X|)/4 ≤ (2|C1| + |C2|) x L^(-1+η)` for `x ≥ max(x1, x2, 3)`,
 using `x / L ≤ x L^(-1+η)` once `L = log x ≥ 1`.
-/

open Finset

namespace TwoSignMuOfSums


/-- The cross term of `PairBody mu` at the forms `n`, `n + ν`, as the filtered integer sum. -/
theorem cross_eq (ν : ℤ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, Mob.atInt Two.mu (((1:ℕ):ℤ) * (n:ℤ) + 0) * Mob.atInt Two.mu (((1:ℕ):ℤ) * (n:ℤ) + ν) =
      (((∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ArithmeticFunction.moebius n * ArithmeticFunction.moebius ((n : ℤ) + ν).toNat : ℤ)) : ℂ) := by
  rw [sum_filter]; push_cast
  apply sum_congr rfl
  intro n hn
  rw [mem_Icc] at hn
  have hn0 : (0:ℤ) < (n:ℤ) := by exact_mod_cast hn.1
  simp only [one_mul, add_zero, Mob.atInt, Two.mu, hn0, ↓reduceIte, Int.toNat_natCast]
  split_ifs <;> simp

/-- SignMuOfSums, exactly as frozen in `TwoPlan` (sha256 d8e88adb…), assuming exactly SignMuExpand (node n54). -/
theorem signMuOfSums (hE : TwoPlan.SignMuExpand) : TwoPlan.SignMuOfSums := by
  intro hP hS η ν e1 e2 hη hν he1 he2
  obtain ⟨C1, x1, h1⟩ := hS ν
  obtain ⟨C2, x2, h2⟩ := hP η 1 1 0 ν hη le_rfl le_rfl (by simpa using hν)
  refine ⟨2 * |C1| + |C2|, max (max x1 x2) 3, fun x hx => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0:ℝ) < x := by linarith
  have hL : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; have := Real.exp_one_lt_d9; linarith
  have hLpos : 0 < Real.log x := by linarith
  have hpow : Real.log x ^ (-(1:ℝ)) ≤ Real.log x ^ (-(1:ℝ) + η) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hdiv : x / Real.log x ≤ x * Real.log x ^ (-(1:ℝ) + η) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]; exact mul_le_mul_of_nonneg_left hpow hxpos.le
  obtain ⟨hS1, hS2⟩ := h1 x hx1
  have hc := h2 x hx2
  rw [cross_eq] at hc
  have hE' := hE ν e1 e2 ⌊x⌋₊ he1 he2
  set N := ⌊x⌋₊
  set cnt := ((Icc 1 N).filter (fun n : ℕ => ArithmeticFunction.moebius n = e1 ∧ 0 < (n : ℤ) + ν ∧
            ArithmeticFunction.moebius ((n : ℤ) + ν).toNat = e2)).card
  set sq := ((Icc 1 N).filter (fun n : ℕ => Squarefree n ∧ 0 < (n : ℤ) + ν ∧
          Squarefree ((n : ℤ) + ν).toNat)).card
  set A := ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ArithmeticFunction.moebius n * ArithmeticFunction.moebius ((n : ℤ) + ν).toNat ^ 2
  set B := ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ArithmeticFunction.moebius n ^ 2 * ArithmeticFunction.moebius ((n : ℤ) + ν).toNat
  set X := ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ArithmeticFunction.moebius n * ArithmeticFunction.moebius ((n : ℤ) + ν).toNat
  have hA : |(A : ℝ)| ≤ C1 * x / Real.log x := by
    have : (A : ℝ) = ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius ((n : ℤ) + ν).toNat : ℤ) : ℝ) ^ 2 := by simp [A]
    rw [this]; exact hS1
  have hB : |(B : ℝ)| ≤ C1 * x / Real.log x := by
    have : (B : ℝ) = ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 *
          ((ArithmeticFunction.moebius ((n : ℤ) + ν).toNat : ℤ) : ℝ) := by simp [B]
    rw [this]; exact hS2
  have hX : |(X : ℝ)| ≤ C2 * x * Real.log x ^ (-(1:ℝ) + η) := by
    have : ‖((X : ℤ) : ℂ)‖ = |(X : ℝ)| := Complex.norm_intCast X
    rw [← this]; exact hc
  have hE'' : (4:ℝ) * (cnt : ℝ) = (sq : ℝ) + (e1:ℝ) * A + (e2:ℝ) * B + (e1:ℝ) * (e2:ℝ) * X := by
    exact_mod_cast hE'
  have he1a : |(e1:ℝ)| = 1 := by rcases he1 with rfl | rfl <;> simp
  have he2a : |(e2:ℝ)| = 1 := by rcases he2 with rfl | rfl <;> simp
  have key : (cnt : ℝ) - (1/4:ℝ) * (sq : ℝ) = ((e1:ℝ) * A + (e2:ℝ) * B + (e1:ℝ) * (e2:ℝ) * X) / 4 := by
    linarith
  rw [key, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have tri : |(e1:ℝ) * A + (e2:ℝ) * B + (e1:ℝ) * (e2:ℝ) * X| ≤ |(A:ℝ)| + |(B:ℝ)| + |(X:ℝ)| := by
    calc _ ≤ |(e1:ℝ) * A + (e2:ℝ) * B| + |(e1:ℝ) * (e2:ℝ) * X| := abs_add_le _ _
      _ ≤ |(e1:ℝ) * A| + |(e2:ℝ) * B| + |(e1:ℝ) * (e2:ℝ) * X| := by gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_mul, he1a, he2a]; ring
  have hP0 : 0 ≤ x * Real.log x ^ (-(1:ℝ) + η) := by positivity
  have hC1 : C1 * x / Real.log x ≤ |C1| * (x * Real.log x ^ (-(1:ℝ) + η)) := by
    rw [mul_div_assoc]
    calc C1 * (x / Real.log x) ≤ |C1| * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right (le_abs_self C1) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
  have hC2 : C2 * x * Real.log x ^ (-(1:ℝ) + η) ≤ |C2| * (x * Real.log x ^ (-(1:ℝ) + η)) := by
    rw [mul_assoc]; gcongr; exact le_abs_self _
  have : |(A:ℝ)| + |(B:ℝ)| + |(X:ℝ)| ≤ (2 * |C1| + |C2|) * x * Real.log x ^ (-(1:ℝ) + η) := by
    nlinarith
  have h4 : (2 * |C1| + |C2|) * x * Real.log x ^ (-(1:ℝ) + η) ≥ 0 := by positivity
  linarith

end TwoSignMuOfSums
