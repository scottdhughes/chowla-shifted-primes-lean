import SignFinite1061

namespace SignLamBound1061
open Finset SignFinite1061
local notation "λ₀" => fun n : ℕ => ((ArithmeticFunction.liouville n : ℤ) : ℝ)

lemma cross_norm (ν : ℤ) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, Mob.atInt Two.lam ((1 : ℤ)*n+0) * Mob.atInt Two.lam ((1 : ℤ)*n+ν)‖ =
      |∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ)+ν), λ₀ n * λ₀ ((n : ℤ)+ν).toNat| := by
  classical
  let Z : ℤ := ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ)+ν),
    ArithmeticFunction.liouville n * ArithmeticFunction.liouville ((n : ℤ)+ν).toNat
  have he : (∑ n ∈ Icc 1 N, Mob.atInt Two.lam ((1 : ℤ)*n+0) * Mob.atInt Two.lam ((1 : ℤ)*n+ν)) = (Z : ℂ) := by
    dsimp [Z]
    push_cast
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    by_cases hp : 0 < (n : ℤ)+ν <;> simp [Mob.atInt, Two.lam, hn0, hp]
  rw [he, Complex.norm_intCast]
  simp only [Z, Int.cast_sum, Int.cast_mul]

lemma rate_compare {x η : ℝ} (hx : 3 ≤ x) (hη : 0 < η) :
    x/Real.log x ≤ x*Real.log x^(-1+η) ∧ 1 ≤ x*Real.log x^(-1+η) := by
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  have hp := Real.rpow_le_rpow_of_exponent_le hL (by linarith : (-1 : ℝ) ≤ -1+η)
  rw [Real.rpow_neg_one] at hp
  have hh : x/Real.log x ≤ x*Real.log x^(-1+η) := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hp hx0.le
  exact ⟨hh, (one_le_scale (by linarith)).trans hh⟩

theorem main (hex : TwoPlan.SignLamExpand) : TwoPlan.SignLamOfSums := by
  classical
  intro hp hl η ν e1 e2 hη hν he1 he2
  obtain ⟨C1, X1, h1⟩ := hp η 1 1 0 ν hη (by norm_num) (by norm_num) (by simpa using hν)
  obtain ⟨C2, X2, h2⟩ := hl ν
  refine ⟨((ν.natAbs : ℝ)+1+2*|C2| + |C1|)/4, max X1 (max X2 3), ?_⟩
  intro x hx
  have hx1 : X1 ≤ x := (le_max_left _ _).trans hx
  have hxr : max X2 3 ≤ x := (le_max_right _ _).trans hx
  have hx2 : X2 ≤ x := (le_max_left _ _).trans hxr
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hxr
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  let F := x*Real.log x^(-1+η)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨hscale, hunit⟩ := rate_compare hx3 hη
  let S := (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ)+ν)
  let A : ℝ := ∑ n ∈ S, λ₀ n
  let B : ℝ := ∑ n ∈ S, λ₀ ((n : ℤ)+ν).toNat
  let D : ℝ := ∑ n ∈ S, λ₀ n * λ₀ ((n : ℤ)+ν).toNat
  let P := ((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ArithmeticFunction.liouville n = e1 ∧
    0 < (n : ℤ)+ν ∧ ArithmeticFunction.liouville ((n : ℤ)+ν).toNat = e2)).card
  have hA : |A| ≤ |C2| * F := by
    calc
      _ ≤ C2*x/Real.log x := (h2 x hx2).1
      _ ≤ |C2| * x/Real.log x := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hx0) hL.le
      _ ≤ _ := by simpa only [F, mul_div_assoc] using mul_le_mul_of_nonneg_left hscale (abs_nonneg C2)
  have hB : |B| ≤ |C2| * F := by
    calc
      _ ≤ C2*x/Real.log x := (h2 x hx2).2
      _ ≤ |C2| * x/Real.log x := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hx0) hL.le
      _ ≤ _ := by simpa only [F, mul_div_assoc] using mul_le_mul_of_nonneg_left hscale (abs_nonneg C2)
  have hD : |D| ≤ |C1| * F := by
    have hh := h1 x hx1
    simp only [Nat.cast_one] at hh
    rw [cross_norm ν ⌊x⌋₊] at hh
    calc
      _ ≤ C1*F := by simpa only [F, mul_assoc] using hh
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C1) hF
  have hcard : |(S.card : ℝ)-x| ≤ ((ν.natAbs : ℝ)+1)*F :=
    (card_error ν x hx0).trans (by
      simpa using mul_le_mul_of_nonneg_left hunit (by positivity : (0 : ℝ) ≤ ν.natAbs+1))
  have he1abs : |(e1 : ℝ)| = 1 := by rcases he1 with rfl | rfl <;> norm_num
  have he2abs : |(e2 : ℝ)| = 1 := by rcases he2 with rfl | rfl <;> norm_num
  have heq : 4*(P : ℝ) = (S.card : ℝ)+(e1 : ℝ)*A+(e2 : ℝ)*B+(e1 : ℝ)*(e2 : ℝ)*D := by
    have hh := hex ν e1 e2 ⌊x⌋₊ he1 he2
    dsimp [P, S, A, B, D]
    exact_mod_cast hh
  have heq' : (P : ℝ)-x/4 = ((S.card : ℝ)-x+(e1 : ℝ)*A+(e2 : ℝ)*B+(e1 : ℝ)*(e2 : ℝ)*D)/4 := by linarith
  change |(P : ℝ)-x/4| ≤ _
  rw [heq', abs_div, abs_of_pos (by norm_num : (0 : ℝ)<4)]
  have ha : |(S.card : ℝ)-x+(e1 : ℝ)*A+(e2 : ℝ)*B+(e1 : ℝ)*(e2 : ℝ)*D| ≤
      |(S.card : ℝ)-x| + |A| + |B| + |D| := by
    calc
      _ ≤ |(S.card : ℝ)-x+(e1 : ℝ)*A+(e2 : ℝ)*B| + |(e1 : ℝ)*(e2 : ℝ)*D| := abs_add_le _ _
      _ ≤ (|(S.card : ℝ)-x+(e1 : ℝ)*A| + |(e2 : ℝ)*B|)+|(e1 : ℝ)*(e2 : ℝ)*D| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|(S.card : ℝ)-x| + |(e1 : ℝ)*A|)+|(e2 : ℝ)*B|)+|(e1 : ℝ)*(e2 : ℝ)*D| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ = _ := by simp only [abs_mul, he1abs, he2abs, one_mul]
  calc
    _ ≤ (|(S.card : ℝ)-x| + |A| + |B| + |D|)/4 := div_le_div_of_nonneg_right ha (by norm_num)
    _ ≤ (((ν.natAbs : ℝ)+1)*F+|C2| * F+|C2| * F+|C1| * F)/4 :=
      div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add hcard hA) hB) hD) (by norm_num)
    _ = _ := by dsimp [F]; ring

end SignLamBound1061
