import PsiReal1392

namespace Sol1392
open Finset

/-- The short side only uses the c partial-sum bound. -/
theorem short_sum (a c : ℕ → ℂ) (B x D : ℝ)
    (hB : 0 ≤ B) (hx : 2 ≤ x) (hD : 1 ≤ D) (hDx : D ≤ x)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1)
    (hc : ∀ y : ℝ, 1 ≤ y → ‖∑ m ∈ Icc 1 ⌊y⌋₊, c m‖ ≤ B * Real.log y) :
    ‖∑ d ∈ Icc 1 ⌊D⌋₊, a d * ∑ m ∈ Icc 1 ⌊x / (d : ℝ)⌋₊, c m‖ ≤
      B * D * Real.log x := by
  have hL : 0 ≤ Real.log x := (Real.log_pos (by linarith)).le
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌊D⌋₊, ‖a d * ∑ m ∈ Icc 1 ⌊x / (d : ℝ)⌋₊, c m‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 ⌊D⌋₊, B * Real.log x := by
      apply sum_le_sum
      intro d hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
      have hd0 : (0 : ℝ) < d := by linarith
      have hdD := (Nat.le_floor_iff (by linarith : 0 ≤ D)).mp (mem_Icc.mp hd).2
      have hxy : 1 ≤ x/(d : ℝ) := (one_le_div hd0).mpr (hdD.trans hDx)
      have hyx : x/(d : ℝ) ≤ x := div_le_self (by linarith) hd1
      rw [norm_mul]
      calc
        _ ≤ 1 * (B * Real.log (x/(d : ℝ))) := mul_le_mul (ha d) (hc _ hxy) (norm_nonneg _) (by norm_num)
        _ ≤ B * Real.log x := by simp only [one_mul]; gcongr
    _ = (⌊D⌋₊ : ℝ) * (B * Real.log x) := by simp
    _ ≤ D * (B * Real.log x) := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
    _ = B * D * Real.log x := by ring

/-- The two endpoints of M are both at least D. -/
theorem tail_sum (a c : ℕ → ℂ) (K x D s : ℝ)
    (hK : 0 ≤ K) (hx : 2 ≤ x) (hD : 2 ≤ D) (hDs : D*D = x) (hs : 0 < s)
    (hc : ∀ m : ℕ, ‖c m‖ ≤ Real.log m)
    (ha : ∀ u : ℝ, 2 ≤ u → ‖∑ d ∈ Icc 1 ⌊u⌋₊, a d‖ ≤ K*u*Real.log u ^ (-s)) :
    ‖∑ m ∈ Icc 1 ⌊D⌋₊, c m *
      (∑ d ∈ Icc 1 ⌊x/(m : ℝ)⌋₊, a d - ∑ d ∈ Icc 1 ⌊D⌋₊, a d)‖ ≤
      2*K*x*(Real.log D ^ (-s)) * (1+(Real.log 2)⁻¹) * (Real.log x)^2 := by
  have hD0 : 0 < D := by linarith
  have hLD : 0 < Real.log D := Real.log_pos (by linarith)
  have hR : 0 ≤ Real.log D ^ (-s) := by positivity
  have hDx : D ≤ x := by nlinarith
  have hpoint : ∀ m ∈ Icc 1 ⌊D⌋₊,
      ‖c m * (∑ d ∈ Icc 1 ⌊x/(m : ℝ)⌋₊, a d - ∑ d ∈ Icc 1 ⌊D⌋₊, a d)‖ ≤
        (2*K*x*(Real.log D ^ (-s))) * (Real.log m / (m : ℝ)) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by linarith
    have hmD := (Nat.le_floor_iff hD0.le).mp (mem_Icc.mp hm).2
    have hDy : D ≤ x/(m : ℝ) := (le_div_iff₀ hm0).mpr (by nlinarith)
    have hM : ‖(∑ d ∈ Icc 1 ⌊x/(m : ℝ)⌋₊, a d) - ∑ d ∈ Icc 1 ⌊D⌋₊, a d‖ ≤
        2*K*(x/(m : ℝ))*(Real.log D ^ (-s)) := by
      calc
        _ ≤ ‖∑ d ∈ Icc 1 ⌊x/(m : ℝ)⌋₊, a d‖ + ‖∑ d ∈ Icc 1 ⌊D⌋₊, a d‖ := norm_sub_le _ _
        _ ≤ K*(x/(m : ℝ))*Real.log (x/(m : ℝ)) ^ (-s) + K*D*Real.log D ^ (-s) :=
          add_le_add (ha _ (hD.trans hDy)) (ha _ hD)
        _ ≤ K*(x/(m : ℝ))*Real.log D ^ (-s) + K*D*Real.log D ^ (-s) := by
          exact add_le_add (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hLD (Real.log_le_log hD0 hDy) (neg_nonpos.mpr hs.le))
            (mul_nonneg hK (hD0.le.trans hDy))) le_rfl
        _ ≤ K*(x/(m : ℝ))*Real.log D ^ (-s) + K*(x/(m : ℝ))*Real.log D ^ (-s) := by gcongr
        _ = 2*K*(x/(m : ℝ))*(Real.log D ^ (-s)) := by ring
    rw [norm_mul]
    calc
      _ ≤ Real.log m * (2*K*(x/(m : ℝ))*(Real.log D ^ (-s))) :=
        mul_le_mul (hc m) hM (norm_nonneg _) (Real.log_nonneg hm1)
      _ = (2*K*x*(Real.log D ^ (-s))) * (Real.log m/(m : ℝ)) := by ring
  calc
    _ ≤ ∑ m ∈ Icc 1 ⌊D⌋₊, ‖c m *
        (∑ d ∈ Icc 1 ⌊x/(m : ℝ)⌋₊, a d - ∑ d ∈ Icc 1 ⌊D⌋₊, a d)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Icc 1 ⌊D⌋₊, (2*K*x*(Real.log D ^ (-s))) * (Real.log m/(m : ℝ)) := sum_le_sum hpoint
    _ = (2*K*x*(Real.log D ^ (-s))) * ∑ m ∈ Icc 1 ⌊D⌋₊, Real.log m/(m : ℝ) := by rw [mul_sum]
    _ ≤ (2*K*x*(Real.log D ^ (-s))) * ((1+(Real.log 2)⁻¹)*(Real.log x)^2) := by
      apply mul_le_mul_of_nonneg_left (log_weighted_sum x D hx (by linarith) hDx)
      positivity
    _ = _ := by ring

end Sol1392
