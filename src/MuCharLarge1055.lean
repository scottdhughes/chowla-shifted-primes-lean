import TwoPlan
import Twist1048
import InputBridge1048
import AnalyticCutoff1048
import MuEstimates1055

namespace MuCharLarge1055
open Finset ArithmeticFunction

theorem large_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A K : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hb : ∀ y : ℝ, 2 ≤ y →
      ‖∑ m ∈ Icc 1 ⌊y⌋₊, χ.primitiveCharacter m * (moebius m : ℂ)‖ ≤
        K * Real.sqrt χ.conductor * y * Real.log y ^ (-A))
    {x : ℝ} (hx : 4 ≤ x)
    (habs : Real.log x ^ A ≤ Real.sqrt (Real.sqrt x)) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (moebius n : ℂ)‖ ≤
      (K * (2 : ℝ)^A + 1) * (q : ℝ)^2 * x * Real.log x ^ (-A) := by
  classical
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hln : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hl.le _
  have hq : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsf : Real.sqrt χ.conductor ≤ (q : ℝ) := by
    have hf : χ.conductor ≤ q := Nat.le_of_dvd hq χ.conductor_dvd_level
    have hfR : (χ.conductor : ℝ) ≤ q := by exact_mod_cast hf
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hqR.le, by nlinarith⟩
  let s : Finset ℕ := (Icc 1 ⌊x⌋₊).filter (fun d => d ∈ Nat.factoredNumbers q.primeFactors)
  let H : Finset ℕ := s.filter (fun d : ℕ => (d : ℝ) ≤ Real.sqrt x)
  let T : Finset ℕ := s.filter (fun d : ℕ => ¬ (d : ℝ) ≤ Real.sqrt x)
  let U := fun d : ℕ => ‖χ.primitiveCharacter d *
      ∑ m ∈ Icc 1 ⌊x / d⌋₊, χ.primitiveCharacter m * (moebius m : ℂ)‖
  let B := K * Real.sqrt χ.conductor * (2 : ℝ)^A * x * Real.log x ^ (-A)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs (d : ℕ) (hd : d ∈ s) : d ∈ Nat.factoredNumbers q.primeFactors :=
    (mem_filter.mp hd).2
  have hdpos (d : ℕ) (hd : d ∈ s) : (0 : ℝ) < d := by
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    exact_mod_cast (by omega : 0 < d)
  have hhead : ∑ d ∈ H, U d ≤ K * (2 : ℝ)^A * (q : ℝ)^2 * x * Real.log x ^ (-A) := by
    calc
      _ ≤ ∑ d ∈ H, B * (d : ℝ)⁻¹ := by
        apply sum_le_sum
        intro d hd
        have hdS : d ∈ s := (mem_filter.mp hd).1
        have hdp := hdpos d hdS
        obtain ⟨hy, hlog⟩ := MuPrice1048.head_log_comparison hx hdp (mem_filter.mp hd).2 hA
        calc
          U d ≤ ‖∑ m ∈ Icc 1 ⌊x / d⌋₊, χ.primitiveCharacter m * (moebius m : ℂ)‖ := by
            dsimp [U]
            rw [norm_mul]
            simpa using mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one d) (norm_nonneg _)
          _ ≤ K * Real.sqrt χ.conductor * (x / d) * Real.log (x / d)^(-A) := hb _ hy
          _ ≤ K * Real.sqrt χ.conductor * (x / d) * ((2 : ℝ)^A * Real.log x^(-A)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = B * (d : ℝ)⁻¹ := by dsimp [B]; ring
      _ = B * ∑ d ∈ H, (d : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ B * (q : ℝ) := mul_le_mul_of_nonneg_left
        (MuEstimates1055.smooth_reciprocal hq H (fun d hd => hs d (mem_filter.mp hd).1)) hB
      _ = (K * (2 : ℝ)^A * x * Real.log x^(-A)) * (Real.sqrt χ.conductor * (q : ℝ)) := by dsimp [B]; ring
      _ ≤ (K * (2 : ℝ)^A * x * Real.log x^(-A)) * ((q : ℝ) * (q : ℝ)) := by gcongr
      _ = _ := by ring
  have htail : ∑ d ∈ T, U d ≤ (q : ℝ)^2 * x * Real.log x^(-A) := by
    have hsp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hssp : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsp
    have hip : (Real.sqrt (Real.sqrt x))⁻¹ ≤ Real.log x^(-A) := by
      calc
        _ ≤ (Real.log x^A)⁻¹ := (inv_le_inv₀ hssp (Real.rpow_pos_of_pos hl A)).mpr habs
        _ = _ := (Real.rpow_neg hl.le A).symm
    calc
      _ ≤ ∑ d ∈ T, x * (d : ℝ)⁻¹ := by
        apply sum_le_sum
        intro d hd
        have hdS : d ∈ s := (mem_filter.mp hd).1
        have hdp := hdpos d hdS
        calc
          U d ≤ ‖∑ m ∈ Icc 1 ⌊x / d⌋₊, χ.primitiveCharacter m * (moebius m : ℂ)‖ := by
            dsimp [U]
            rw [norm_mul]
            simpa using mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one d) (norm_nonneg _)
          _ ≤ x / d := MuEstimates1055.trivial_sum _ (by positivity)
          _ = _ := div_eq_mul_inv _ _
      _ = x * ∑ d ∈ T, (d : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ x * ((Real.sqrt (Real.sqrt x))⁻¹ * (q : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (MuEstimates1055.smooth_tail hq T
          (fun d hd => hs d (mem_filter.mp hd).1) hsp
          (fun d hd => le_of_lt (lt_of_not_ge (mem_filter.mp hd).2))) hx0.le
      _ ≤ x * (Real.log x^(-A) * (q : ℝ)^2) := by gcongr
      _ = _ := by ring
  have hn : ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (moebius n : ℂ)‖ ≤ ∑ d ∈ s, U d := by
    rw [MuPrice1048.induced_character_sum_real]
    change ‖∑ d ∈ Icc 1 ⌊x⌋₊, if d ∈ Nat.factoredNumbers q.primeFactors then _ else 0‖ ≤ _
    rw [← sum_filter]
    exact norm_sum_le _ _
  calc
    _ ≤ ∑ d ∈ s, U d := hn
    _ = (∑ d ∈ H, U d) + ∑ d ∈ T, U d :=
      (sum_filter_add_sum_filter_not s (fun d : ℕ => (d : ℝ) ≤ Real.sqrt x) U).symm
    _ ≤ K * (2 : ℝ)^A * (q : ℝ)^2 * x * Real.log x^(-A) +
        (q : ℝ)^2 * x * Real.log x^(-A) := add_le_add hhead htail
    _ = _ := by ring

end MuCharLarge1055
