import DkPlan
import EvalCert1358

namespace EvalPf1358

open Finset

theorem main (h5a : DkPlan.S5a) (h5b : DkPlan.S5b) (h5c : DkPlan.S5c) :
    DkPlan.Eval := by
  intro htwist htail k h hk hh
  obtain ⟨K, hK⟩ := htwist k hk
  obtain ⟨M, hM⟩ := h5c k h hk hh
  obtain ⟨Kt, hKt⟩ := htail k h hk hh
  refine ⟨max (K * M) Kt, ?_⟩
  intro X w hX hw hhw
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hw0 : 0 ≤ w := le_trans (by norm_num) hw
  have hLX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hLw : 0 ≤ Real.log w := Real.log_nonneg (le_trans (by norm_num) hw)
  have hconv := hK (fun n => DkPlan.Uw k h w n) M X hX (hM w).1 (hM w).2
  have hsum :
      (∑ N ∈ Icc 1 ⌊X⌋₊, ∑ d ∈ N.divisors,
        Titch.dk k d * DkPlan.Uw k h w (N / d)) =
      ∑ N ∈ Icc 1 ⌊X⌋₊, Titch.dk k N * (DkPlan.vw h w N : ℂ) := by
    apply Finset.sum_congr rfl
    intro N hN
    exact h5a k h w N hh hhw (Finset.mem_Icc.mp hN).1
  rw [hsum, h5b k h w] at hconv
  have hpoly := hKt w (Real.log X) hw hhw
  rw [abs_of_nonneg hLX] at hpoly
  have hscaled :
      ‖(X : ℂ) * Titch.ResPoly k (Titch.Aw k h w) (Real.log X) -
        (X : ℂ) * Titch.Q k h (Real.log X)‖ ≤
      Kt * (X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w) := by
    rw [Titch.Q, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hX0]
    exact (mul_le_mul_of_nonneg_left hpoly hX0).trans_eq
      (EvalCert1358.tail_scale X Kt (Real.log w ^ (k - 1))
        ((1 + Real.log X) ^ (k - 1)) w)
  have hfirst : 0 ≤ X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w :=
    div_nonneg (mul_nonneg (mul_nonneg hX0
      (pow_nonneg (by linarith) _)) (pow_nonneg hLw _)) hw0
  have hsecond : 0 ≤ X ^ (1 - 1 / (2 * (k : ℝ))) := Real.rpow_nonneg hX0 _
  calc
    _ ≤ ‖(∑ N ∈ Icc 1 ⌊X⌋₊, Titch.dk k N * (DkPlan.vw h w N : ℂ)) -
          (X : ℂ) * Titch.ResPoly k (Titch.Aw k h w) (Real.log X)‖ +
        ‖(X : ℂ) * Titch.ResPoly k (Titch.Aw k h w) (Real.log X) -
          (X : ℂ) * Titch.Q k h (Real.log X)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K * M * X ^ (1 - 1 / (2 * (k : ℝ))) +
        Kt * (X * (1 + Real.log X) ^ (k - 1) * Real.log w ^ (k - 1) / w) :=
      add_le_add hconv hscaled
    _ ≤ _ := EvalCert1358.collect (K * M) Kt _ _ hfirst hsecond


end EvalPf1358
