import TruncPlan

namespace TruncBrunPf1221

open Finset

 theorem first_of_call (hcall : TruncPlan.BrunCall) (hP : Trunc.Pollack11)
    (A1 : ℝ) (A2 : ℝ → ℝ) (fa : ℕ) (ν : ℤ)
    (hA1 : 0 < A1) (hA2 : ∀ ε : ℝ, 0 < ε → 0 < A2 ε) (hfa : 1 ≤ fa) :
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ F : ℕ → ℝ, Trunc.PClass A1 A2 F →
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) ≤
        C * (x / Real.log x) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) := by
  classical
  obtain ⟨C, x0, h⟩ := hcall hP A1 A2 fa ν hA1 hA2 hfa
  refine ⟨C, x0, ?_⟩
  intro x hx F hF
  simpa using h x hx F (fun _ => ∅) (Ioc ⌊x⌋₊ ⌊2*x⌋₊) hF
    (fun p hp => by simp) (fun p hp hpx => rfl) (by rfl)
    (fun n hn p hp hpx => by simp)

 theorem mainBrun (hcall : TruncPlan.BrunCall) (hLambda : TruncPlan.BrunLambda)
    (hLw : TruncPlan.BrunLw) : Trunc.MainBrun := by
  intro hP A1 A2 fa ν hA1 hA2 hfa
  obtain ⟨C0, x0, h0⟩ := first_of_call hcall hP A1 A2 fa ν hA1 hA2 hfa
  by_cases hν : ν = 0
  · refine ⟨C0, x0, ?_⟩
    intro x hx F w hF hw hwx
    exact ⟨h0 x hx F hF, fun h => (h hν).elim⟩
  · obtain ⟨C1, x1, h1⟩ := hLambda hP A1 A2 fa ν hA1 hA2 hfa hν
    obtain ⟨C2, x2, h2⟩ := hLw hP A1 A2 fa ν hA1 hA2 hfa hν
    refine ⟨max C0 (max C1 C2), max x0 (max x1 x2), ?_⟩
    intro x hx F w hF hw hwx
    have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
    have hx1 : x1 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hx2 : x2 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hx3 : 3 ≤ x := hw.trans hwx
    have hxpos : 0 < x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hfac : 0 ≤ x / Real.log x := div_nonneg hxpos.le hlog
    have hb0 : C0 * (x / Real.log x) * Real.exp
        (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) ≤
        max C0 (max C1 C2) * (x / Real.log x) * Real.exp
        (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hfac)
        (Real.exp_pos _).le
    have hb1 : C1 * (x / Real.log x) * Real.exp
        (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) ≤
        max C0 (max C1 C2) * (x / Real.log x) * Real.exp
        (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left C1 C2).trans (le_max_right _ _)) hfac)
        (Real.exp_pos _).le
    have hb2 : C2 * (x / Real.log x) * Real.exp
        (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) ≤
        max C0 (max C1 C2) * (x / Real.log x) * Real.exp
        (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right C1 C2).trans (le_max_right _ _)) hfac)
        (Real.exp_pos _).le
    exact ⟨(h0 x hx0 F hF).trans hb0, fun _ =>
      ⟨(h1 x hx1 F hF).trans hb1, (h2 x hx2 F w hF hw hwx).trans hb2⟩⟩

end TruncBrunPf1221
