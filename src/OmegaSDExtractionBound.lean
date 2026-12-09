import OmegaSDExtractionRemainder
import OmegaSDExtractionScalar
import OmegaSDExtractionError
import OmegaSDExtractionCertificates

open Complex MeasureTheory
namespace OmegaSDExtractionBound
open OmegaSDExtractionCore OmegaSDExtractionRemainder OmegaSDExtractionScalar OmegaSDExtractionError

theorem bound (hExp : OmegaSDPlan.ExpSeries) (hSt : OmegaSDPlan.StirlingUpper)
    (hTaylor : OmegaSDPlan.Taylor2)
    (R R1 S2 CE CL X L y r : ℝ) (hR : 0 < R) (hRR : R < R1)
    (hS : 0 ≤ S2) (hCE : 0 ≤ CE) (hCL : 0 ≤ CL) (hX : 0 < X) (hL : 1 ≤ L)
    (hy : 0 < y) (hylog : y = Real.log L) (hc : y ^ 3 ≤ L)
    (hr : 0 < r) (hrR : r ≤ R) (n : ℕ) (hn : 1 ≤ n) (hry : r * y = n)
    (hLap : ∀ m : ℕ, 1 ≤ m →
      (∫ t in (-Real.pi)..Real.pi, 2 * (1 - Real.cos t) * Real.exp ((m : ℝ) * Real.cos t)) ≤
        CL * Real.exp m / (m : ℝ) ^ ((3 : ℝ) / 2))
    (P G : ℂ → ℂ) (hP : Continuous (fun t => P (circle r t)))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ R → ‖deriv (deriv G) z‖ ≤ S2)
    (hE : ∀ z : ℂ, ‖z‖ ≤ R →
      ‖P z - (X : ℂ) * (L : ℂ) ^ (z - 1) * (z * G z)‖ ≤ CE * X * L ^ (z.re - 2)) :
    ‖fourier r (n + 1) P - ((X / L * (y ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) * G r‖ ≤
      (Real.exp 1 * (S2 * CL / (2 * Real.pi) + CE)) * (X / L) *
        (y ^ n / (n.factorial : ℝ)) * ((n + 1 : ℕ) : ℝ) / y ^ 2 := by
  let A : ℝ := y ^ n / (n.factorial : ℝ)
  let H : ℝ := X / L
  let K : ℝ := S2 * CL / (2 * Real.pi)
  let F : ℂ → ℂ := fun z => (H : ℂ) * (z * (G z * Complex.exp ((y : ℂ) * z)))
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hgc := continuous_on_circle G R1 r hr.le (hrR.trans_lt hRR) hG
  have hec : Continuous (fun t => Complex.exp ((y : ℂ) * circle r t)) := by
    unfold circle; fun_prop
  have hF : Continuous (fun t => F (circle r t)) :=
    continuous_const.mul ((continuous_circle r).mul (hgc.mul hec))
  have hFid (z : ℂ) : F z = (X : ℂ) * (L : ℂ) ^ (z - 1) * (z * G z) := by
    dsimp [F, H]
    rw [hylog, logpower_main X L hL0]
  have hErr0 := error_fourier r hr (n + 1) P F CE X L hCE hX.le hL
    (fun z hz => by rw [hFid]; exact hE z (hz.trans hrR))
  rw [real_logpower L y r hL0 hylog n hry] at hErr0
  have hErr : ‖fourier r (n + 1) (fun z => P z - F z)‖ ≤
      Real.exp 1 * CE * H * A * ((n + 1 : ℕ) : ℝ) / y ^ 2 := by
    calc
      _ ≤ CE * X * (Real.exp n / L ^ 2) / r ^ (n + 1) := hErr0
      _ = (CE * X / L ^ 2) * (Real.exp n / r ^ (n + 1)) := by ring
      _ ≤ (CE * X / L ^ 2) * (Real.exp 1 * A * y) :=
        mul_le_mul_of_nonneg_left (error_ratio hSt y r hy hr n hn hry) (by positivity)
      _ = (Real.exp 1 * CE * H * A) * (y / L) :=
        OmegaSDExtractionCertificates.error_scale CE X L (Real.exp 1) A y
      _ ≤ (Real.exp 1 * CE * H * A) * (((n + 1 : ℕ) : ℝ) / y ^ 2) :=
        mul_le_mul_of_nonneg_left (log_error_small L y hL0 hy hc (n + 1) (by omega)) (by positivity)
      _ = _ := by ring
  have hMain0 := saddle_remainder hExp hTaylor R R1 S2 y r CL hR hRR hy hr hrR n hn hry hLap G hG hB
  have hMain1 : ‖fourier r n (fun z => G z * Complex.exp ((y : ℂ) * z)) -
      G r * ((y : ℂ) ^ n / (n.factorial : ℂ))‖ ≤
      K * (Real.exp 1 * A * ((n : ℝ) / y ^ 2)) :=
    hMain0.trans (mul_le_mul_of_nonneg_left (remainder_ratio hSt y r hy hr n hn hry) hK)
  have hMain : ‖fourier r (n + 1) F - ((H * A : ℝ) : ℂ) * G r‖ ≤
      Real.exp 1 * K * H * A * ((n + 1 : ℕ) : ℝ) / y ^ 2 := by
    have hid : fourier r (n + 1) F - ((H * A : ℝ) : ℂ) * G r =
        (H : ℂ) * (fourier r n (fun z => G z * Complex.exp ((y : ℂ) * z)) -
          G r * ((y : ℂ) ^ n / (n.factorial : ℂ))) := by
      dsimp only [F]
      rw [fourier_const_mul, fourier_shift r hr]
      dsimp only [A]
      push_cast
      ring
    rw [hid, norm_mul]
    have hnH : ‖(H : ℂ)‖ = H := by simp [abs_of_nonneg hH]
    rw [hnH]
    calc
      _ ≤ H * (K * (Real.exp 1 * A * ((n : ℝ) / y ^ 2))) :=
        mul_le_mul_of_nonneg_left hMain1 hH
      _ ≤ H * (K * (Real.exp 1 * A * (((n + 1 : ℕ) : ℝ) / y ^ 2))) := by
        gcongr
        exact_mod_cast Nat.le_succ n
      _ = _ := by ring
  have htriangle :
      ‖fourier r (n + 1) P - ((H * A : ℝ) : ℂ) * G r‖ ≤
        ‖fourier r (n + 1) (fun z => P z - F z)‖ +
          ‖fourier r (n + 1) F - ((H * A : ℝ) : ℂ) * G r‖ := by
    rw [fourier_sub r (n + 1) P F hP hF]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc
    _ ≤ _ := htriangle
    _ ≤ Real.exp 1 * CE * H * A * ((n + 1 : ℕ) : ℝ) / y ^ 2 +
        Real.exp 1 * K * H * A * ((n + 1 : ℕ) : ℝ) / y ^ 2 := add_le_add hErr hMain
    _ = _ := OmegaSDExtractionCertificates.sum_scale (Real.exp 1) CE K H A
        ((n + 1 : ℕ) : ℝ) y
end OmegaSDExtractionBound
