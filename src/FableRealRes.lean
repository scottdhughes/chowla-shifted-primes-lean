import TitchDefs
import OwnerTitch
import OwnerTitch2

/-!
# `Titch.RealPin` and `Titch.ResiduePin` (DkRes)

`RealPin`. Write `F s = zeta1 s ^ k * A k h s / s`. Every local factor satisfies
`locFactor k h q (conj s) = conj (locFactor k h q s)` (`Complex.cpow_conj`, the base `q` being a
nonnegative real). `conj` is a continuous ring hom and an involution, so `∏' conj ∘ f = conj (∏' f)`
whether or not `f` is multipliable (both sides are `1` when it is not). With `riemannZeta_conj` this gives
`F = conj ∘ F ∘ conj` on all of `ℂ`, for every `k` and `h`. Since
`deriv (conj ∘ f ∘ conj) = conj ∘ deriv f ∘ conj` for every `f` (`deriv_conj_conj`, no hypothesis),
induction gives the same for `iteratedDeriv n`. So every `iteratedDeriv n F 1` is fixed by `conj`, every
`resCoeff k (A k h) m` is real, and so is `Q k h T` for real `T`. This proves `RealPin` without its
hypotheses `1 ≤ k` and `h ≠ 0` (`realPin_all`).

`ResiduePin`. On the circle `|s − 1| = 1/2` we have `s ≠ 1`, so `riemannZeta s = zeta1 s / (s − 1)` and the
integrand is `(1/(s − 1)^k) • G s` with `G s = x^s · F s`. `G` is differentiable on the half plane
`Re s > 1/4` (`OwnerTitch.A_differentiableOn`, `OwnerTitch.zeta1_analytic`), which contains the closed
disc, so the Cauchy formula for derivatives
(`DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul`) gives
`∮ = (2πi/(k−1)!) · iteratedDeriv (k−1) G 1` for `k ≥ 1`. The Leibniz rule (`iteratedDeriv_fun_mul`) with
`x^s = exp (log x · s)`, whose `i`-th derivative at `1` is `(log x)^i x` (`iteratedDeriv_cexp_const_mul`),
and `C(n,i) i! (n−i)! = n!` give `x Q_{k,h}(log x)`. For `k = 0` both sides are `0` (Cauchy's theorem
on the disc; `ResPoly 0` is an empty sum), so `ResiduePin` also holds without `1 ≤ k`
(`residuePin_all`).
-/

namespace FableRealRes

open Finset Titch ComplexConjugate Filter Topology

/-! ## RealPin -/

/-- `iteratedDeriv` commutes with `f ↦ conj ∘ f ∘ conj`, for every `f`. -/
lemma iteratedDeriv_conj_conj (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv n f ∘ conj := by
  induction n with
  | zero =>
    funext s
    simp
  | succ n ih => rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, deriv_conj_conj]

/-- `conj` commutes with `tprod`, whether or not the product is multipliable. -/
lemma tprod_conj {ι : Type*} (f : ι → ℂ) : ∏' i, conj (f i) = conj (∏' i, f i) := by
  by_cases hf : Multipliable f
  · exact (hf.map_tprod (starRingEnd ℂ) Complex.continuous_conj).symm
  · have hg : ¬ Multipliable (fun i => conj (f i)) := by
      intro hg
      apply hf
      have h2 := hg.map (starRingEnd ℂ) Complex.continuous_conj
      have e : ((starRingEnd ℂ) ∘ fun i => conj (f i)) = f := by
        funext i
        simp
      rwa [e] at h2
    rw [tprod_eq_one_of_not_multipliable hf, tprod_eq_one_of_not_multipliable hg, map_one]

lemma natCast_cpow_conj (q : ℕ) (s : ℂ) : (q : ℂ) ^ (conj s) = conj ((q : ℂ) ^ s) := by
  have harg : (q : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]

lemma locFactor_conj (k : ℕ) (h : ℤ) (q : ℕ) (s : ℂ) :
    locFactor k h q (conj s) = conj (locFactor k h q s) := by
  have e : (q : ℂ) ^ (-(conj s)) = conj ((q : ℂ) ^ (-s)) := by
    rw [← map_neg, natCast_cpow_conj]
  unfold locFactor
  split_ifs
  · simp only [e, map_mul, map_div₀, map_pow, map_sub, map_one, Complex.conj_natCast]
  · simp only [e, map_mul, map_div₀, map_pow, map_sub, map_one, Complex.conj_natCast]

lemma A_conj (k : ℕ) (h : ℤ) (s : ℂ) : A k h (conj s) = conj (A k h s) := by
  unfold A
  rw [← tprod_conj]
  exact tprod_congr (fun q => locFactor_conj k h (q : ℕ) s)

lemma zeta1_conj (s : ℂ) : zeta1 (conj s) = conj (zeta1 s) := by
  unfold zeta1
  by_cases hs : s = 1
  · subst hs
    simp
  · have hs' : conj s ≠ 1 := by
      intro h1
      apply hs
      have := congrArg conj h1
      simpa using this
    simp only [hs, hs', ↓reduceIte, map_mul, map_sub, map_one, riemannZeta_conj]

/-- The function whose Taylor coefficients at `1` are `resCoeff k (A k h)`. -/
noncomputable def F (k : ℕ) (h : ℤ) (s : ℂ) : ℂ := zeta1 s ^ k * A k h s / s

lemma F_conj (k : ℕ) (h : ℤ) (s : ℂ) : F k h (conj s) = conj (F k h s) := by
  unfold F
  rw [zeta1_conj, A_conj k h s, map_div₀, map_mul, map_pow]

lemma F_conj_eq (k : ℕ) (h : ℤ) : F k h = conj ∘ F k h ∘ conj := by
  funext s
  simp only [Function.comp_apply]
  rw [F_conj k h s, Complex.conj_conj]

lemma conj_iteratedDeriv_F (k : ℕ) (h : ℤ) (m : ℕ) :
    conj (iteratedDeriv m (F k h) 1) = iteratedDeriv m (F k h) 1 := by
  have h1 : iteratedDeriv m (F k h) 1 = iteratedDeriv m (conj ∘ F k h ∘ conj) 1 := by
    rw [← F_conj_eq]
  rw [iteratedDeriv_conj_conj] at h1
  simp only [Function.comp_apply, map_one] at h1
  exact h1.symm

/-- `RealPin` without its hypotheses `1 ≤ k` and `h ≠ 0`. -/
theorem realPin_all (k : ℕ) (h : ℤ) (T : ℝ) : (Q k h T).im = 0 := by
  have hF : (fun s : ℂ => zeta1 s ^ k * A k h s / s) = F k h := rfl
  have key : conj (Q k h T) = Q k h T := by
    unfold Q ResPoly resCoeff
    rw [hF, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, map_div₀, map_div₀, conj_iteratedDeriv_F k h, map_pow, Complex.conj_ofReal,
      map_natCast, map_natCast]
  exact Complex.conj_eq_iff_im.mp key

theorem realPin : Titch.RealPin := fun k h T _ _ => realPin_all k h T

/-! ## ResiduePin -/

lemma re_gt_of_mem_closedBall (s : ℂ) (hs : s ∈ Metric.closedBall (1 : ℂ) (1 / 2)) :
    1 / 4 < s.re := by
  have h1 : ‖s - 1‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using hs
  have h2 := Complex.abs_re_le_norm (s - 1)
  have h3 : (s - 1).re = s.re - 1 := by simp
  rw [h3] at h2
  have := (abs_le.mp (h2.trans h1)).1
  linarith

lemma ne_zero_of_re_gt (s : ℂ) (hs : s ∈ {s : ℂ | 1 / 4 < s.re}) : s ≠ 0 := by
  intro h0
  have hs' : 1 / 4 < s.re := hs
  rw [h0, Complex.zero_re] at hs'
  norm_num at hs'

lemma cpow_eq_exp (x : ℝ) (hx : 0 < x) :
    (fun s : ℂ => (x : ℂ) ^ s) = fun s : ℂ => Complex.exp (((Real.log x : ℝ) : ℂ) * s) := by
  funext s
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]

lemma differentiable_cpow (x : ℝ) (hx : 0 < x) : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ s) := by
  rw [cpow_eq_exp x hx]
  fun_prop

lemma iteratedDeriv_cpow_one (x : ℝ) (hx : 0 < x) (i : ℕ) :
    iteratedDeriv i (fun s : ℂ => (x : ℂ) ^ s) 1 = ((Real.log x : ℝ) : ℂ) ^ i * (x : ℂ) := by
  rw [cpow_eq_exp x hx, iteratedDeriv_cexp_const_mul]
  simp only [mul_one]
  rw [Complex.ofReal_log hx.le, Complex.exp_log (by exact_mod_cast hx.ne')]

lemma F_differentiableOn (k : ℕ) (h : ℤ) (hh : h ≠ 0) :
    DifferentiableOn ℂ (F k h) {s : ℂ | 1 / 4 < s.re} := by
  have hz1 : Differentiable ℂ zeta1 := fun s => (OwnerTitch.zeta1_analytic s).differentiableAt
  have hAd : DifferentiableOn ℂ (A k h) {s : ℂ | 1 / 4 < s.re} :=
    OwnerTitch.A_differentiableOn k h hh (1 / 4) (by norm_num)
  exact ((hz1.pow k).differentiableOn.mul hAd).div differentiableOn_id ne_zero_of_re_gt

/-- `ResiduePin` for `k = n + 1`. -/
theorem residue_succ (n : ℕ) (h : ℤ) (x : ℝ) (hh : h ≠ 0) (hx : 0 < x) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ s in C((1 : ℂ), 1 / 2), (x : ℂ) ^ s * riemannZeta s ^ (n + 1) * A (n + 1) h s / s) =
      (x : ℂ) * Q (n + 1) h (Real.log x) := by
  have hUopen : IsOpen {s : ℂ | 1 / 4 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFd := F_differentiableOn (n + 1) h hh
  have hGd : DifferentiableOn ℂ (fun s : ℂ => (x : ℂ) ^ s * F (n + 1) h s)
      (Metric.closedBall (1 : ℂ) (1 / 2)) :=
    ((differentiable_cpow x hx).differentiableOn.mul hFd).mono
      (fun s hs => re_gt_of_mem_closedBall s hs)
  have hC := hGd.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0 : ℝ) < 1 / 2) n
  have hEq : Set.EqOn (fun s : ℂ => (x : ℂ) ^ s * riemannZeta s ^ (n + 1) * A (n + 1) h s / s)
      (fun s : ℂ => (1 / (s - 1) ^ (n + 1)) • ((x : ℂ) ^ s * F (n + 1) h s))
      (Metric.sphere (1 : ℂ) (1 / 2)) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h1
      rw [h1, Metric.mem_sphere, dist_self] at hs
      norm_num at hs
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_eq_norm] at hs
      norm_num at hs
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hz : riemannZeta s = zeta1 s / (s - 1) := by
      unfold zeta1
      simp only [hs1, ↓reduceIte]
      field_simp
    simp only [smul_eq_mul, F]
    rw [hz, div_pow]
    field_simp
  rw [circleIntegral.integral_congr (by norm_num) hEq, hC]
  have hEc : ContDiffAt ℂ n (fun s : ℂ => (x : ℂ) ^ s) 1 := by
    rw [cpow_eq_exp x hx]
    fun_prop
  have hFc : ContDiffAt ℂ n (F (n + 1) h) 1 :=
    (hFd.analyticAt (hUopen.mem_nhds (by norm_num))).contDiffAt
  rw [iteratedDeriv_fun_mul hEc hFc]
  simp only [iteratedDeriv_cpow_one x hx]
  unfold Q ResPoly resCoeff
  have hF : (fun s : ℂ => zeta1 s ^ (n + 1) * A (n + 1) h s / s) = F (n + 1) h := rfl
  rw [hF]
  simp only [Nat.add_sub_cancel]
  rw [smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hi0 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hni0 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have hch : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hin).ne'
  rw [← hc]
  field_simp

/-- `ResiduePin` for `k = 0`: both sides vanish. -/
theorem residue_zero (h : ℤ) (x : ℝ) (hh : h ≠ 0) (hx : 0 < x) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ s in C((1 : ℂ), 1 / 2), (x : ℂ) ^ s * riemannZeta s ^ 0 * A 0 h s / s) =
      (x : ℂ) * Q 0 h (Real.log x) := by
  have hAd : DifferentiableOn ℂ (A 0 h) {s : ℂ | 1 / 4 < s.re} :=
    OwnerTitch.A_differentiableOn 0 h hh (1 / 4) (by norm_num)
  have hd : DifferentiableOn ℂ (fun s : ℂ => (x : ℂ) ^ s * riemannZeta s ^ 0 * A 0 h s / s)
      (Metric.closedBall (1 : ℂ) (1 / 2)) := by
    simp only [pow_zero, mul_one]
    exact (((differentiable_cpow x hx).differentiableOn.mul hAd).div differentiableOn_id
      ne_zero_of_re_gt).mono (fun s hs => re_gt_of_mem_closedBall s hs)
  rw [(hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
    (by norm_num)]
  simp [Q, ResPoly]

/-- `ResiduePin` without its hypothesis `1 ≤ k`. -/
theorem residuePin_all (k : ℕ) (h : ℤ) (x : ℝ) (hh : h ≠ 0) (hx : 0 < x) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ s in C((1 : ℂ), 1 / 2), (x : ℂ) ^ s * riemannZeta s ^ k * A k h s / s) =
      (x : ℂ) * Q k h (Real.log x) := by
  rcases k with _ | n
  · exact residue_zero h x hh hx
  · exact residue_succ n h x hh hx

theorem residuePin : Titch.ResiduePin := fun k h x _ hh hx => residuePin_all k h x hh hx

end FableRealRes
