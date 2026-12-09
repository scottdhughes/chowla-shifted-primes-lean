import Mathlib
import OmegaSDDefs

namespace OmegaSDMean3
open Finset


/-- Regroup a finite Dirichlet convolution; no conditions at zero are needed. -/
theorem regroup_nat (b d : ℕ → ℂ) (K : ℕ) :
    (∑ N ∈ Icc 1 K, ∑ p ∈ N.divisorsAntidiagonal, b p.1 * d p.2) =
      ∑ m ∈ Icc 1 K, b m * ∑ n ∈ Icc 1 (K / m), d n := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (⟨p.2.1, p.2.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hN, hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hN1, hNK⟩ := Finset.mem_Icc.mp hN
    obtain ⟨hprod, hN0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hm : 0 < p.2.1 := by
      by_contra h
      have : p.2.1 = 0 := by omega
      simp_all
    have hn : 0 < p.2.2 := by
      by_contra h
      have : p.2.2 = 0 := by omega
      simp_all
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      constructor
      · exact hm
      · nlinarith
    · apply Finset.mem_Icc.mpr
      constructor
      · exact hn
      · apply (Nat.le_div_iff_mul_le hm).mpr
        nlinarith
  · intro a ha c hc hac
    obtain ⟨haN, ha⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hcN, hc⟩ := Finset.mem_sigma.mp hc
    have hpa := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have hpc := (Nat.mem_divisorsAntidiagonal.mp hc).1
    have hfst : a.2.1 = c.2.1 := congrArg Sigma.fst hac
    have hsnd : a.2.2 = c.2.2 := by simpa using congrArg Sigma.snd hac
    have hN : a.1 = c.1 := by rw [← hpa, ← hpc, hfst, hsnd]
    cases a with
    | mk a p =>
      cases c with
      | mk c q =>
        dsimp at hfst hsnd hN
        subst c
        congr 1
        exact Prod.ext hfst hsnd
  · intro q hq
    obtain ⟨hm, hn⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn1, hnK⟩ := Finset.mem_Icc.mp hn
    have hm0 : 0 < q.1 := by omega
    have hprod : q.1 * q.2 ≤ K := by
      have := (Nat.le_div_iff_mul_le hm0).mp hnK
      nlinarith
    refine ⟨⟨q.1 * q.2, (q.1, q.2)⟩, ?_, rfl⟩
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨by nlinarith, hprod⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by positivity⟩
  · intro p hp
    rfl

/-- Real cutoffs, including cutoffs below one. -/
theorem regroup (b d : ℕ → ℂ) (X : ℝ) :
    (∑ N ∈ Icc 1 ⌊X⌋₊, ∑ p ∈ N.divisorsAntidiagonal, b p.1 * d p.2) =
      ∑ m ∈ Icc 1 ⌊X⌋₊, b m * ∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, d n := by
  simpa only [Nat.floor_div_natCast] using regroup_nat b d ⌊X⌋₊


/-- Every nonnegative real power of log is bounded by every positive power of x. -/
theorem log_rpow_le_power (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ A ≤ C * x ^ ε := by
  by_cases hA0 : A = 0
  · subst A
    refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    simpa using Real.one_le_rpow hx hε.le
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    let δ := ε / A
    have hδ : 0 < δ := div_pos hε hApos
    refine ⟨δ ^ (-A), Real.rpow_pos_of_pos hδ _, ?_⟩
    intro x hx
    have hx0 : 0 ≤ x := le_trans zero_le_one hx
    calc
      (Real.log x) ^ A ≤ (x ^ δ / δ) ^ A :=
        Real.rpow_le_rpow (Real.log_nonneg hx) (Real.log_le_rpow_div hx0 hδ) hA
      _ = δ ^ (-A) * x ^ ε := by
        rw [Real.div_rpow (Real.rpow_nonneg hx0 _) hδ.le, ← Real.rpow_mul hx0]
        have he : δ * A = ε := by dsimp [δ]; field_simp
        rw [he, Real.rpow_neg hδ.le]
        ring

theorem log_rpow_le_sigma (σ A : ℝ) (hσ : σ < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (Real.log m) ^ A ≤ C * (m : ℝ) ^ ((1 - σ) / 2) := by
  obtain ⟨C, hC, h⟩ := log_rpow_le_power A ((1 - σ) / 2) hA (by linarith)
  exact ⟨C, hC, fun m hm => h m (by exact_mod_cast hm)⟩


/-- Weighted bounded partial sums imply the same bound on arbitrary finite positive indices. -/
theorem weighted_sum_le (b : ℕ → ℂ) (σ M : ℝ)
    (hb : ∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M)
    (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m) :
    ∑ m ∈ s, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M := by
  classical
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Icc 1 (s.sup id)) ?_ ?_) (hb _)
  · intro m hm
    exact Finset.mem_Icc.mpr ⟨hs m hm, Finset.le_sup (f := id) hm⟩
  · intro m hm hms
    positivity

/-- Exact comparison of the Dirichlet norm and weighted norm at a positive index. -/
theorem norm_div_factor (b : ℕ → ℂ) (σ : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ‖b m / (m : ℂ)‖ = (‖b m‖ * (m : ℝ) ^ (-σ)) * (m : ℝ) ^ (σ - 1) := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [mul_assoc, ← Real.rpow_add hm0]
  have he : -σ + (σ - 1) = -1 := by ring
  rw [he, Real.rpow_neg_one, norm_div]
  simp [div_eq_mul_inv]

/-- A finite tail estimate at any positive real cutoff Y. -/
theorem finite_tail_le (b : ℕ → ℂ) (σ M : ℝ) (hσ : σ < 1)
    (hb : ∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M)
    (Y : ℝ) (hY : 0 < Y) (s : Finset ℕ)
    (hs : ∀ m ∈ s, 1 ≤ m ∧ Y ≤ (m : ℝ)) :
    ∑ m ∈ s, ‖b m / (m : ℂ)‖ ≤ M * Y ^ (σ - 1) := by
  calc
    ∑ m ∈ s, ‖b m / (m : ℂ)‖ ≤
        ∑ m ∈ s, (‖b m‖ * (m : ℝ) ^ (-σ)) * Y ^ (σ - 1) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [norm_div_factor b σ m (hs m hm).1]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hY (hs m hm).2 (by linarith)) (by positivity)
    _ = (∑ m ∈ s, ‖b m‖ * (m : ℝ) ^ (-σ)) * Y ^ (σ - 1) := by
      rw [Finset.sum_mul]
    _ ≤ M * Y ^ (σ - 1) :=
      mul_le_mul_of_nonneg_right (weighted_sum_le b σ M hb s (fun m hm => (hs m hm).1))
        (Real.rpow_nonneg hY.le _)

/-- Absolute summability over all naturals; the term at zero is zero. -/
theorem summable_norm_div (b : ℕ → ℂ) (σ M : ℝ) (hσ : σ < 1)
    (hb : ∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M) :
    Summable (fun m : ℕ => ‖b m / (m : ℂ)‖) := by
  classical
  apply summable_of_sum_le (fun m => norm_nonneg _) (c := M)
  intro s
  have he : (∑ m ∈ s, ‖b m / (m : ℂ)‖) =
      ∑ m ∈ s.erase 0, ‖b m / (m : ℂ)‖ := by
    exact (Finset.sum_erase (s := s) (a := 0) (by simp)).symm
  rw [he]
  simpa using finite_tail_le b σ M hσ hb 1 zero_lt_one (s.erase 0) (by
    intro m hm
    have hm0 := (Finset.mem_erase.mp hm).1
    have hm1 : 1 ≤ m := by omega
    exact ⟨hm1, by exact_mod_cast hm1⟩)

theorem summable_div (b : ℕ → ℂ) (σ M : ℝ) (hσ : σ < 1)
    (hb : ∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M) :
    Summable (fun m : ℕ => b m / (m : ℂ)) :=
  (summable_norm_div b σ M hσ hb).of_norm

/-- Infinite absolute tail, at any positive real cutoff. -/
theorem infinite_tail_le (b : ℕ → ℂ) (σ M : ℝ) (hσ : σ < 1)
    (hb : ∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M)
    (Y : ℝ) (hY : 0 < Y) :
    (∑' m : ℕ, if Y < (m : ℝ) then ‖b m / (m : ℂ)‖ else 0) ≤ M * Y ^ (σ - 1) := by
  classical
  apply Real.tsum_le_of_sum_le
  · intro m
    change 0 ≤ (if Y < (m : ℝ) then ‖b m / (m : ℂ)‖ else 0)
    split_ifs <;> positivity
  · intro s
    rw [← Finset.sum_filter]
    apply finite_tail_le b σ M hσ hb Y hY (s.filter (fun m => Y < (m : ℝ)))
    intro m hm
    have hy := (Finset.mem_filter.mp hm).2
    have hm0 : 0 < m := by exact_mod_cast (lt_trans hY hy)
    exact ⟨by omega, hy.le⟩

/-- The exact exponent in the square-root cutoff used in step (3). -/
theorem sqrt_rpow_tail (X σ : ℝ) (hX : 0 < X) :
    (Real.sqrt X) ^ (σ - 1) = X ^ (-(1 - σ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX.le]
  congr 1
  ring

/-- Finite tail in the notation of the question. -/
theorem sqrt_finite_tail_le (b : ℕ → ℂ) (σ M : ℝ) (hσ : σ < 1)
    (hb : ∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M)
    (X : ℝ) (hX : 0 < X) :
    (∑ m ∈ (Icc 1 ⌊X⌋₊).filter (fun m : ℕ => Real.sqrt X < (m : ℝ)), ‖b m‖ / (m : ℝ)) ≤
      M * X ^ (-(1 - σ) / 2) := by
  have h := finite_tail_le b σ M hσ hb (Real.sqrt X) (Real.sqrt_pos.mpr hX)
    ((Icc 1 ⌊X⌋₊).filter (fun m : ℕ => Real.sqrt X < (m : ℝ))) (by
      intro m hm
      obtain ⟨hm, hy⟩ := Finset.mem_filter.mp hm
      exact ⟨(Finset.mem_Icc.mp hm).1, hy.le⟩)
  simpa [sqrt_rpow_tail X σ hX, norm_div] using h

theorem sqrt_infinite_tail_le (b : ℕ → ℂ) (σ M : ℝ) (hσ : σ < 1)
    (hb : ∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M)
    (X : ℝ) (hX : 0 < X) :
    (∑' m : ℕ, if Real.sqrt X < (m : ℝ) then ‖b m / (m : ℂ)‖ else 0) ≤
      M * X ^ (-(1 - σ) / 2) := by
  simpa [sqrt_rpow_tail X σ hX] using
    infinite_tail_le b σ M hσ hb (Real.sqrt X) (Real.sqrt_pos.mpr hX)


/-- This comparison treats positive and negative exponents separately. -/
theorem rpow_half_interval (B L u e : ℝ) (hB : 0 ≤ B) (hL : 0 < L)
    (hu : L / 2 ≤ u) (huL : u ≤ L) (he : -B ≤ e) :
    u ^ e ≤ (2 : ℝ) ^ B * L ^ e := by
  have hu0 : 0 < u := by linarith
  have htwo : 1 ≤ (2 : ℝ) ^ B := Real.one_le_rpow (by norm_num) hB
  by_cases he0 : 0 ≤ e
  · calc
      u ^ e ≤ L ^ e := Real.rpow_le_rpow hu0.le huL he0
      _ ≤ (2 : ℝ) ^ B * L ^ e := le_mul_of_one_le_left (by positivity) htwo
  · have hen : e ≤ 0 := le_of_not_ge he0
    calc
      u ^ e ≤ (L / 2) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) hu hen
      _ = (2 : ℝ) ^ (-e) * L ^ e := by
        rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ ≤ (2 : ℝ) ^ B * L ^ e := by
        gcongr
        · norm_num
        · linarith

/-- Uniform difference on a multiplicative interval, valid for every L>0. -/
theorem cpow_diff_half (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R)
    (L u : ℝ) (hL : 0 < L) (hu : L / 2 ≤ u) (huL : u ≤ L) :
    ‖(u : ℂ) ^ (z - 1) - (L : ℂ) ^ (z - 1)‖ ≤
      ((R + 1) * (2 : ℝ) ^ (R + 2)) * (L - u) * L ^ (z.re - 2) := by
  have hu0 : 0 < u := by linarith
  have hzre : -R ≤ z.re := by
    have := Complex.abs_re_le_norm z
    have := neg_le_abs z.re
    linarith
  have hderiv : ∀ t ∈ Set.Icc u L,
      HasDerivWithinAt (fun v : ℝ => (v : ℂ) ^ (z - 1))
        ((z - 1) * (t : ℂ) ^ (z - 1 - 1)) (Set.Icc u L) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hu0 ht.1
    by_cases hz1 : z = 1
    · subst z
      simpa using (hasDerivAt_const t (1 : ℂ)).hasDerivWithinAt
    · exact (hasDerivAt_ofReal_cpow_const ht0.ne' (sub_ne_zero.mpr hz1)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico u L,
      ‖(z - 1) * (t : ℂ) ^ (z - 1 - 1)‖ ≤
        ((R + 1) * (2 : ℝ) ^ (R + 2)) * L ^ (z.re - 2) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hu0 ht.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.sub_re, Complex.one_re]
    have he : z.re - 1 - 1 = z.re - 2 := by ring
    rw [he]
    have hn : ‖z - 1‖ ≤ R + 1 := by
      exact (norm_sub_le _ _).trans (by simpa using add_le_add_right hz 1)
    have hp := rpow_half_interval (R + 2) L t (z.re - 2) (by linarith) hL
      (le_trans hu ht.1) ht.2.le (by linarith)
    calc
      ‖z - 1‖ * t ^ (z.re - 2) ≤
          (R + 1) * ((2 : ℝ) ^ (R + 2) * L ^ (z.re - 2)) :=
        mul_le_mul hn hp (by positivity) (by linarith)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound L ⟨huL, le_rfl⟩
  rw [norm_sub_rev] at h
  convert h using 1 <;> ring

/-- The requested logarithmic power difference for X>=3 and 1<=m<=sqrt X. -/
theorem log_cpow_diff (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ X : ℝ, 3 ≤ X →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ 2 ≤ X →
        ‖(Real.log (X / m) : ℂ) ^ (z - 1) - (Real.log X : ℂ) ^ (z - 1)‖ ≤
          C * Real.log m * Real.log X ^ (z.re - 2) := by
  refine ⟨(R + 1) * (2 : ℝ) ^ (R + 2), by positivity, ?_⟩
  intro z hz X hX m hm hmX
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hlogs : 2 * Real.log m ≤ Real.log X := by
    have h := Real.log_le_log (sq_pos_of_pos hm0) hmX
    simpa [Real.log_pow] using h
  have h := cpow_diff_half R hR z hz (Real.log X) (Real.log X - Real.log m) hL
    (by linarith) (by linarith)
  rw [Real.log_div hX0.ne' hm0.ne']
  convert h using 1 <;> ring


/-- The reciprocal Gamma function is uniformly bounded on a closed disc. -/
theorem inv_gamma_bound (R : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖(Complex.Gamma z)⁻¹‖ ≤ G := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro z hz
  apply le_trans (hK z ?_) (le_max_left _ _)
  simpa using hz

/-- A range of real powers with a positive lower bound on the base. -/
theorem rpow_le_one_add_rpow (a R B x e : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hax : a ≤ x) (heB : -B ≤ e) (heR : e ≤ R) :
    x ^ e ≤ (1 + a ^ (-B)) * (1 + x) ^ R := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hC : 1 ≤ 1 + a ^ (-B) := by
    have := Real.rpow_nonneg ha.le (-B)
    linarith
  have hpow : 1 ≤ (1 + x) ^ R := Real.one_le_rpow (by linarith) hR
  by_cases hx1 : 1 ≤ x
  · calc
      x ^ e ≤ x ^ R := Real.rpow_le_rpow_of_exponent_le hx1 heR
      _ ≤ (1 + x) ^ R := Real.rpow_le_rpow hx.le (by linarith) hR
      _ ≤ (1 + a ^ (-B)) * (1 + x) ^ R :=
        le_mul_of_one_le_left (by positivity) hC
  · calc
      x ^ e ≤ x ^ (-B) := Real.rpow_le_rpow_of_exponent_ge hx (le_of_not_ge hx1) heB
      _ ≤ a ^ (-B) := Real.rpow_le_rpow_of_nonpos ha hax (by linarith)
      _ ≤ 1 + a ^ (-B) := by linarith
      _ ≤ (1 + a ^ (-B)) * (1 + x) ^ R :=
        le_mul_of_one_le_right (by positivity) hpow

/-- The exact sum below the first nontrivial index. -/
theorem dz_sum_eq_one (z : ℂ) (t : ℝ) (ht : 1 ≤ t) (ht2 : t < 2) :
    (∑ n ∈ Icc 1 ⌊t⌋₊, OmegaSD.dz z n) = 1 := by
  have hf : ⌊t⌋₊ = 1 := (Nat.floor_eq_iff (by linarith : 0 ≤ t)).mpr (by norm_num; exact ⟨ht, ht2⟩)
  simp [hf, OmegaSD.dz]

/-- Crude bound for every t>=1, including the interval [1,2). -/
theorem crude_D (hMV : OmegaSD.MV717) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ t : ℝ, 1 ≤ t →
      ‖∑ n ∈ Icc 1 ⌊t⌋₊, OmegaSD.dz z n‖ ≤ C * t * (1 + Real.log t) ^ R := by
  obtain ⟨K, hK⟩ := hMV R hR
  obtain ⟨G, hG, hgamma⟩ := inv_gamma_bound R
  let H : ℝ := 1 + (Real.log 2) ^ (-(R + 2))
  have hH : 0 < H := by dsimp [H]; positivity
  let C : ℝ := (|K| + G) * H + 1
  have hC : 1 ≤ C := by
    have := mul_nonneg (add_nonneg (abs_nonneg K) hG) hH.le
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro z hz t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hbase : 1 ≤ (1 + Real.log t) ^ R := Real.one_le_rpow (by linarith) hR.le
  by_cases ht2 : 2 ≤ t
  · have hl : 0 < Real.log t := Real.log_pos (by linarith)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog2t : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
    have hre : -R ≤ z.re ∧ z.re ≤ R := by
      have h := Complex.abs_re_le_norm z
      have hneg := neg_le_abs z.re
      have hpos := le_abs_self z.re
      constructor <;> linarith
    have hp1 : (Real.log t) ^ (z.re - 1) ≤ H * (1 + Real.log t) ^ R :=
      rpow_le_one_add_rpow (Real.log 2) R (R + 2) (Real.log t) (z.re - 1)
        hlog2 hR.le (by linarith) hlog2t (by linarith [hre.1]) (by linarith [hre.2])
    have hp2 : (Real.log t) ^ (z.re - 2) ≤ H * (1 + Real.log t) ^ R :=
      rpow_le_one_add_rpow (Real.log 2) R (R + 2) (Real.log t) (z.re - 2)
        hlog2 hR.le (by linarith) hlog2t (by linarith [hre.1]) (by linarith [hre.2])
    let main : ℂ := (t : ℂ) * (Real.log t : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹
    have hm : ‖main‖ ≤ t * (H * (1 + Real.log t) ^ R) * G := by
      dsimp [main]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        Complex.norm_cpow_eq_rpow_re_of_pos hl]
      simp only [Complex.sub_re, Complex.one_re]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp1 ht0.le) (hgamma z hz)
        (norm_nonneg _) (by positivity)
    have herr : ‖(∑ n ∈ Icc 1 ⌊t⌋₊, OmegaSD.dz z n) - main‖ ≤
        |K| * t * (H * (1 + Real.log t) ^ R) := by
      apply le_trans (hK z hz t ht2)
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self K) ht0.le) (by positivity))
        (mul_le_mul_of_nonneg_left hp2 (by positivity))
    have htri := norm_add_le ((∑ n ∈ Icc 1 ⌊t⌋₊, OmegaSD.dz z n) - main) main
    rw [sub_add_cancel] at htri
    apply le_trans htri
    have hsum := add_le_add herr hm
    calc
      _ ≤ |K| * t * (H * (1 + Real.log t) ^ R) +
          t * (H * (1 + Real.log t) ^ R) * G := hsum
      _ ≤ C * t * (1 + Real.log t) ^ R := by
        dsimp [C]
        nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + Real.log t) R]
  · rw [dz_sum_eq_one z t ht (lt_of_not_ge ht2), norm_one]
    calc
      (1 : ℝ) ≤ t * (1 + Real.log t) ^ R := one_le_mul_of_one_le_of_one_le ht hbase
      _ ≤ C * t * (1 + Real.log t) ^ R := by
        nlinarith [mul_nonneg ht0.le (Real.rpow_nonneg (by linarith : 0 ≤ 1 + Real.log t) R)]


/-- A numerical lower bound on the logarithm throughout the requested X-range. -/
theorem one_le_log_of_three_le (X : ℝ) (hX : 3 ≤ X) : 1 ≤ Real.log X := by
  have h3 : 1 < Real.log (3 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  exact h3.le.trans (Real.log_le_log (by norm_num) hX)

/-- Positive real powers of 1+log X also admit a global power majorant. -/
theorem one_add_log_bound (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X → (1 + Real.log X) ^ A ≤ C * X ^ ε := by
  obtain ⟨C, hC, hc⟩ := log_rpow_le_power A ε hA hε
  refine ⟨2 ^ A * C, by positivity, ?_⟩
  intro X hX
  have hL := one_le_log_of_three_le X hX
  calc
    (1 + Real.log X) ^ A ≤ (2 * Real.log X) ^ A :=
      Real.rpow_le_rpow (by linarith) (by linarith) hA
    _ = 2 ^ A * (Real.log X) ^ A := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ 2 ^ A * (C * X ^ ε) := mul_le_mul_of_nonneg_left (hc X (by linarith)) (by positivity)
    _ = _ := by ring

/-- A logarithmic moment, uniform in b under its weighted partial-sum bound. -/
theorem log_moment_bound (σ : ℝ) (hσ : σ < 1) :
    ∃ J : ℝ, 0 < J ∧ ∀ (b : ℕ → ℂ) (M : ℝ),
      (∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M) →
      ∀ s : Finset ℕ, (∀ m ∈ s, 1 ≤ m) →
        ∑ m ∈ s, ‖b m / (m : ℂ)‖ * (1 + Real.log m) ≤ M * J := by
  obtain ⟨J, hJ, hj⟩ := log_rpow_le_power 1 (1 - σ) (by norm_num) (by linarith)
  refine ⟨1 + J, by linarith, ?_⟩
  intro b M hb s hs
  have hterm : ∀ m ∈ s,
      ‖b m / (m : ℂ)‖ * (1 + Real.log m) ≤
        (‖b m‖ * (m : ℝ) ^ (-σ)) * (1 + J) := by
    intro m hm
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hs m hm
    have hm0 : 0 < (m : ℝ) := by linarith
    have hpow : (m : ℝ) ^ (σ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
    have hl : Real.log m ≤ J * (m : ℝ) ^ (1 - σ) := by simpa using hj m hm1
    have hpair : (m : ℝ) ^ (σ - 1) * (m : ℝ) ^ (1 - σ) = 1 := by
      rw [← Real.rpow_add hm0]
      have he : σ - 1 + (1 - σ) = 0 := by ring
      rw [he, Real.rpow_zero]
    have hprod : (m : ℝ) ^ (σ - 1) * Real.log m ≤ J := by
      have h := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hm0.le (σ - 1))
      calc
        _ ≤ (m : ℝ) ^ (σ - 1) * (J * (m : ℝ) ^ (1 - σ)) := h
        _ = J := by nlinarith [hpair]
    rw [norm_div_factor b σ m (hs m hm)]
    calc
      _ = (‖b m‖ * (m : ℝ) ^ (-σ)) *
          ((m : ℝ) ^ (σ - 1) + (m : ℝ) ^ (σ - 1) * Real.log m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ ∑ m ∈ s, (‖b m‖ * (m : ℝ) ^ (-σ)) * (1 + J) := Finset.sum_le_sum hterm
    _ = (∑ m ∈ s, ‖b m‖ * (m : ℝ) ^ (-σ)) * (1 + J) := by rw [Finset.sum_mul]
    _ ≤ M * (1 + J) := mul_le_mul_of_nonneg_right (weighted_sum_le b σ M hb s hs) (by linarith)

/-- Uniformly absorb the square-root tail into the target logarithmic error. -/
theorem tail_log_absorb (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ a : ℝ, -R ≤ a → a ≤ R → ∀ X : ℝ, 3 ≤ X →
      X ^ (-δ) * (1 + Real.log X) ^ R ≤ H * Real.log X ^ (a - 2) ∧
      X ^ (-δ) * Real.log X ^ (a - 1) ≤ H * Real.log X ^ (a - 2) := by
  obtain ⟨H1, hH1, h1⟩ := one_add_log_bound (2 * R + 2) δ (by linarith) hδ
  obtain ⟨H2, hH2, h2⟩ := log_rpow_le_power 1 δ (by norm_num) hδ
  refine ⟨H1 + H2, by linarith, ?_⟩
  intro a ha haR X hX
  have hX0 : 0 < X := by linarith
  have hL1 := one_le_log_of_three_le X hX
  have hL : 0 < Real.log X := by linarith
  have hxpair : X ^ δ * X ^ (-δ) = 1 := by rw [← Real.rpow_add hX0]; simp
  have hLp : Real.log X ^ (a - 2) * Real.log X ^ (-(a - 2)) = 1 := by
    rw [← Real.rpow_add hL]; simp
  have hbig : (1 + Real.log X) ^ R * Real.log X ^ (-(a - 2)) ≤
      (1 + Real.log X) ^ (2 * R + 2) := by
    calc
      _ ≤ (1 + Real.log X) ^ R * (1 + Real.log X) ^ (R + 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ Real.log X ^ (R + 2) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          _ ≤ _ := Real.rpow_le_rpow hL.le (by linarith) (by linarith)
      _ = _ := by rw [← Real.rpow_add (by linarith : 0 < 1 + Real.log X)]; congr 1; ring
  have hfirst : X ^ (-δ) * (1 + Real.log X) ^ R ≤ H1 * Real.log X ^ (a - 2) := by
    have h := mul_le_mul_of_nonneg_left (hbig.trans (h1 X hX))
      (mul_nonneg (Real.rpow_nonneg hX0.le (-δ)) (Real.rpow_nonneg hL.le (a - 2)))
    calc
      _ = (X ^ (-δ) * Real.log X ^ (a - 2)) *
          ((1 + Real.log X) ^ R * Real.log X ^ (-(a - 2))) := by
        calc
          _ = (X ^ (-δ) * (1 + Real.log X) ^ R) *
              (Real.log X ^ (a - 2) * Real.log X ^ (-(a - 2))) := by rw [hLp]; ring
          _ = _ := by ring
      _ ≤ (X ^ (-δ) * Real.log X ^ (a - 2)) * (H1 * X ^ δ) := h
      _ = _ := by
        calc
          _ = (H1 * Real.log X ^ (a - 2)) * (X ^ δ * X ^ (-δ)) := by ring
          _ = _ := by rw [hxpair]; ring
  have hlog : X ^ (-δ) * Real.log X ≤ H2 := by
    have h := mul_le_mul_of_nonneg_left (h2 X (by linarith)) (Real.rpow_nonneg hX0.le (-δ))
    simpa only [Real.rpow_one] using (calc
      X ^ (-δ) * Real.log X ^ (1 : ℝ) ≤ X ^ (-δ) * (H2 * X ^ δ) := h
      _ = H2 := by nlinarith [hxpair])
  have hsecond : X ^ (-δ) * Real.log X ^ (a - 1) ≤ H2 * Real.log X ^ (a - 2) := by
    have he : a - 1 = (a - 2) + 1 := by ring
    rw [he, Real.rpow_add hL, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hL.le (a - 2))]
  exact ⟨hfirst.trans (by nlinarith [Real.rpow_nonneg hL.le (a - 2)]),
    hsecond.trans (by nlinarith [Real.rpow_nonneg hL.le (a - 2)])⟩


/-- Norm of the difference between F1 and its truncation at a real cutoff. -/
theorem F1_truncation (b : ℕ → ℂ) (σ M : ℝ) (hσ : σ < 1)
    (hb : ∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M)
    (Y : ℝ) (hY : 1 ≤ Y) :
    ‖(∑' m : ℕ, b m / (m : ℂ)) - ∑ m ∈ Icc 1 ⌊Y⌋₊, b m / (m : ℂ)‖ ≤
      M * Y ^ (σ - 1) := by
  classical
  have hY0 : 0 ≤ Y := by linarith
  have hsum := (summable_div b σ M hσ hb).sum_add_tsum_compl (s := Icc 1 ⌊Y⌋₊)
  have heq : (∑' m : ℕ, b m / (m : ℂ)) - ∑ m ∈ Icc 1 ⌊Y⌋₊, b m / (m : ℂ) =
      ∑' m : ↑((↑(Icc 1 ⌊Y⌋₊) : Set ℕ)ᶜ), b m / (m : ℂ) := by
    linear_combination -hsum
  rw [heq]
  apply le_trans (norm_tsum_le_tsum_norm ((summable_norm_div b σ M hσ hb).subtype _))
  rw [_root_.tsum_subtype ((↑(Icc 1 ⌊Y⌋₊) : Set ℕ)ᶜ) (fun m : ℕ => ‖b m / (m : ℂ)‖)]
  have he : (fun m : ℕ => (↑(Icc 1 ⌊Y⌋₊) : Set ℕ)ᶜ.indicator
      (fun k => ‖b k / (k : ℂ)‖) m) =
      (fun m : ℕ => if Y < (m : ℝ) then ‖b m / (m : ℂ)‖ else 0) := by
    funext m
    by_cases hm0 : m = 0
    · subst m
      simp
    · have hm1 : 1 ≤ m := by omega
      by_cases hm : m ∈ Icc 1 ⌊Y⌋₊
      · have hmY : (m : ℝ) ≤ Y := (Nat.le_floor_iff hY0).mp (Finset.mem_Icc.mp hm).2
        have hmC : m ∉ (↑(Icc 1 ⌊Y⌋₊) : Set ℕ)ᶜ := by simpa using hm
        simp only [Set.indicator, if_neg hmC, if_neg (not_lt_of_ge hmY)]
      · have hmY : Y < (m : ℝ) := (Nat.floor_lt hY0).mp (by
          have : ¬ m ≤ ⌊Y⌋₊ := fun h => hm (Finset.mem_Icc.mpr ⟨hm1, h⟩)
          omega)
        have hmC : m ∈ (↑(Icc 1 ⌊Y⌋₊) : Set ℕ)ᶜ := hm
        rw [Set.indicator_of_mem hmC, if_pos hmY]
  rw [he]
  exact infinite_tail_le b σ M hσ hb Y (by linarith)

/-- Uniform small-index approximation of D_z(X/m). -/
theorem small_kernel (hMV : OmegaSD.MV717) (R : ℝ) (hR : 0 < R) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ X : ℝ, 3 ≤ X →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ 2 ≤ X →
        ‖(∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, OmegaSD.dz z n) -
          ((X / (m : ℝ) : ℝ) : ℂ) * (Real.log X : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹‖ ≤
            S * (X / (m : ℝ)) * (1 + Real.log m) * Real.log X ^ (z.re - 2) := by
  obtain ⟨K, hK⟩ := hMV R hR
  obtain ⟨G, hG, hgamma⟩ := inv_gamma_bound R
  let B : ℝ := (2 : ℝ) ^ (R + 2)
  let P : ℝ := (R + 1) * B
  let S : ℝ := |K| * B + G * P
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨S, hS, ?_⟩
  intro z hz X hX m hm hmX
  have hX0 : 0 < X := by linarith
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have ht : 2 ≤ X / (m : ℝ) := by
    apply (le_div_iff₀ hm0).mpr
    by_cases hm2 : 2 ≤ m
    · have hm2r : 2 ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    · have hmEq : m = 1 := by omega
      simp only [hmEq, Nat.cast_one]
      linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hlt : 0 < Real.log (X / (m : ℝ)) := Real.log_pos (by linarith)
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlogs : 2 * Real.log m ≤ Real.log X := by
    simpa [Real.log_pow] using Real.log_le_log (sq_pos_of_pos hm0) hmX
  have hlogdiv : Real.log (X / (m : ℝ)) = Real.log X - Real.log m := Real.log_div hX0.ne' hm0.ne'
  have hre : -R ≤ z.re := by
    have := Complex.abs_re_le_norm z
    have := neg_le_abs z.re
    linarith
  have hp : Real.log (X / (m : ℝ)) ^ (z.re - 2) ≤ B * Real.log X ^ (z.re - 2) := by
    rw [hlogdiv]
    exact rpow_half_interval (R + 2) (Real.log X) (Real.log X - Real.log m)
      (z.re - 2) (by linarith) hL (by linarith) (by linarith) (by linarith)
  let D : ℂ := ∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, OmegaSD.dz z n
  let U : ℂ := ((X / (m : ℝ) : ℝ) : ℂ) * (Real.log (X / (m : ℝ)) : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹
  let V : ℂ := ((X / (m : ℝ) : ℝ) : ℂ) * (Real.log X : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹
  have herr : ‖D - U‖ ≤ |K| * (X / (m : ℝ)) * (B * Real.log X ^ (z.re - 2)) := by
    apply le_trans (hK z hz (X / (m : ℝ)) ht)
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (by positivity))
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hdiff : ‖U - V‖ ≤ (X / (m : ℝ)) *
      (P * Real.log m * Real.log X ^ (z.re - 2)) * G := by
    have he : U - V = ((X / (m : ℝ) : ℝ) : ℂ) *
        ((Real.log (X / (m : ℝ)) : ℂ) ^ (z - 1) - (Real.log X : ℂ) ^ (z - 1)) *
          (Complex.Gamma z)⁻¹ := by dsimp [U, V]; ring
    rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < X / (m : ℝ))]
    apply mul_le_mul _ (hgamma z hz) (norm_nonneg _) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hd := cpow_diff_half R hR.le z hz (Real.log X) (Real.log X - Real.log m)
      hL (by linarith) (by linarith)
    simpa [hlogdiv, P, B] using hd
  have htri := norm_add_le (D - U) (U - V)
  have he : D - U + (U - V) = D - V := by ring
  rw [he] at htri
  apply le_trans htri
  apply le_trans (add_le_add herr hdiff)
  have hs : |K| * B + G * P * Real.log m ≤ S * (1 + Real.log m) := by
    dsimp [S]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg K) hB) hlm, mul_nonneg hG hP]
  calc
    _ = (X / (m : ℝ)) * Real.log X ^ (z.re - 2) *
        (|K| * B + G * P * Real.log m) := by ring
    _ ≤ (X / (m : ℝ)) * Real.log X ^ (z.re - 2) * (S * (1 + Real.log m)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring


/-- Regrouping in the operand order of the plan's convolution. -/
theorem regroup_comm (f b : ℕ → ℂ) (X : ℝ) :
    (∑ N ∈ Icc 1 ⌊X⌋₊, ∑ p ∈ N.divisorsAntidiagonal, f p.1 * b p.2) =
      ∑ m ∈ Icc 1 ⌊X⌋₊, b m * ∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, f n := by
  rw [← regroup b f X]
  apply Finset.sum_congr rfl
  intro N hN
  calc
    _ = ∑ p ∈ N.divisorsAntidiagonal.map (Equiv.prodComm ℕ ℕ).toEmbedding, f p.1 * b p.2 := by
      rw [Nat.map_swap_divisorsAntidiagonal]
    _ = _ := by rw [Finset.sum_map]; simp [mul_comm]

/-- The full mean-value estimate, generic in b, with its constants chosen uniformly. -/
theorem mean_value (hMV : OmegaSD.MV717) (R : ℝ) (hR : 0 < R) (σ M : ℝ) (hσ : σ < 1) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → ∀ b : ℕ → ℂ,
      (∀ n : ℕ, ∑ m ∈ Icc 1 n, ‖b m‖ * (m : ℝ) ^ (-σ) ≤ M) →
      ∀ X : ℝ, 3 ≤ X →
        ‖(∑ N ∈ Icc 1 ⌊X⌋₊, ∑ p ∈ N.divisorsAntidiagonal, OmegaSD.dz z p.1 * b p.2) -
          (∑' m : ℕ, b m / (m : ℂ)) *
            ((X : ℂ) * (Real.log X : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹)‖ ≤
              C * X * Real.log X ^ (z.re - 2) := by
  classical
  obtain ⟨S, hS, hsmall⟩ := small_kernel hMV R hR
  obtain ⟨J, hJ, hmoment⟩ := log_moment_bound σ hσ
  let δ : ℝ := (1 - σ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδeq : -(1 - σ) / 2 = -δ := by dsimp [δ]; ring
  obtain ⟨H, hH, habsorb⟩ := tail_log_absorb R δ hR.le hδ
  obtain ⟨T, hT, hcrude⟩ := crude_D hMV R hR
  obtain ⟨G, hG, hgamma⟩ := inv_gamma_bound R
  refine ⟨M * (S * J + T * H + G * H), ?_⟩
  intro z hz b hb X hX
  have hM : 0 ≤ M := by simpa using hb 0
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hY : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hYX : Real.sqrt X ≤ X := by
    have hs := Real.sq_sqrt hX0.le
    have hy0 := Real.sqrt_nonneg X
    nlinarith
  let s : Finset ℕ := Icc 1 ⌊Real.sqrt X⌋₊
  let t : Finset ℕ := Icc 1 ⌊X⌋₊
  let u : Finset ℕ := t \ s
  let D : ℕ → ℂ := fun m => ∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, OmegaSD.dz z n
  let Q : ℂ := (X : ℂ) * (Real.log X : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹
  have hspos : ∀ m ∈ s, 1 ≤ m := fun m hm => (Finset.mem_Icc.mp hm).1
  have hssmall : ∀ m ∈ s, (m : ℝ) ^ 2 ≤ X := by
    intro m hm
    have hmf := (Finset.mem_Icc.mp hm).2
    have hmr : (m : ℝ) ≤ Real.sqrt X := (Nat.le_floor_iff (Real.sqrt_nonneg X)).mp hmf
    exact (Real.le_sqrt (by positivity) hX0.le).mp hmr
  have hst : s ⊆ t := by
    intro m hm
    have hmf := (Finset.mem_Icc.mp hm).2
    have hmr := (Nat.le_floor_iff (Real.sqrt_nonneg X)).mp hmf
    exact Finset.mem_Icc.mpr ⟨hspos m hm, Nat.le_floor (hmr.trans hYX)⟩
  have huprop : ∀ m ∈ u, 1 ≤ m ∧ Real.sqrt X < (m : ℝ) ∧ (m : ℝ) ≤ X := by
    intro m hm
    obtain ⟨hmt, hms⟩ := Finset.mem_sdiff.mp hm
    have hm1 := (Finset.mem_Icc.mp hmt).1
    have hmX := (Nat.le_floor_iff hX0.le).mp (Finset.mem_Icc.mp hmt).2
    have hmK : ⌊Real.sqrt X⌋₊ < m := by
      by_contra h
      exact hms (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)
    exact ⟨hm1, (Nat.floor_lt (Real.sqrt_nonneg X)).mp hmK, hmX⟩
  have hsmall_sum : ‖(∑ m ∈ s, b m * D m) - (∑ m ∈ s, b m / (m : ℂ)) * Q‖ ≤
      S * X * Real.log X ^ (z.re - 2) * (M * J) := by
    have he : (∑ m ∈ s, b m * D m) - (∑ m ∈ s, b m / (m : ℂ)) * Q =
        ∑ m ∈ s, b m * (D m - ((X / (m : ℝ) : ℝ) : ℂ) *
          (Real.log X : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [Q]
      push_cast
      ring
    rw [he]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ m ∈ s, ‖b m‖ * (S * (X / (m : ℝ)) * (1 + Real.log m) *
          Real.log X ^ (z.re - 2)) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hsmall z hz X hX m (hspos m hm) (hssmall m hm)) (norm_nonneg _)
      _ = S * X * Real.log X ^ (z.re - 2) *
          ∑ m ∈ s, ‖b m / (m : ℂ)‖ * (1 + Real.log m) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [norm_div, Complex.norm_natCast]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmoment b M hb s hspos) (by positivity)
  have hlarge_sum : ‖∑ m ∈ u, b m * D m‖ ≤ T * M * X * (H * Real.log X ^ (z.re - 2)) := by
    have htail := finite_tail_le b σ M hσ hb (Real.sqrt X) (Real.sqrt_pos.mpr hX0) u
      (fun m hm => ⟨(huprop m hm).1, (huprop m hm).2.1.le⟩)
    rw [sqrt_rpow_tail X σ hX0] at htail
    have htail' : ∑ m ∈ u, ‖b m / (m : ℂ)‖ ≤ M * X ^ (-δ) := by simpa only [hδeq] using htail
    have hD : ∀ m ∈ u, ‖D m‖ ≤ T * (X / (m : ℝ)) * (1 + Real.log X) ^ R := by
      intro m hm
      have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (huprop m hm).1
      have hm0 : 0 < (m : ℝ) := by linarith
      have ht1 : 1 ≤ X / (m : ℝ) := (le_div_iff₀ hm0).mpr (by simpa using (huprop m hm).2.2)
      have hlt0 : 0 ≤ Real.log (X / (m : ℝ)) := Real.log_nonneg ht1
      apply le_trans (hcrude z hz (X / (m : ℝ)) ht1)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ hR.le
      exact add_le_add (le_refl 1) (Real.log_le_log (by positivity) (div_le_self hX0.le hm1))
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ m ∈ u, ‖b m‖ * (T * (X / (m : ℝ)) * (1 + Real.log X) ^ R) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hD m hm) (norm_nonneg _)
      _ = T * X * (1 + Real.log X) ^ R * ∑ m ∈ u, ‖b m / (m : ℂ)‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [norm_div, Complex.norm_natCast]
        ring
      _ ≤ T * X * (1 + Real.log X) ^ R * (M * X ^ (-δ)) :=
        mul_le_mul_of_nonneg_left htail' (by positivity)
      _ = T * M * X * (X ^ (-δ) * (1 + Real.log X) ^ R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (habsorb z.re (by
        have := Complex.abs_re_le_norm z; have := neg_le_abs z.re; linarith) (by
        have := Complex.re_le_norm z; linarith) X hX).1 (by positivity)
  have hF1_sum : ‖((∑' m : ℕ, b m / (m : ℂ)) - ∑ m ∈ s, b m / (m : ℂ)) * Q‖ ≤
      M * X * G * (H * Real.log X ^ (z.re - 2)) := by
    have htail := F1_truncation b σ M hσ hb (Real.sqrt X) hY
    rw [sqrt_rpow_tail X σ hX0] at htail
    have htail' : ‖(∑' m : ℕ, b m / (m : ℂ)) - ∑ m ∈ s, b m / (m : ℂ)‖ ≤
        M * X ^ (-δ) := by simpa only [s, hδeq] using htail
    have hQ : ‖Q‖ ≤ X * Real.log X ^ (z.re - 1) * G := by
      dsimp [Q]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0,
        Complex.norm_cpow_eq_rpow_re_of_pos hL]
      simp only [Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left (hgamma z hz) (by positivity)
    rw [norm_mul]
    calc
      _ ≤ (M * X ^ (-δ)) * (X * Real.log X ^ (z.re - 1) * G) :=
        mul_le_mul htail' hQ (norm_nonneg _) (by positivity)
      _ = M * X * G * (X ^ (-δ) * Real.log X ^ (z.re - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (habsorb z.re (by
        have := Complex.abs_re_le_norm z; have := neg_le_abs z.re; linarith) (by
        have := Complex.re_le_norm z; linarith) X hX).2 (by positivity)
  rw [regroup_comm]
  change ‖(∑ m ∈ t, b m * D m) - (∑' m : ℕ, b m / (m : ℂ)) * Q‖ ≤ _
  have hsplit := Finset.sum_sdiff hst (f := fun m => b m * D m)
  have he : (∑ m ∈ t, b m * D m) - (∑' m : ℕ, b m / (m : ℂ)) * Q =
      ((∑ m ∈ s, b m * D m) - (∑ m ∈ s, b m / (m : ℂ)) * Q) +
      (∑ m ∈ u, b m * D m) -
      ((∑' m : ℕ, b m / (m : ℂ)) - ∑ m ∈ s, b m / (m : ℂ)) * Q := by
    dsimp [u]
    rw [← hsplit]
    ring
  rw [he]
  apply le_trans (norm_sub_le _ _)
  apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
  apply le_trans (add_le_add (add_le_add hsmall_sum hlarge_sum) hF1_sum)
  ring_nf
  exact le_rfl


end OmegaSDMean3
