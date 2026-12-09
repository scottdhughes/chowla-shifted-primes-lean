import OmMkParts1608
import MobPlan

/-! Local Lean prework: a proof of the DRAFT statement `OmPlan.OmMarkedTwist`, step (C4)
of node n27 (plan file OmModelPlan.lean, sha256 12bf376c...). NOT a gate submission: the statement is not frozen.

`main` proves (C4) from (C3) `OmPlan.OmTwistTransfer`, `SqPlan.VrClosed` (only its part (ii) is used),
(C4a) `OmPlan.SigBand` and `MobPlan.AmpBridge` (only its part (v) is used), in that order (the order of a later
`pg lean --uses`). Route, for fixed `c, κ, θ, A, K0` (all constants below are chosen before `x, y, T, X, w, r, ψ, z`):
* `A' = A + 2 + K0`; `C3` of (C3) at `(A', θ, Kb = 1)`; `x0` from (C3), `BB_mass` (PrimeBounds), `large_lengths_K`.
* `G_r(N) = G_r(1) k_r(N)`, `0 ≤ G_r(1) ≤ 1` (`gr_reduction`, VrClosed (ii)).
* `weighted_reindex`: the sum is `z^{K0} ∑_a ψ(a) U ∑_{h ∈ (lo/a, hi/a]} g_a(h)`, `a` over the `K0`-tuples of band
 primes (SigBand), `g_a` the summand of (C3) at `BB` = all primes of `(exp L^κ, exp L^θ]`, `D = 4`, `u1 = u_a`.
* (C3) at both end points `Y1 = lo/a ≥ y/a ≥ x^{1/6}` (`a ≤ exp(L^θ)^{K0}`) and `Y2 = hi/a`, `Y1 + Y2 ≤ 4y/a`.
* `ledger_tuples`: `|·| ≤ ∑_a U · C3 r (4y/a) L^{−A'} ≤ 4 C3 r y L^2 L^{−A'} (log L)^{K0} ≤ 4 C3 r y L^{−A}`
 (`U ≤ L^2`, `∑_a 1/a ≤ (∑_{BB} 1/p)^{K0} ≤ (log L)^{K0} ≤ L^{K0}`). Mob.VThree is not used. -/

namespace OmMarked1608

open Finset Classical Filter
open scoped Topology
set_option maxHeartbeats 1600000

/-- (C3) on an interval `(Y1, Y2]` (difference of two initial segments). -/
lemma transfer_interval (h3 : OmPlan.OmTwistTransfer) (hOT : OmModel.OmTwistBody)
    (A θ Kb : ℝ) (hA : 0 < A) (hθ : 0 < θ) (hθ1 : θ < 1) (hKb : 0 ≤ Kb) :
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ BB : Finset ℕ, (∀ p ∈ BB, p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ)) →
      (∑ p ∈ BB, (1 : ℝ)/(p : ℝ)) ≤ Kb * Real.log (Real.log x) →
      ∀ D : ℕ, D ∣ Cof2Plan.M0 1 2 → ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r → ψ.conductor ≠ 1 →
      ∀ u1 : ℕ → ℂ, (∀ m : ℕ, ‖u1 m‖ ≤ 1) → ∀ z : ℂ, ‖z‖ = 1 → ∀ w Y1 Y2 : ℝ,
      x^(1/6 : ℝ) ≤ Y1 → Y1 ≤ Y2 →
      ‖∑ h ∈ Ioc ⌊Y1⌋₊ ⌊Y2⌋₊, gO BB D w r ψ z u1 h‖ ≤
        C * (r : ℝ) * (Y1+Y2) * Real.log x^(-A) := by
  obtain ⟨C, x0, hC⟩ := h3 hOT A hA θ Kb hθ hθ1 hKb
  refine ⟨max C 0, max x0 1, le_max_right _ _, ?_⟩
  intro x hx BB hBB hmass D hD r ψ hr hψ u1 hu z hz w Y1 Y2 hY1 hY12
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have H1 := hC x hx0 BB hBB hmass D hD r ψ hr hψ u1 hu z hz w Y1 hY1
  have H2 := hC x hx0 BB hBB hmass D hD r ψ hr hψ u1 hu z hz w Y2 (hY1.trans hY12)
  have heq : ∑ h ∈ Ioc ⌊Y1⌋₊ ⌊Y2⌋₊, gO BB D w r ψ z u1 h =
      (∑ h ∈ Icc 1 ⌊Y2⌋₊, gO BB D w r ψ z u1 h) - ∑ h ∈ Icc 1 ⌊Y1⌋₊, gO BB D w r ψ z u1 h := by
    have hsub : Icc 1 ⌊Y1⌋₊ ⊆ Icc 1 ⌊Y2⌋₊ := Icc_subset_Icc_right (Nat.floor_mono hY12)
    have hsets : Icc 1 ⌊Y2⌋₊ \ Icc 1 ⌊Y1⌋₊ = Ioc ⌊Y1⌋₊ ⌊Y2⌋₊ := by
      ext h
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [← hsets]
    exact (eq_sub_iff_add_eq).mpr (sum_sdiff hsub)
  change ‖∑ h ∈ Icc 1 ⌊Y1⌋₊, gO BB D w r ψ z u1 h‖ ≤ _ at H1
  change ‖∑ h ∈ Icc 1 ⌊Y2⌋₊, gO BB D w r ψ z u1 h‖ ≤ _ at H2
  have hY10 : 0 ≤ Y1 := (Real.rpow_nonneg (by linarith : 0 ≤ x) _).trans hY1
  have hY20 : 0 ≤ Y2 := hY10.trans hY12
  have hLA : 0 ≤ Real.log x^(-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  rw [heq]
  calc _ ≤ ‖∑ h ∈ Icc 1 ⌊Y2⌋₊, gO BB D w r ψ z u1 h‖ + ‖∑ h ∈ Icc 1 ⌊Y1⌋₊, gO BB D w r ψ z u1 h‖ :=
        norm_sub_le _ _
    _ ≤ C*(r:ℝ)*Y2*Real.log x^(-A) + C*(r:ℝ)*Y1*Real.log x^(-A) := add_le_add H2 H1
    _ ≤ max C 0*(r:ℝ)*Y2*Real.log x^(-A) + max C 0*(r:ℝ)*Y1*Real.log x^(-A) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hY20) hLA
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hY10) hLA
    _ = _ := by ring

/-- The sizes for large `x`, depending on `κ, θ, K0` only. -/
lemma large_lengths_K (κ θ : ℝ) (K0 : ℕ) (hκ : 0 < κ) (hθ : θ < 1) :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ 1 ≤ Real.log x ∧ 12 ≤ x^(1/2 : ℝ) ∧
      8*Real.exp (Real.log x^θ) ^ K0 * x^(1/6 : ℝ) ≤ x^(1/2 : ℝ) ∧
      4 < Real.exp (Real.log x^κ) := by
  have hroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually
    (eventually_ge_atTop (12 : ℝ))
  have hprime := (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop)).eventually
    (eventually_gt_atTop (4 : ℝ))
  have hθsmall := Real.tendsto_log_atTop.eventually
    (SqMarked1434.linear_bound θ (1/(6*((K0 : ℝ)+1))) hθ (by positivity))
  have hL := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (6*Real.log 8)))
  filter_upwards [hroot, hprime, hθsmall, hL, eventually_gt_atTop (1 : ℝ)] with x hroot hprime hθsmall hL hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := (le_max_left _ _).trans hL
  have hL0 : 0 < Real.log x := by linarith
  refine ⟨hx, hL1, hroot, ?_, hprime⟩
  have hK : (K0 : ℝ) * Real.log x^θ ≤ Real.log x / 6 := by
    have hK1 : (0 : ℝ) < (K0 : ℝ) + 1 := by positivity
    have h1 : (K0 : ℝ) * Real.log x^θ ≤ (K0 : ℝ) * (1/(6*((K0 : ℝ)+1)) * Real.log x) :=
      mul_le_mul_of_nonneg_left hθsmall (Nat.cast_nonneg _)
    have h2 : (K0 : ℝ) * (1/(6*((K0 : ℝ)+1)) * Real.log x) ≤ Real.log x / 6 := by
      have heq : (K0 : ℝ) * (1/(6*((K0 : ℝ)+1)) * Real.log x) =
          ((K0 : ℝ)/((K0 : ℝ)+1)) * (Real.log x / 6) := by
        field_simp
      rw [heq]
      apply mul_le_of_le_one_left (by positivity)
      rw [div_le_one hK1]
      linarith
    linarith
  have he : Real.log 8 + (K0 : ℝ) * Real.log x^θ + Real.log x/6 ≤ Real.log x/2 := by
    have := (le_max_right _ _).trans hL
    linarith
  have hExp := Real.exp_le_exp.mpr he
  have h6 : Real.exp (Real.log x/6) = x^(1/6 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  have h2 : Real.exp (Real.log x/2) = x^(1/2 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  rw [← Real.exp_nat_mul]
  simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8), h6, h2] using hExp

/-- The two end points `Y1 = (⌊y⌋ + 2)/a`, `Y2 = (⌊2y⌋ + 2)/a` for `a ≤ E`. -/
lemma endpoint_lengths_K (x y E : ℝ) (a : ℕ) (hx : 0 < x) (ha : 0 < a)
    (hy : x^(1/2 : ℝ)/2 ≤ y) (h12 : 12 ≤ x^(1/2 : ℝ))
    (hsize : 8*E*x^(1/6 : ℝ) ≤ x^(1/2 : ℝ)) (haSize : (a : ℝ) ≤ E) :
    x^(1/6 : ℝ) ≤ ((((⌊y⌋₊ : ℕ) : ℤ)+2).toNat : ℝ)/(a : ℝ) ∧
      ((((⌊y⌋₊ : ℕ) : ℤ)+2).toNat : ℝ) + ((((⌊2*y⌋₊ : ℕ) : ℤ)+2).toNat : ℝ) ≤ 4*y := by
  have hy6 : 6 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hloCast : ((((⌊y⌋₊ : ℕ) : ℤ)+2).toNat : ℝ) = (⌊y⌋₊ : ℝ) + 2 := by
    have h : ((((⌊y⌋₊ : ℕ) : ℤ)+2).toNat : ℤ) = (⌊y⌋₊ : ℤ) + 2 := Int.toNat_of_nonneg (by positivity)
    exact_mod_cast h
  have hhiCast : ((((⌊2*y⌋₊ : ℕ) : ℤ)+2).toNat : ℝ) = (⌊2*y⌋₊ : ℝ) + 2 := by
    have h : ((((⌊2*y⌋₊ : ℕ) : ℤ)+2).toNat : ℤ) = (⌊2*y⌋₊ : ℤ) + 2 := Int.toNat_of_nonneg (by positivity)
    exact_mod_cast h
  have hfloor : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
  refine ⟨?_, ?_⟩
  · have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    rw [le_div_iff₀ ha0, hloCast]
    have hx6 : 0 ≤ x^(1/6 : ℝ) := Real.rpow_nonneg hx.le _
    have h1 : x^(1/6 : ℝ) * (a : ℝ) ≤ x^(1/6 : ℝ) * E := mul_le_mul_of_nonneg_left haSize hx6
    have h2 : x^(1/6 : ℝ) * E ≤ y / 4 := by nlinarith
    linarith
  · rw [hloCast, hhiCast]
    have hfl1 := Nat.floor_le hy0.le
    have hfl2 := Nat.floor_le (by linarith : 0 ≤ 2*y)
    linarith

/-- The sum over the tuples: `∑_a 1/a ≤ M^K`, `M ≤ L`, `U ≤ L^2`, each term `≤ 4 C r y L^{−(A+2+K)} U / a`. -/
lemma ledger_tuples {ι : Type*} [Fintype ι] (av : ι → ℕ) (L A C r y U M : ℝ) (K : ℕ) (t : ι → ℂ)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hr : 0 ≤ r) (hy : 0 ≤ y) (hU : 0 ≤ U)
    (hM0 : 0 ≤ M) (hML : M ≤ L)
    (hmass : ∑ a, (1 : ℝ)/(av a : ℝ) ≤ M ^ K)
    (hUbound : U ≤ L^(2 : ℝ))
    (ht : ∀ a, ‖t a‖ ≤ (4*C*r*y*L^(-(A+2+(K : ℝ)))*U)/(av a : ℝ)) :
    ‖∑ a, t a‖ ≤ 4*C*r*y*L^(-A) := by
  have hL0 : 0 < L := by linarith
  have hcoef : 0 ≤ 4*C*r*y*L^(-(A+2+(K : ℝ))) := by positivity
  have hcoefU : 0 ≤ 4*C*r*y*L^(-(A+2+(K : ℝ)))*U := mul_nonneg hcoef hU
  have hMK : M ^ K ≤ L ^ (K : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ hM0 hML K
  calc ‖∑ a, t a‖ ≤ ∑ a, ‖t a‖ := norm_sum_le _ _
    _ ≤ ∑ a, (4*C*r*y*L^(-(A+2+(K : ℝ)))*U)/(av a : ℝ) := sum_le_sum (fun a _ => ht a)
    _ = (4*C*r*y*L^(-(A+2+(K : ℝ)))*U) * ∑ a, (1 : ℝ)/(av a : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ (4*C*r*y*L^(-(A+2+(K : ℝ)))*U) * L ^ (K : ℝ) :=
      mul_le_mul_of_nonneg_left (hmass.trans hMK) hcoefU
    _ ≤ (4*C*r*y*L^(-(A+2+(K : ℝ)))*L^(2 : ℝ)) * L ^ (K : ℝ) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUbound hcoef) (by positivity)
    _ = 4*C*r*y*L^(-A) := by
      have hpow : L^(-(A+2+(K : ℝ))) * L^(2 : ℝ) * L^(K : ℝ) = L^(-A) := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
        congr 1
        ring
      calc _ = (4*C*r*y) * (L^(-(A+2+(K : ℝ))) * L^(2 : ℝ) * L^(K : ℝ)) := by ring
        _ = _ := by rw [hpow]

/-- (C4) `OmPlan.OmMarkedTwist`, from (C3) `OmPlan.OmTwistTransfer`, `SqPlan.VrClosed` (part (ii)),
(C4a) `OmPlan.SigBand` and `MobPlan.AmpBridge` (part (v)). -/
theorem main (h3 : OmPlan.OmTwistTransfer) (hVr : SqPlan.VrClosed) (hSig : OmPlan.SigBand)
    (hAB : MobPlan.AmpBridge) : OmPlan.OmMarkedTwist := by
  intro hPB hOT c κ θ A K0 hc hκ hκθ hθκ hA hK0
  have hθ0 : 0 < θ := hκ.trans hκθ
  have hθ1 : θ < 1 := by linarith
  have hA' : 0 < A + 2 + (K0 : ℝ) := by positivity
  obtain ⟨Ct, Xt, hCt, hT⟩ := transfer_interval h3 hOT (A + 2 + (K0 : ℝ)) θ 1 hA' hθ0 hθ1 zero_le_one
  obtain ⟨XM, hM⟩ := eventually_atTop.mp (SqMarked1434.BB_mass hPB κ θ hθ0 hθ1)
  obtain ⟨XL, hL⟩ := eventually_atTop.mp (large_lengths_K κ θ K0 hκ hθ1)
  refine ⟨4*Ct, max Xt (max XM XL), ?_⟩
  intro x hx y hy hyx T X hTcard hX w r ψ hr hPfr hψ z hz
  have hxT : Xt ≤ x := (le_max_left _ _).trans hx
  have hxM : XM ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxL : XL ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hx1, hL1, hmass⟩ := hM x hxM
  obtain ⟨_, _, h12, hsiz, hprime⟩ := hL x hxL
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hy0 : 0 < y := by
    have hh : 0 < x^(1/2 : ℝ)/2 := by positivity
    exact hh.trans_le hy
  -- band facts: AmpBridge (v)
  obtain ⟨hbp, -, -, hTv⟩ := hAB.2.2.2.2 x κ θ c hx1 hκ (by linarith)
  obtain ⟨hK, hdisj, hsubT⟩ := (hTv T).2 X hX
  have hKK : X.K = K0 := hK.trans hTcard
  let S := SqMarked1434.BB x κ θ
  have hSp : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x^θ) := by
    intro p hp
    have hh := (SqMarked1434.BB_mem x κ θ p).mp hp
    exact ⟨hh.1, hh.2.2⟩
  have hS4 : ∀ p ∈ S, (4 : ℝ) ≤ p := by
    intro p hp
    have hh := (SqMarked1434.BB_mem x κ θ p).mp hp
    linarith [hh.2.1]
  have hS3 : ∀ p ∈ S, (3 : ℝ) ≤ p := fun p hp => by have := hS4 p hp; linarith
  have hnoD : ∀ p ∈ S, p.Prime → ¬ p ∣ 4 := by
    intro p hp _ hd
    have hp4 : p ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have hp4' : (p : ℝ) ≤ 4 := by exact_mod_cast hp4
    have hh := (SqMarked1434.BB_mem x κ θ p).mp hp
    linarith [hh.2.1]
  have hbands := SqMarked1434.all_bands_BB x κ θ c hx1 hc
  have hP : ∀ (i : Fin X.K), ∀ p ∈ Dirty.P X i, p.Prime ∧ p ∈ S ∧ Nat.Coprime p 4 := by
    intro i p hp
    have h1 := hbp T p (hsubT i hp)
    have hpS : p ∈ S := (SqMarked1434.BB_mem x κ θ p).mpr h1
    exact ⟨h1.1, hpS, (Nat.Prime.coprime_iff_not_dvd h1.1).mpr (hnoD p hpS h1.1)⟩
  have hlogL0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL1
  have hlogL : Real.log (Real.log x) ≤ Real.log x := Real.log_le_self hL0.le
  have hmassP : ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}, (1 : ℝ) / (TypeI.av a : ℝ) ≤
      Real.log (Real.log x) ^ K0 := by
    calc _ ≤ Real.log (Real.log x) ^ X.K := mass_tuples X S _ (fun i p hp => (hP i p hp).2.1) hmass
      _ = Real.log (Real.log x) ^ K0 := by rw [hKK]
  have hU1 : 1 ≤ SqMarked1434.U S := SqMarked1434.U_one_le S hS3
  have hU0 : 0 ≤ SqMarked1434.U S := zero_le_one.trans hU1
  have hUbound : SqMarked1434.U S ≤ Real.log x^(2 : ℝ) := SqMarked1434.U_bound S (Real.log x) hL0 hS4 hmass
  let lo := (((⌊y⌋₊ : ℕ) : ℤ)+2).toNat
  let hi := (((⌊2*y⌋₊ : ℕ) : ℤ)+2).toNat
  have hab : ⌊y⌋₊ ≤ ⌊2*y⌋₊ := Nat.floor_mono (by linarith)
  have hlohi : lo ≤ hi := Int.toNat_le_toNat (by omega)
  have hN : ∀ n ∈ (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun (n : ℕ) => Nat.Coprime n (Cof2Plan.M0 1 2)),
      1 ≤ ((n : ℤ)+2).toNat := by
    intro n _
    omega
  have hGr := SqMarked1434.gr_reduction hVr 2 w r
    ((Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun (n : ℕ) => Nat.Coprime n (Cof2Plan.M0 1 2)))
    (fun (n : ℕ) => ((n : ℤ)+2).toNat)
    (fun (n : ℕ) => TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
      (((n : ℤ)+2).toNat) * ψ (((n : ℤ)+2).toNat)) hN
  apply hGr.trans
  rw [weighted_reindex hSig x κ θ c T X hdisj ⌊y⌋₊ ⌊2*y⌋₊ hab S w r ψ z hbands hS3 hnoD hP]
  rw [norm_mul, norm_pow, hz, one_pow, one_mul]
  have hcond : ψ.conductor ≠ 1 := by
    change ψ.conductor = r at hψ
    rw [hψ]
    omega
  apply ledger_tuples (fun a => TypeI.av a) (Real.log x) A Ct (r : ℝ) y (SqMarked1434.U S)
    (Real.log (Real.log x)) K0 _ hL1 hCt (Nat.cast_nonneg _) hy0.le hU0 hlogL0 hlogL hmassP hUbound
  intro a
  obtain ⟨hav0, _, _⟩ := av_facts X S hP a
  have ha0 : (0 : ℝ) < (TypeI.av a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hav0
  have haSize : (TypeI.av a : ℝ) ≤ Real.exp (Real.log x^θ) ^ K0 := by
    rw [← hKK]
    exact av_le X _ (fun i p hp => (hSp p (hP i p hp).2.1).2) a
  have hLen := endpoint_lengths_K x y (Real.exp (Real.log x^θ) ^ K0) (TypeI.av a) hx0
    (Nat.pos_of_ne_zero hav0) hy h12 (by simpa only [mul_assoc] using hsiz) haSize
  have hYle : (lo : ℝ)/(TypeI.av a : ℝ) ≤ (hi : ℝ)/(TypeI.av a : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlohi) ha0.le
  have hZ := hT x hxT S hSp (by simpa only [one_mul] using hmass) 4 (dvd_of_eq M0_four.symm) r ψ
    (by omega) hcond (SqMarked1434.u (MobPlan.bands x κ θ c) T S 2 w r (TypeI.av a))
    (SqMarked1434.u_bound (MobPlan.bands x κ θ c) T S 2 w r (TypeI.av a) hS3) z hz w
    ((lo : ℝ)/(TypeI.av a : ℝ)) ((hi : ℝ)/(TypeI.av a : ℝ)) hLen.1 hYle
  simp only [Nat.floor_div_eq_div] at hZ
  have hYsum : (lo : ℝ)/(TypeI.av a : ℝ) + (hi : ℝ)/(TypeI.av a : ℝ) ≤ 4*y/(TypeI.av a : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hLen.2 ha0.le
  have hψa : ‖ψ (TypeI.av a)‖ ≤ 1 := ψ.norm_le_one _
  have hscale0 : 0 ≤ Ct*(r : ℝ)*Real.log x^(-(A + 2 + (K0 : ℝ))) := by positivity
  calc
    _ ≤ (SqMarked1434.U S * ‖∑ h ∈ Ioc (lo / TypeI.av a) (hi / TypeI.av a),
        gO S 4 w r ψ z (SqMarked1434.u (MobPlan.bands x κ θ c) T S 2 w r (TypeI.av a)) h‖) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hU0]
      exact mul_le_of_le_one_left (by positivity) hψa
    _ ≤ SqMarked1434.U S * (Ct*(r : ℝ)*((lo : ℝ)/(TypeI.av a : ℝ)+(hi : ℝ)/(TypeI.av a : ℝ))*
        Real.log x^(-(A + 2 + (K0 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hZ hU0
    _ ≤ SqMarked1434.U S * (Ct*(r : ℝ)*(4*y/(TypeI.av a : ℝ))*Real.log x^(-(A + 2 + (K0 : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ hU0
      have := mul_le_mul_of_nonneg_left hYsum hscale0
      nlinarith only [this]
    _ = (4*Ct*(r : ℝ)*y*Real.log x^(-(A + 2 + (K0 : ℝ)))*SqMarked1434.U S)/(TypeI.av a : ℝ) := by
      ring

end OmMarked1608
