import MarkedProbe1023
import LocalCheck6
import TruncDivBoundPf1211
import TruncTauLePowPf1211
import TruncDiv2Pf1211
import WeightedPlan

/-!
# `WPlan.MarkedTermW` (step (4) of WMob)

Generalises `MarkedProbe1023.main` (the marked term of Mobius, from `Cof.CofBody`) to `Trunc.Body1`,
`|ξ p| ≤ C` at every natural `p` and `|γ h| ≤ d_C(h)` for `h ≥ 1`. Fresh namespace `WMarked1249`; the helpers of
`MarkedProbe1023` that do not mention `ξ, γ` are imported unchanged.

The old proof bounds the endpoint error (the sum over the symmetric difference of `(A, B]` and `(A, 2A]`) with a
global pointwise bound `hpoint` for every integer `N`. That bound is false for the weighted coefficients (graph
nodes n56: `γ 0` is unrestricted; n57: a bound scaled by `C^K` alone fails at positive arguments). Here the
pointwise bound is used only for `A < N ≤ 2A + D` (`norm_interval_error_loc`), where `fa N − ν ≥ 1` once
`x^{1/3} ≥ |ν|`, and it carries divisor growth: `d_C(m) ≤ A_C m^{1/12}` (`TruncPlan.DivBound`, proved without
hypotheses by `TruncDivBoundPf1211.divBound TruncTauLePowPf1211.tauLePow TruncDiv2Pf1211.div2`). With at most
`x^{1/6}` tuples and `m ≤ Q x` the error is `≪ x^{1/4} ≤ A L^{-Asv}` for large `x`.
-/

namespace WMarked1249

open Finset MobPlan MarkedProbe1023

/-- `av a` is a product of `X.K` primes, so it has at most `X.K` prime factors. -/
lemma card_primeFactors_av_le (X : Dirty.Data) (a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) :
    (TypeI.av a).primeFactors.card ≤ X.K := by
  classical
  have hsub : (TypeI.av a).primeFactors ⊆ Finset.univ.image (fun i => (a i).1) := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hdvd : p ∣ ∏ i, (a i).1 := hp'.2.1
    obtain ⟨i, _, hi⟩ := (hp'.1.prime.dvd_finsetProd_iff (fun i => (a i).1)).mp hdvd
    have hmem : (a i).1 ∈ (X.band i).filter Nat.Prime := (a i).2
    have hq : (a i).1.Prime := (Finset.mem_filter.mp hmem).2
    have heq : p = (a i).1 := (Nat.prime_dvd_prime_iff_eq hp'.1 hq).mp hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩
  calc _ ≤ (Finset.univ.image (fun i => (a i).1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin X.K)).card := Finset.card_image_le
    _ = X.K := by simp

/-- `|sig ξ (av a)| ≤ C^K` when `|ξ| ≤ C`, `C ≥ 1`. -/
lemma sig_av_norm_le (X : Dirty.Data) (ξ : ℕ → ℂ) (C : ℝ) (hC : 1 ≤ C) (hξ : ∀ p, ‖ξ p‖ ≤ C)
    (a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) :
    ‖EngineEnd.sig ξ (TypeI.av a)‖ ≤ C ^ X.K := by
  unfold EngineEnd.sig
  rw [norm_prod]
  calc ∏ p ∈ (TypeI.av a).primeFactors, ‖ξ p‖ ≤ ∏ _p ∈ (TypeI.av a).primeFactors, C :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)
    _ = C ^ (TypeI.av a).primeFactors.card := Finset.prod_const C
    _ ≤ C ^ X.K := pow_le_pow_right₀ hC (card_primeFactors_av_le X a)

/-- The pointwise bound at a POSITIVE argument `m ≥ 1`: every `m / av a` that occurs is `≥ 1`, so only the
hypothesis on `γ` at positive integers is used, with divisor growth `d_C(n) ≤ Ad n^ε`. -/
lemma fb_norm_le_pos (X : Dirty.Data) (ξ γ : ℕ → ℂ) (C : ℕ) (hC : 1 ≤ C)
    (hξ : ∀ p, ‖ξ p‖ ≤ (C : ℝ)) (hγ : ∀ h : ℕ, 0 < h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ))
    (Ad ε : ℝ) (hAd : 0 ≤ Ad) (hε : 0 ≤ ε)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (TypeI.tau C n : ℝ) ≤ Ad * (n : ℝ) ^ ε)
    (m : ℕ) (hm : 1 ≤ m) :
    ‖TypeI.Fb X (EngineEnd.sig ξ) γ m‖ ≤
      (Fintype.card ((i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) : ℝ) *
        ((C : ℝ) ^ X.K * (Ad * (m : ℝ) ^ ε)) := by
  classical
  unfold TypeI.Fb
  calc
    _ ≤ ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i},
        ‖if TypeI.av a ∣ m then EngineEnd.sig ξ (TypeI.av a) * γ (m / TypeI.av a) else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i},
        ((C : ℝ) ^ X.K * (Ad * (m : ℝ) ^ ε)) := by
      apply sum_le_sum
      intro a _
      split_ifs with hdvd
      · rw [norm_mul]
        have hav : 0 < TypeI.av a := by
          rcases Nat.eq_zero_or_pos (TypeI.av a) with h | h
          · rw [h, zero_dvd_iff] at hdvd
            omega
          · exact h
        have hq : 0 < m / TypeI.av a := Nat.div_pos (Nat.le_of_dvd hm hdvd) hav
        have hγq : ‖γ (m / TypeI.av a)‖ ≤ Ad * (m : ℝ) ^ ε := by
          calc ‖γ (m / TypeI.av a)‖ ≤ (TypeI.tau C (m / TypeI.av a) : ℝ) := hγ _ hq
            _ ≤ Ad * ((m / TypeI.av a : ℕ) : ℝ) ^ ε := hdiv _ hq
            _ ≤ Ad * (m : ℝ) ^ ε := by
              apply mul_le_mul_of_nonneg_left _ hAd
              apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hε
              exact_mod_cast Nat.div_le_self m (TypeI.av a)
        exact mul_le_mul (sig_av_norm_le X ξ (C : ℝ) (by exact_mod_cast hC) hξ a) hγq
          (norm_nonneg _) (by positivity)
      · rw [norm_zero]
        positivity
    _ = _ := by simp

/-- `norm_interval_error` of `MarkedProbe1023` with the pointwise bound required only on `A < n ≤ max B V`
(the symmetric difference of `(A, B]` and `(A, V]` lies there). -/
lemma norm_interval_error_loc (A B V : ℤ) (D : ℕ) (f : ℤ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ n : ℤ, A < n → n ≤ max B V → ‖f n‖ ≤ M)
    (hBV : B ≤ V + D) (hVB : V ≤ B + D) :
    ‖∑ n ∈ Ioc A B, f n - ∑ n ∈ Ioc A V, f n‖ ≤ 2 * (D : ℝ) * M := by
  classical
  have hcard (b v : ℤ) (h : b ≤ v + D) : ((Ioc A b \ Ioc A v).card : ℝ) ≤ D := by
    have hs : Ioc A b \ Ioc A v ⊆ Ioc v (v + D) := by
      intro n hn
      simp only [mem_sdiff, mem_Ioc] at hn ⊢
      omega
    have hh := card_le_card hs
    rw [Int.card_Ioc] at hh
    have hh' : (Ioc A b \ Ioc A v).card ≤ D := by simpa using hh
    exact_mod_cast hh'
  have herr : (∑ n ∈ Ioc A B, f n) - ∑ n ∈ Ioc A V, f n =
      (∑ n ∈ Ioc A B \ Ioc A V, f n) - ∑ n ∈ Ioc A V \ Ioc A B, f n := by
    have h1 := sum_inter_add_sum_sdiff (Ioc A B) (Ioc A V) f
    have h2 := sum_inter_add_sum_sdiff (Ioc A V) (Ioc A B) f
    rw [inter_comm (Ioc A V) (Ioc A B)] at h2
    linear_combination -h1 + h2
  have hbound (s : Finset ℤ) (hs : ∀ n ∈ s, ‖f n‖ ≤ M) : ‖∑ n ∈ s, f n‖ ≤ (s.card : ℝ) * M := by
    calc
      _ ≤ ∑ n ∈ s, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ s, M := sum_le_sum (fun n hn => hs n hn)
      _ = _ := by simp
  have hST : ∀ n ∈ Ioc A B \ Ioc A V, ‖f n‖ ≤ M := by
    intro n hn
    simp only [mem_sdiff, mem_Ioc] at hn
    exact hf n hn.1.1 (le_trans hn.1.2 (le_max_left _ _))
  have hTS : ∀ n ∈ Ioc A V \ Ioc A B, ‖f n‖ ≤ M := by
    intro n hn
    simp only [mem_sdiff, mem_Ioc] at hn
    exact hf n hn.1.1 (le_trans hn.1.2 (le_max_right _ _))
  rw [herr]
  calc
    _ ≤ ‖∑ n ∈ Ioc A B \ Ioc A V, f n‖ + ‖∑ n ∈ Ioc A V \ Ioc A B, f n‖ := norm_sub_le _ _
    _ ≤ ((Ioc A B \ Ioc A V).card : ℝ) * M + ((Ioc A V \ Ioc A B).card : ℝ) * M :=
      add_le_add (hbound _ hST) (hbound _ hTS)
    _ ≤ (D : ℝ) * M + (D : ℝ) * M :=
      add_le_add (mul_le_mul_of_nonneg_right (hcard B V hBV) hM)
        (mul_le_mul_of_nonneg_right (hcard V B hVB) hM)
    _ = _ := by ring

open Filter in
/-- For every real constant: `Cst e^{L/4} ≤ e^{L/3} L^{-Asv}` for large `L`. -/
lemma eventual_exp_quarter (Asv Cst : ℝ) :
    ∀ᶠ L : ℝ in atTop, Cst * Real.exp (L / 4) ≤ Real.exp (L / 3) * L ^ (-Asv) := by
  have hh := ((isLittleO_exp_mul_rpow_of_lt Asv (by norm_num : (1/4 : ℝ) < 1/3)).const_mul_left
    Cst).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hh] with L hL hbound
  have hb : Cst * (Real.exp (L / 4) * L ^ Asv) ≤ Real.exp (L / 3) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.exp_pos _),
      one_div_mul_eq_div] using hbound
  have hm := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hL.le (-Asv))
  have he : L ^ Asv * L ^ (-Asv) = 1 := by rw [← Real.rpow_add hL]; simp
  calc
    _ = (Cst * (Real.exp (L / 4) * L ^ Asv)) * L ^ (-Asv) := by
      rw [mul_assoc Cst, mul_assoc (Real.exp _), he, mul_one]
    _ ≤ _ := hm

open Filter in
/-- The eventual facts in `x` used for the endpoint error. -/
lemma eventual_endpoint {θ Asv : ℝ} (hθ : θ < 1) (K : ℕ) (Cst V : ℝ) :
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      1 ≤ x ∧ V ≤ x ^ (1 / 3 : ℝ) ∧
      ((⌊Real.exp (Real.log x ^ θ)⌋₊ + 1 : ℕ) : ℝ) ^ K ≤ Real.exp (Real.log x / 6) ∧
      Cst * Real.exp (Real.log x / 4) ≤ Real.exp (Real.log x / 3) * Real.log x ^ (-Asv) := by
  apply Filter.Eventually.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop V,
    Real.tendsto_log_atTop.eventually (eventual_tuple_small hθ K),
    Real.tendsto_log_atTop.eventually (eventual_exp_quarter Asv Cst)] with x h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The marked term from `Trunc.Body1` (step (4) of the top-level audit's route). No hypothesis beyond the frozen
statement: the bounded-`g` pin and the divisor bound are discharged by unchanged pack proofs. -/
theorem main : WPlan.MarkedTermW := by
  intro hbody C c κ θ θ' β Asv fa hC hc hκ hθ hθθ' hbudget hβ hs hfa
  have hθ' : 0 < θ' := hθ.trans hθθ'
  have hθ1 : θ < 1 := by linarith
  have hq : 0 < 1 - κ := by linarith
  obtain ⟨K, hK, F0, hbodyK⟩ := hbody C c κ θ' Asv fa hC hc hκ hθ' hbudget hs hfa
  refine ⟨K, hK, ?_⟩
  intro ν D hν
  let F : ℝ := max F0 0
  obtain ⟨K1, y0, hbound⟩ := hbodyK F (le_max_left _ _) (-ν) (neg_ne_zero.mpr hν)
  obtain ⟨x0, hx0⟩ := uniform_bounds hκ hθ' hθθ' hθ1 hq hβ hs.le
    (show 0 ≤ F from le_max_right _ _) K D y0
  obtain ⟨Ad, hAd, hdiv⟩ := TruncDivBoundPf1211.divBound TruncTauLePowPf1211.tauLePow
    TruncDiv2Pf1211.div2 C hC (1 / 12 : ℝ) (by norm_num)
  let Q : ℝ := 3 * (fa : ℝ) * (D : ℝ) + |(ν : ℝ)| + 1
  have hQ : 0 ≤ Q := by positivity
  let Cst : ℝ := 2 * (D : ℝ) * ((C : ℝ) ^ K * (Ad * Q ^ (1 / 12 : ℝ)))
  obtain ⟨x1, hx1⟩ := eventual_endpoint (Asv := Asv) hθ1 K Cst |(ν : ℝ)|
  refine ⟨max K1 0 * (3 : ℝ) ^ Asv + 1, max x0 x1, ?_⟩
  intro x hx A B hAlo hAhi hBhi hBlo T X hTK hTX ξ γ g hξ hγ hg hgp
  obtain ⟨hx1', hxscale⟩ := hx0 x (le_trans (le_max_left _ _) hx)
  obtain ⟨hxge1, hνx, htuple, hquarter⟩ := hx1 x (le_trans (le_max_right _ _) hx)
  obtain ⟨hA, hy0, hloglo, hflat, hupp, hcut, _hboundary, hneg⟩ :=
    hxscale (A : ℝ) hAlo hAhi
  have hx0' : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx1'
  have hAz : 0 ≤ A := by exact_mod_cast hA.le
  have hlogA : 0 < Real.log (A : ℝ) := by linarith
  have hcard : X.K = K := (tdata_card hTX).trans hTK
  obtain ⟨hband, hspace, hflatX, huppX⟩ := band_transfer hL.le hc hTX hflat hupp
  have hmob := mobtype_of_cutoff LocalAll.pinMobTypeMultD hg hcut hgp
  have hbodyb := hbound (A : ℝ) hy0 X hcard ξ γ g g hband hspace hflatX huppX hξ hγ hmob
  let f : ℤ → ℂ := fun N => Mob.atInt g N *
    TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * N - ν).toNat)
  -- the main block `(A, 2A]`, from `Trunc.Body1` at the scale `A`
  have hbase : ‖∑ N ∈ Ioc A (2 * A), f N‖ ≤
      (max K1 0 * (3 : ℝ) ^ Asv) * (A : ℝ) * Real.log x ^ (-Asv) := by
    calc
      _ ≤ K1 * (A : ℝ) * Real.log (A : ℝ) ^ (-Asv) := by
        dsimp only [f]
        rw [exact_dyadic_sum A hAz fa ν X ξ γ g]
        exact hbodyb
      _ ≤ max K1 0 * (A : ℝ) * Real.log (A : ℝ) ^ (-Asv) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA.le)
          (Real.rpow_nonneg hlogA.le _)
      _ ≤ max K1 0 * (A : ℝ) * ((3 : ℝ) ^ Asv * Real.log x ^ (-Asv)) :=
        mul_le_mul_of_nonneg_left hneg (mul_nonneg (le_max_right _ _) hA.le)
      _ = _ := by ring
  -- the localised pointwise bound on `A < N ≤ 2A + D`
  let M : ℝ := ((⌊Real.exp (Real.log x ^ θ)⌋₊ + 1 : ℕ) : ℝ) ^ K *
    ((C : ℝ) ^ K * (Ad * (Q * x) ^ (1 / 12 : ℝ)))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hνA : |(ν : ℝ)| ≤ (A : ℝ) := hνx.trans hAlo
  have hpoint : ∀ N : ℤ, A < N → N ≤ max B (2 * A) → ‖f N‖ ≤ M := by
    intro N hAN hNB
    have hNle : N ≤ 2 * A + D := le_trans hNB (max_le hBhi (by omega))
    have hνA' : |ν| ≤ A := by exact_mod_cast hνA
    have hνle : ν ≤ |ν| := le_abs_self ν
    have hνge : -|ν| ≤ ν := neg_abs_le ν
    have hfaN : N ≤ (fa : ℤ) * N := by
      have h1 : (1 : ℤ) ≤ (fa : ℤ) := by exact_mod_cast hfa
      nlinarith
    have hpos : 1 ≤ (fa : ℤ) * N - ν := by omega
    set m : ℕ := ((fa : ℤ) * N - ν).toNat with hm_def
    have hmz : (m : ℤ) = (fa : ℤ) * N - ν := Int.toNat_of_nonneg (by omega)
    have hm1 : 1 ≤ m := by omega
    -- `m ≤ Q x`
    have hmQ : (m : ℝ) ≤ Q * x := by
      have hmR : (m : ℝ) = (fa : ℝ) * (N : ℝ) - (ν : ℝ) := by exact_mod_cast hmz
      have hNR : (N : ℝ) ≤ 2 * (A : ℝ) + (D : ℝ) := by exact_mod_cast hNle
      have hfaR : (0 : ℝ) ≤ (fa : ℝ) := Nat.cast_nonneg _
      have hDR : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
      have hνR : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
      have h2 : (fa : ℝ) * (N : ℝ) ≤ (fa : ℝ) * (2 * (D : ℝ) * x + (D : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hfaR
      have h3 : (fa : ℝ) * (D : ℝ) ≤ (fa : ℝ) * (D : ℝ) * x := le_mul_of_one_le_right (by positivity) hxge1
      have h4 : |(ν : ℝ)| ≤ |(ν : ℝ)| * x := le_mul_of_one_le_right (abs_nonneg _) hxge1
      dsimp only [Q]
      nlinarith
    have hNpos : 0 < N := by
      have : (0 : ℝ) < (A : ℝ) := hA
      have hA0 : 0 < A := by exact_mod_cast this
      omega
    dsimp only [f]
    rw [norm_mul]
    have hFb := fb_norm_le_pos X ξ γ C hC hξ hγ Ad (1 / 12 : ℝ) hAd.le (by norm_num) hdiv m hm1
    have ht := tuple_card_bound X (Real.exp (Real.log x ^ θ)) (band_prime_upper hL.le hc hTX)
    conv at ht => rhs; rw [hcard]
    have ht' : (Fintype.card ((i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) : ℝ) ≤
        ((⌊Real.exp (Real.log x ^ θ)⌋₊ + 1 : ℕ) : ℝ) ^ K := by exact_mod_cast ht
    have hmε : (m : ℝ) ^ (1 / 12 : ℝ) ≤ (Q * x) ^ (1 / 12 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hmQ (by norm_num)
    calc
      _ ≤ 1 * ‖TypeI.Fb X (EngineEnd.sig ξ) γ m‖ :=
        mul_le_mul_of_nonneg_right (atInt_norm_le g hg N) (norm_nonneg _)
      _ ≤ (Fintype.card ((i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) : ℝ) *
            ((C : ℝ) ^ X.K * (Ad * (m : ℝ) ^ (1 / 12 : ℝ))) := by rw [one_mul]; exact hFb
      _ ≤ ((⌊Real.exp (Real.log x ^ θ)⌋₊ + 1 : ℕ) : ℝ) ^ K *
            ((C : ℝ) ^ K * (Ad * (Q * x) ^ (1 / 12 : ℝ))) := by
        have hCK : (C : ℝ) ^ X.K = (C : ℝ) ^ K := by rw [hcard]
        rw [hCK]
        apply mul_le_mul ht' _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hmε hAd.le
  have herr := norm_interval_error_loc A B (2 * A) D f M hM hpoint hBhi hBlo
  -- `2 D M ≤ A L^{-Asv}`
  have hxq : (Q * x) ^ (1 / 12 : ℝ) = Q ^ (1 / 12 : ℝ) * Real.exp (Real.log x / 12) := by
    rw [Real.mul_rpow hQ hx0'.le, Real.rpow_def_of_pos hx0']
    congr 2
    ring
  have hx3 : Real.exp (Real.log x / 3) = x ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0']
    congr 1
    ring
  have hexp : Real.exp (Real.log x / 6) * Real.exp (Real.log x / 12) = Real.exp (Real.log x / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2DM : 2 * (D : ℝ) * M ≤ (A : ℝ) * Real.log x ^ (-Asv) := by
    have hstep : 2 * (D : ℝ) * M ≤ 2 * (D : ℝ) * (Real.exp (Real.log x / 6) *
        ((C : ℝ) ^ K * (Ad * (Q ^ (1 / 12 : ℝ) * Real.exp (Real.log x / 12))))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [M]
      rw [hxq]
      exact mul_le_mul_of_nonneg_right htuple (by positivity)
    have heq : 2 * (D : ℝ) * (Real.exp (Real.log x / 6) *
        ((C : ℝ) ^ K * (Ad * (Q ^ (1 / 12 : ℝ) * Real.exp (Real.log x / 12))))) =
        Cst * Real.exp (Real.log x / 4) := by
      rw [← hexp]
      dsimp only [Cst]
      ring
    calc
      _ ≤ _ := hstep
      _ = Cst * Real.exp (Real.log x / 4) := heq
      _ ≤ Real.exp (Real.log x / 3) * Real.log x ^ (-Asv) := hquarter
      _ = x ^ (1 / 3 : ℝ) * Real.log x ^ (-Asv) := by rw [hx3]
      _ ≤ (A : ℝ) * Real.log x ^ (-Asv) :=
        mul_le_mul_of_nonneg_right hAlo (Real.rpow_nonneg hL.le _)
  have herr' : ‖(∑ N ∈ Ioc A B, f N) - ∑ N ∈ Ioc A (2 * A), f N‖ ≤
      (A : ℝ) * Real.log x ^ (-Asv) := herr.trans h2DM
  change ‖∑ N ∈ Ioc A B, f N‖ ≤ _
  calc
    _ = ‖((∑ N ∈ Ioc A B, f N) - ∑ N ∈ Ioc A (2 * A), f N) +
          ∑ N ∈ Ioc A (2 * A), f N‖ := by rw [sub_add_cancel]
    _ ≤ ‖(∑ N ∈ Ioc A B, f N) - ∑ N ∈ Ioc A (2 * A), f N‖ +
          ‖∑ N ∈ Ioc A (2 * A), f N‖ := norm_add_le _ _
    _ ≤ (A : ℝ) * Real.log x ^ (-Asv) +
          (max K1 0 * (3 : ℝ) ^ Asv) * (A : ℝ) * Real.log x ^ (-Asv) := add_le_add herr' hbase
    _ = _ := by ring

end WMarked1249
