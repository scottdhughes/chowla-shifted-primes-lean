import WRootWRange1234
import WRootWGrowth1234

/-! Draft: the root of `Weighted.MainWMob` from the WPlan intermediates and the
reused MobPlan statements. Gate shape: `pg lean <MainWMob> --uses DCFacts --uses AmpW --uses CoeffBounds
--uses MarkedTermW --uses TwiceDiv --uses UnmarkedW --uses DensityBands --uses DensityTotal --uses DyadicW
--uses MobPlan.AmpBridge --uses MobPlan.FormsReduction --uses MobPlan.BandProduct --uses MobPlan.MarkedSplit`. -/

open scoped BigOperators
open Finset Filter
open Classical

namespace WRootW1234

set_option maxHeartbeats 4000000 in
theorem rootW (hF1 : WPlan.DCFacts) (hAmpW : WPlan.AmpW) (hCoeff : WPlan.CoeffBounds)
    (hMarked : WPlan.MarkedTermW) (hTwice : WPlan.TwiceDiv) (hUnm : WPlan.UnmarkedW)
    (hDB : WPlan.DensityBands) (hDT : WPlan.DensityTotal) (hDy : WPlan.DyadicW)
    (hAmp : MobPlan.AmpBridge) (hForms : MobPlan.FormsReduction) (hProd : MobPlan.BandProduct)
    (hSplit : MobPlan.MarkedSplit) : Weighted.MainWMob := by
  intro hBody1 hBrun hDCC hDCM hV
  intro C E0 η a1 a2 b1 b2 hC hE0 hη hηh ha1 ha2 hne
  obtain ⟨c, κ, θ, θ', ε, hc, hκ, hθ, hκθ, hθθ', hθ1, hκ1, hbudget, hβ, hε, hεdef, hgam, hE0t⟩ :=
    parametersW C E0 η hC hE0 hη hηh
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  let Q : ℕ := a1 + a2 + b1.natAbs + b2.natAbs + 2
  have hQa1 : (a1 : ℝ) + |(b1 : ℝ)| + 1 ≤ (Q : ℝ) := by
    dsimp [Q]
    push_cast
    have habs : (b1.natAbs : ℝ) = |(b1 : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs b1)
    rw [habs]
    linarith [show (0 : ℝ) ≤ a2 by positivity, show (0 : ℝ) ≤ b2.natAbs by positivity]
  have hQa2 : (a2 : ℝ) + |(b2 : ℝ)| + 1 ≤ (Q : ℝ) := by
    dsimp [Q]
    push_cast
    have habs : (b2.natAbs : ℝ) = |(b2 : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs b2)
    rw [habs]
    linarith [show (0 : ℝ) ≤ a1 by positivity, show (0 : ℝ) ≤ b1.natAbs by positivity]
  have hQpos : 0 < (Q : ℝ) := by dsimp [Q]; positivity
  have hfa : 1 ≤ MobPlan.dil a2 a1 := MobRootLocal1029.dil_positive a2 a1 ha2
  have hΔ := MobRootLocal1029.delta_nonzero a1 a2 b1 b2 ha1 ha2 hne
  obtain ⟨K, hK, hMK⟩ := hMarked hBody1 C c κ θ θ' (1 - η) 2 (MobPlan.dil a2 a1)
    hC hc hκ hθ hθθ' hbudget hβ (by norm_num) hfa
  obtain ⟨CM, XM, hmarked⟩ := hMK (MobPlan.Delta a1 a2 b1 b2) Q hΔ
  obtain ⟨KT, XT, htwice⟩ := hTwice hDCM C a2 b2 κ θ c hC ha2 hκ hκ1 hθ1 (by linarith)
  obtain ⟨KU, XU, hunm⟩ := hUnm hBrun hDCC C a2 b2 hC ha2
  obtain ⟨D, XD, hD, hdens⟩ := hDB c κ θ E0 C K hc hκ hκθ hθ1.le hE0
  obtain ⟨CP, XP, hproduct⟩ := hProd hV c κ θ hc hκ hκθ K ε hε
  obtain ⟨A1, A2, _, hA2, hcls⟩ := hDCC C hC
  have hdC := hcls (fun n => (TypeI.tau C n : ℝ)) (hF1.2.2.2.2.2 C) (fun n _ => le_refl _)
  let A8 : ℝ := max (A2 (1 / 8)) 0
  let M : ℝ := max 1 CM
  let KT' : ℝ := max KT 0
  let KU' : ℝ := max KU 0
  let H : ℝ := Real.exp E0 * ((a2 : ℝ) * M * Q + (1 + (C : ℝ) ^ K) * KT') + 3 * KU' * D
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hCM : CM ≤ M := le_max_right _ _
  have hKT' : 0 ≤ KT' := le_max_right _ _
  have hKU' : 0 ≤ KU' := le_max_right _ _
  have hA8 : 0 ≤ A8 := le_max_right _ _
  have hH : 0 ≤ H := by positivity
  obtain ⟨XG, hgrowth⟩ := eventually_atTop.mp
    ((MobRootLocal1029.large_conditions κ θ 1 0 a2 Q hκ hθ1 one_pos).and
      (extra_conditions κ XU A8 E0 hκ))
  refine ⟨H + 1, max XM (max XT (max XD (max XP XG))), ?_⟩
  intro x hx F δ f g hFnn hFC hδ0 hδC hDen hf hfF hg hgp
  have hxM : XM ≤ x := (le_max_left _ _).trans hx
  have hxT : XT ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxD : XD ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxP : XP ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
  have hxG : XG ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
  obtain ⟨⟨hx1, hL1, hQlarge, hscale, hprime, _, hband, _, _, _⟩,
    ⟨hXU, h3, hexpk, hlog2, hsmallW⟩⟩ := hgrowth x hxG
  set L : ℝ := Real.log x with hLdef
  set Z : ℝ := Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) with hZdef
  set W : ℝ := L ^ (-1 - δ / 2 + η) * Z with hWdef
  set R : ℝ := L ^ ε with hRdef
  have hxpos : 0 < x := lt_trans one_pos hx1
  have hLpos : 0 < L := by linarith
  have hZpos : 0 < Z := Real.exp_pos _
  have hW : 0 ≤ W := mul_nonneg (Real.rpow_nonneg hLpos.le _) hZpos.le
  have hR : 0 ≤ R := Real.rpow_nonneg hLpos.le _
  have hsqrt_le : x ^ (1 / 2 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hx2 : 2 < x := by linarith only [hsqrt_le, h3]
  have hZlow := total_lower hDT F δ E0 x hFnn.2.2 hx2 hδ0 hDen
  have habs : L ^ (-1 + η) ≤ Real.exp E0 * W := absorb L δ η E0 Z hL1 hδ0 hZlow
  have hprod := hproduct x hxP
  have hcountPower : (((MobPlan.Nstar x κ θ c + 1) ^ K : ℕ) : ℝ) ≤ R := by
    exact_mod_cast hprod.2.2.1
  have hcounts := hSplit.2.2.1 x κ θ c K
  have hcountHi : (((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K).card : ℝ) ≤ R :=
    le_trans (by exact_mod_cast hcounts.2.1) hcountPower
  have hcountLo : ((((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
      (fun T' => T'.card < K)).card) : ℝ) ≤ R :=
    le_trans (by exact_mod_cast hcounts.1) hcountPower
  have hbandfacts := hAmp.2.2.2.2 x κ θ c hx1 hκ (by linarith)
  have hcop : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, ¬ p ∣ a2 := by
    intro p hp hd
    have hpb := (hbandfacts.1 univ p hp).2.1
    have hpa : p ≤ a2 := Nat.le_of_dvd (by omega) hd
    have hpa' : (p : ℝ) ≤ a2 := by exact_mod_cast hpa
    linarith
  have hfb : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (TypeI.tau C n : ℝ) := fun n hn => (hfF n hn).trans (hFC n hn)
  have hf'C : ∀ p : ℕ, ‖(fun p : ℕ => if p.Prime then f p else 0) p‖ ≤ (C : ℝ) := by
    intro p
    by_cases hp : p.Prime
    · simp only [if_pos hp]
      have := hfb p hp.one_le
      rwa [hF1.2.2.1 C p hp] at this
    · simp only [if_neg hp, norm_zero]
      positivity
  let t (n : ℕ) : ℂ := Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)
  have hlocal : ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → 2 * y ≤ x →
      ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, t n‖ ≤ (H * W) * y := by
    intro y hy hxy
    have hyQ : 2 * (Q : ℝ) ≤ y := hQlarge.trans hy
    have hypos : 0 < y := by linarith
    have hyx : y ≤ x := by linarith only [hxy, hypos]
    have hscaleY : x ^ (1 / 3 : ℝ) ≤ y / 2 := by linarith
    obtain ⟨_, hAlow, hAy, hAx, hBhi, hBlo, _⟩ :=
      MobRootLocal1029.endpoint_bounds x y Q a1 b1 ha1 hQa1 hyQ hxy hscaleY
    have hbase2 := (MobRootLocal1029.endpoint_bounds x y Q a2 b2 ha2 hQa2 hyQ hxy hscaleY).1
    set A : ℤ := (a1 : ℤ) * (⌊y⌋₊ : ℤ) + b1 with hAdef
    set B : ℤ := (a1 : ℤ) * (⌊2 * y⌋₊ : ℤ) + b1 with hBdef
    set U : ℝ := M * (Q : ℝ) * y * L ^ (-2 : ℝ) with hUdef
    set E : ℝ := KT' * y * Real.exp (-(L ^ κ) / 3) with hEdef
    set s : ℝ := -(δ * MobPlan.gam0 c κ θ) + E0 * (θ - κ) / Real.log (8 * c) with hsdef
    set V : ℝ := KU' * (3 * (y / L)) * (Z * (D * L ^ s)) with hVdef
    have hU : 0 ≤ U := by positivity
    have hE : 0 ≤ E := by positivity
    have hV0 : 0 ≤ V := by positivity
    have hAlowA : x ^ (1 / 3 : ℝ) ≤ (A : ℝ) := by rw [hAdef]; exact_mod_cast hAlow
    have hAyA : (A : ℝ) ≤ (Q : ℝ) * y := by rw [hAdef]; exact_mod_cast hAy
    have hAxA : (A : ℝ) ≤ (Q : ℝ) * x := by rw [hAdef]; exact_mod_cast hAx
    have hA0 : 0 ≤ (A : ℝ) := le_trans (Real.rpow_nonneg hxpos.le _) hAlowA
    have hbound : ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data),
        T.card = K → MobPlan.TData x κ θ c T X →
        ∀ (r : ℕ) (ψ : DirichletCharacter ℂ a2),
        ‖∑ N ∈ Ioc A B, Mob.atInt g N *
          TypeI.Fb X (EngineEnd.sig (MobPlan.xiPsi (fun p : ℕ => if p.Prime then f p else 0) ψ))
            (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f))
            (((MobPlan.dil a2 a1 : ℤ) * N - MobPlan.Delta a1 a2 b1 b2).toNat)‖ ≤ U := by
      intro T X hcard hX r ψ
      have hγ := hCoeff.2.2 C (MobPlan.dil a1 a2) a2 r b2 (MobPlan.gamT x κ θ c T f) hC
        (hAmpW.2.2 x κ θ c T f (fun n => (TypeI.tau C n : ℝ)) hfb)
      have hm := hmarked x hxM A B hAlowA hAxA hBhi hBlo T X hcard hX
        (MobPlan.xiPsi (fun p : ℕ => if p.Prime then f p else 0) ψ)
        (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f)) g
        (hCoeff.2.1 a2 ψ _ (C : ℝ) hf'C) (fun h hh => hγ h hh) hg hgp
      apply hm.trans
      calc
        _ ≤ M * (A : ℝ) * L ^ (-2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLpos.le _)
          exact mul_le_mul_of_nonneg_right hCM hA0
        _ ≤ U := by
          rw [hUdef]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAyA hM) (Real.rpow_nonneg hLpos.le (-2 : ℝ))
    have hbad : ∀ T : Finset (Fin (MobPlan.Nstar x κ θ c)),
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
          ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((a2 : ℤ) * (n : ℤ) + b2).toNat)),
            (TypeI.tau C (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℝ) ≤ E := by
      intro T
      apply (htwice x hxT T y hy hyx hbase2).trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hypos.le
    have hlogy : L / 3 ≤ Real.log y := by
      have hh : Real.log (x ^ (1 / 2 : ℝ) / 2) ≤ Real.log y :=
        Real.log_le_log (by positivity) hy
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at hh
      linarith
    have hone : ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card < K →
        ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, Trunc.atR (fun m : ℕ =>
            if Nat.Coprime m (∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), p) then F m else 0)
          ((a2 : ℤ) * (n : ℤ) + b2) ≤ V := by
      intro T' hT'
      set P := MobPlan.bandPrimes x κ θ c (univ \ T') with hPdef
      have hPsub : P ⊆ MobPlan.bandPrimes x κ θ c univ :=
        MobRootLocal1029.bandPrimes_mono x κ θ c _ _ (subset_univ _)
      have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (hbandfacts.1 _ p hp).1
      have hPy : ∀ p ∈ P, (p : ℝ) ≤ y := by
        intro p hp
        have h1 := (hbandfacts.1 _ p hp).2.2
        have hLinv : L ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
        have h2 : (x ^ (1 / 2 : ℝ) / 2) * L ^ (-1 : ℝ) ≤ x ^ (1 / 2 : ℝ) / 2 :=
          mul_le_of_le_one_right (by positivity) hLinv
        linarith
      have hu := (hunm y (le_trans hXU hy) F P 3 hFnn hFC hPprime (by norm_num) (by linarith)).1
      have hsc := unmarked_scale F hFnn.2.2 P hPprime x y KU _ hyx hypos hPy hLpos hlogy hu
      have hde := (hdens x hxD F δ hFnn.2.2 hδ0 hδC hDen).2 T' (by omega)
      apply hsc.trans
      rw [hVdef]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hde hZpos.le
    have hsplit := local_split_W hAmp hAmpW hForms hCoeff hSplit x κ θ c hx1 hκ (by linarith)
      a1 a2 b1 b2 ha1 ha2 ⌊y⌋₊ ⌊2 * y⌋₊ K hK hbase2 hcop C hC F hFnn.2.2 hFC f g hf hfF hg.2.2
      U E V R hU hE hV0 hcountHi hcountLo hbad hbound hone
    -- the three exponents
    have hRL2 : R * L ^ (-2 : ℝ) ≤ L ^ (-1 + η) := by
      rw [hRdef, ← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hRE : R * Real.exp (-(L ^ κ) / 3) ≤ L ^ (-1 + η) := by
      calc R * Real.exp (-(L ^ κ) / 3) ≤ R * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hexpk hR
        _ ≤ _ := hRL2
    have hRV : R * L ^ (-1 : ℝ) * L ^ s ≤ L ^ (-1 - δ / 2 + η) := by
      rw [hRdef, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      have := exponent_unmarked C hC η δ (MobPlan.gam0 c κ θ) (E0 * (θ - κ) / Real.log (8 * c)) ε
        hη hδ0 hδC hgam hE0t hεdef
      rw [hsdef]
      linarith
    have hfinal : R * ((a2 : ℝ) * U + (1 + (C : ℝ) ^ K) * E) + R * V ≤ (H * W) * y := by
      have e1 : R * ((a2 : ℝ) * U) = (a2 : ℝ) * M * Q * y * (R * L ^ (-2 : ℝ)) := by
        rw [hUdef]; ring
      have e2 : R * ((1 + (C : ℝ) ^ K) * E) =
          (1 + (C : ℝ) ^ K) * KT' * y * (R * Real.exp (-(L ^ κ) / 3)) := by
        rw [hEdef]; ring
      have e3 : R * V = 3 * KU' * D * y * Z * (R * L ^ (-1 : ℝ) * L ^ s) := by
        rw [hVdef, div_eq_mul_inv, ← Real.rpow_neg_one]; ring
      have b1' : (a2 : ℝ) * M * Q * y * (R * L ^ (-2 : ℝ)) ≤
          (a2 : ℝ) * M * Q * y * (Real.exp E0 * W) :=
        mul_le_mul_of_nonneg_left (hRL2.trans habs) (by positivity)
      have b2' : (1 + (C : ℝ) ^ K) * KT' * y * (R * Real.exp (-(L ^ κ) / 3)) ≤
          (1 + (C : ℝ) ^ K) * KT' * y * (Real.exp E0 * W) :=
        mul_le_mul_of_nonneg_left (hRE.trans habs) (by positivity)
      have b3' : 3 * KU' * D * y * Z * (R * L ^ (-1 : ℝ) * L ^ s) ≤
          3 * KU' * D * y * Z * L ^ (-1 - δ / 2 + η) :=
        mul_le_mul_of_nonneg_left hRV (by positivity)
      calc R * ((a2 : ℝ) * U + (1 + (C : ℝ) ^ K) * E) + R * V
          = R * ((a2 : ℝ) * U) + R * ((1 + (C : ℝ) ^ K) * E) + R * V := by ring
        _ ≤ (a2 : ℝ) * M * Q * y * (Real.exp E0 * W) +
            (1 + (C : ℝ) ^ K) * KT' * y * (Real.exp E0 * W) +
            3 * KU' * D * y * Z * L ^ (-1 - δ / 2 + η) := by
          rw [e1, e2, e3]; linarith
        _ = (H * W) * y := by rw [hWdef]; ring
    exact hsplit.trans hfinal
  -- the small n, and the dyadic step
  let Ms : ℝ := A8 * x ^ (1 / 8 : ℝ)
  have hMs : 0 ≤ Ms := by positivity
  have hsmallt : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (1 / 2 : ℝ) → ‖t n‖ ≤ Ms := by
    intro n hn hnx
    dsimp only [t]
    rw [norm_mul]
    have hg1 : ‖Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1)‖ ≤ 1 := MobRootLocal1029.atInt_disc g hg.2.2 _
    have hf1 : ‖Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤ Ms := by
      unfold Mob.atInt
      split_ifs with hpos
      · have hN1 : 1 ≤ ((a2 : ℤ) * (n : ℤ) + b2).toNat := by omega
        have hNle : ((((a2 : ℤ) * (n : ℤ) + b2).toNat : ℕ) : ℝ) ≤ x := by
          have hcast : ((((a2 : ℤ) * (n : ℤ) + b2).toNat : ℕ) : ℝ) = (a2 : ℝ) * n + b2 := by
            have : (((a2 : ℤ) * (n : ℤ) + b2).toNat : ℤ) = (a2 : ℤ) * (n : ℤ) + b2 :=
              Int.toNat_of_nonneg hpos.le
            exact_mod_cast this
          rw [hcast]
          have hb2 : (b2 : ℝ) ≤ |(b2 : ℝ)| := le_abs_self _
          have hsq : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
            rw [← Real.rpow_add hxpos]; norm_num
          have h1x : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
          have hQx : (Q : ℝ) ≤ x ^ (1 / 2 : ℝ) / 4 := by linarith
          have hlin : (a2 : ℝ) * n + b2 ≤ (Q : ℝ) * x ^ (1 / 2 : ℝ) := by
            have ha2n : (a2 : ℝ) * n ≤ (a2 : ℝ) * x ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hnx (by positivity)
            have hb2' : |(b2 : ℝ)| ≤ |(b2 : ℝ)| * x ^ (1 / 2 : ℝ) :=
              le_mul_of_one_le_right (abs_nonneg _) h1x
            have hQ' : ((a2 : ℝ) + |(b2 : ℝ)|) * x ^ (1 / 2 : ℝ) ≤ (Q : ℝ) * x ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hQa2]) (by positivity)
            nlinarith only [ha2n, hb2', hQ', hb2]
          have hQx2 : (Q : ℝ) * x ^ (1 / 2 : ℝ) ≤ x / 4 := by
            have := mul_le_mul_of_nonneg_right hQx (show (0 : ℝ) ≤ x ^ (1 / 2 : ℝ) by positivity)
            calc (Q : ℝ) * x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) / 4 * x ^ (1 / 2 : ℝ) := this
              _ = x / 4 := by rw [div_mul_eq_mul_div, hsq]
          linarith only [hlin, hQx2, hxpos]
        have hgrow := hdC.2.2 (1 / 8) (by norm_num) _ hN1
        calc ‖f (((a2 : ℤ) * (n : ℤ) + b2).toNat)‖
            ≤ (TypeI.tau C (((a2 : ℤ) * (n : ℤ) + b2).toNat) : ℝ) := hfb _ hN1
          _ ≤ A2 (1 / 8) * ((((a2 : ℤ) * (n : ℤ) + b2).toNat : ℕ) : ℝ) ^ (1 / 8 : ℝ) := hgrow
          _ ≤ A8 * x ^ (1 / 8 : ℝ) := by
            apply mul_le_mul (le_max_left _ _) _ (by positivity) hA8
            exact Real.rpow_le_rpow (by positivity) hNle (by norm_num)
      · rw [norm_zero]; exact hMs
    calc ‖Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1)‖ * ‖Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖
        ≤ 1 * Ms := mul_le_mul hg1 hf1 (norm_nonneg _) zero_le_one
      _ = Ms := one_mul _
  have hd := hDy t x (H * W) Ms hx1.le hMs hsmallt hlocal
  have hsmallx : Ms * x ^ (1 / 2 : ℝ) ≤ x * W := by
    have h1 : Ms * x ^ (1 / 2 : ℝ) ≤ Real.exp (-E0) * (x * L ^ (-1 : ℝ)) := hsmallW
    have h2 : L ^ (-1 : ℝ) ≤ L ^ (-1 + η) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h3 : Real.exp (-E0) * L ^ (-1 + η) ≤ W := by
      have := mul_le_mul_of_nonneg_left habs (Real.exp_pos (-E0)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    calc Ms * x ^ (1 / 2 : ℝ) ≤ Real.exp (-E0) * (x * L ^ (-1 : ℝ)) := h1
      _ ≤ Real.exp (-E0) * (x * L ^ (-1 + η)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left h2 hxpos.le
      _ = x * (Real.exp (-E0) * L ^ (-1 + η)) := by ring
      _ ≤ x * W := mul_le_mul_of_nonneg_left h3 hxpos.le
  change ‖∑ n ∈ Icc 1 ⌊x⌋₊, t n‖ ≤ _
  calc ‖∑ n ∈ Icc 1 ⌊x⌋₊, t n‖ ≤ Ms * x ^ (1 / 2 : ℝ) + (H * W) * x := hd
    _ ≤ x * W + (H * W) * x := add_le_add hsmallx (le_refl _)
    _ = (H + 1) * x * Real.log x ^ (-1 - δ / 2 + η) *
          Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) := by
        rw [hWdef]; ring

end WRootW1234
