import WCramPlan
import Growth1029
import WRootWRange1234
import WRootWGrowth1234

/-! Draft: `WCPlan.UnmarkedBound` (step (4)) from `WPlan.UnmarkedW`,
`WPlan.DensityBands`, `MobPlan.AmpBridge`, `MobPlan.BandProduct`, `MobPlan.MarkedSplit`. A weighted union bound
over the sets `T'` of fewer than `K0` bands (`MarkedSplit` (b), (c); generalises `WRootW1234.low_marked_bound_W`
to a nonnegative weight `ω(n) = Λ(n) + Λ_w(n)`), then `UnmarkedW` at the scale `y` (weights `Λ` and `Λ_w`,
`3 ≤ w ≤ y`), `WRootW1234.unmarked_scale` (band primes `≤ exp(L^θ) ≤ y`, `log y ≥ L/3`), `DensityBands`
(`Cd = C`) and `(N_* + 1)^{K0} ≤ L^ε` (`BandProduct`). Gate shape: `pg lean <WCPlan.UnmarkedBound>
--uses <WPlan.UnmarkedW> --uses <WPlan.DensityBands> --uses <MobPlan.AmpBridge> --uses <MobPlan.BandProduct>
--uses <MobPlan.MarkedSplit> --file Growth1029.lean --file FiniteGlue1029.lean --file Endpoints1029.lean
--file WRootWMarked1234.lean --file WRootWLocal1234.lean --file WRootWParams1234.lean --file WRootWRange1234.lean
--file WRootWGrowth1234.lean --file WCUnmarked1272.lean --module WCUnmarked1272
--decl WCUnmarked1272.unmarkedBound_of`. -/

open Finset Filter

namespace WCUnmarked1272

/-- The weighted union bound over the sets `T'` (generalises `WRootW1234.low_marked_bound_W`). -/
theorem low_weighted (hSplit : MobPlan.MarkedSplit)
    (x κ θ c : ℝ) (a : ℕ) (b : ℤ) (Y1 Y2 K : ℕ) (hbase : 0 ≤ (a : ℤ) * (Y1 : ℤ) + b) (ha : 1 ≤ a)
    (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (ω g : ℕ → ℝ) (hω : ∀ n, 0 ≤ ω n)
    (hg : ∀ n ∈ Ioc Y1 Y2, g n ≤ F (((a : ℤ) * (n : ℤ) + b).toNat)) (V R : ℝ) (hV : 0 ≤ V)
    (hone : ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card < K →
      ∑ n ∈ Ioc Y1 Y2, ω n * Trunc.atR (fun m : ℕ =>
          if Nat.Coprime m (∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), p) then F m else 0)
        ((a : ℤ) * (n : ℤ) + b) ≤ V)
    (hcount : ((((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
      (fun T' => T'.card < K)).card) : ℝ) ≤ R) :
    ∑ n ∈ (Ioc Y1 Y2).filter (fun n : ℕ =>
        Amp.varpi (MobPlan.bands x κ θ c) (((a : ℤ) * (n : ℤ) + b).toNat) < K), ω n * g n ≤ R * V := by
  classical
  let J := (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K)
  let N (n : ℕ) := ((a : ℤ) * (n : ℤ) + b).toNat
  let FW (T' : Finset (Fin (MobPlan.Nstar x κ θ c))) : ℕ → ℝ := fun m : ℕ =>
    if Nat.Coprime m (∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), p) then F m else 0
  have hpos : ∀ n ∈ Ioc Y1 Y2, 0 < (a : ℤ) * (n : ℤ) + b := by
    intro n hn
    have hn' : (Y1 : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast (mem_Ioc.mp hn).1
    have ha' : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    nlinarith
  have hFW : ∀ T' n, 0 ≤ Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) := by
    intro T' n
    unfold Trunc.atR
    split_ifs
    · dsimp only [FW]
      split_ifs
      · exact hF _
      · exact le_refl _
    · exact le_refl _
  have hcover : ∀ n ∈ Ioc Y1 Y2, Amp.varpi (MobPlan.bands x κ θ c) (N n) < K →
      F (N n) ≤ ∑ T' ∈ J, Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) := by
    intro n hn hP
    obtain ⟨T', hT', hno⟩ := hSplit.2.1 x κ θ c K (N n) hP
    have hT'J : T' ∈ J := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hT'⟩
    have hcopr : Nat.Coprime (N n) (∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hprime : p.Prime := by
        obtain ⟨i, _, hpi⟩ := mem_biUnion.mp hp
        exact (mem_filter.mp hpi).2.1
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hprime).mpr (hno p hp))
    have hval : Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) = F (N n) := by
      unfold Trunc.atR
      rw [if_pos (hpos n hn)]
      dsimp only [FW]
      rw [if_pos hcopr]
    rw [← hval]
    exact single_le_sum (fun T'' _ => hFW T'' n) hT'J
  rw [sum_filter]
  calc
    _ ≤ ∑ n ∈ Ioc Y1 Y2, ∑ T' ∈ J, ω n * Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) := by
        apply sum_le_sum
        intro n hn
        by_cases hP : Amp.varpi (MobPlan.bands x κ θ c) (N n) < K
        · rw [if_pos hP, ← mul_sum]
          exact mul_le_mul_of_nonneg_left ((hg n hn).trans (hcover n hn hP)) (hω n)
        · rw [if_neg hP]
          exact sum_nonneg (fun T' _ => mul_nonneg (hω n) (hFW T' n))
    _ = ∑ T' ∈ J, ∑ n ∈ Ioc Y1 Y2, ω n * Trunc.atR (FW T') ((a : ℤ) * (n : ℤ) + b) := sum_comm
    _ ≤ ∑ _T' ∈ J, V := by
        apply sum_le_sum
        intro T' hT'
        exact hone T' (mem_filter.mp hT').2
    _ = (J.card : ℝ) * V := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ R * V := mul_le_mul_of_nonneg_right hcount hV

lemma Lw_nonneg (w : ℝ) (n : ℕ) : 0 ≤ Cof2.Lw w n := by
  unfold Cof2.Lw
  apply mul_nonneg
  · unfold Rough.cZ
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    apply div_nonneg <;> linarith
  · unfold ArcsMS.RZ; split_ifs <;> norm_num

theorem unmarkedBound_of (hUnm : WPlan.UnmarkedW) (hDB : WPlan.DensityBands)
    (hAmp : MobPlan.AmpBridge) (hProd : MobPlan.BandProduct) (hSplit : MobPlan.MarkedSplit) :
    WCPlan.UnmarkedBound := by
  intro hBrun hDCC hV C c κ θ E0 fa ν K0 ε hC hc hκ hκθ hθ1 hE0 hfa hν hε
  obtain ⟨KU, XU, hunm⟩ := hUnm hBrun hDCC C fa ν hC hfa
  obtain ⟨D, XD, hD, hdens⟩ := hDB c κ θ E0 C K0 hc hκ hκθ hθ1.le hE0
  obtain ⟨CP, XP, hproduct⟩ := hProd hV c κ θ hc hκ hκθ K0 ε hε
  set Q : ℕ := ν.natAbs + 1 with hQdef
  obtain ⟨XG, hgrowth⟩ := eventually_atTop.mp
    ((MobRootLocal1029.large_conditions κ θ 1 0 fa Q hκ hθ1 one_pos).and
      (WRootW1234.extra_conditions κ XU 0 0 hκ))
  set KU' : ℝ := max KU 0 with hKU'def
  have hKU' : 0 ≤ KU' := le_max_right _ _
  refine ⟨6 * KU' * D, max XD (max XP XG), ?_⟩
  intro x hx y hy1 hy2 F δ f w hFnn hFC hδ0 hδC hDen hfF hw3 hwy
  have hxD : XD ≤ x := (le_max_left _ _).trans hx
  have hxP : XP ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxG : XG ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨⟨hx1, hL1, hQlarge, _, _, _, hband, _, _, _⟩, ⟨hXU, _, _, hlog2, _⟩⟩ := hgrowth x hxG
  set L : ℝ := Real.log x with hLdef
  set Z : ℝ := Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F q / (q : ℝ)) with hZdef
  set s : ℝ := -(δ * MobPlan.gam0 c κ θ) + E0 * (θ - κ) / Real.log (8 * c) with hsdef
  have hxpos : 0 < x := lt_trans one_pos hx1
  have hLpos : 0 < L := by linarith
  have hZpos : 0 < Z := Real.exp_pos _
  have hypos : 0 < y := by
    have : (0 : ℝ) < x ^ (1 / 2 : ℝ) / 2 := by positivity
    linarith
  have hlogy : L / 3 ≤ Real.log y := by
    have hh : Real.log (x ^ (1 / 2 : ℝ) / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at hh
    linarith
  -- `𝔞n + ν > 0` on the range
  have hQy : 2 * (Q : ℝ) ≤ y := hQlarge.trans hy1
  have hνy : (ν.natAbs : ℝ) + 1 ≤ y := by
    have : (Q : ℝ) = (ν.natAbs : ℝ) + 1 := by rw [hQdef]; push_cast; ring
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hbase : 0 ≤ (fa : ℤ) * (⌊y⌋₊ : ℤ) + ν := by
    have hfl : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
    have hνabs : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
    have hfa' : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
    have hfl0 : (0 : ℝ) ≤ (⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
    have hna : (ν.natAbs : ℝ) = |(ν : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs ν)
    have h' : (0 : ℝ) < (fa : ℝ) * (⌊y⌋₊ : ℝ) + (ν : ℝ) + 1 := by nlinarith
    have h'' : (0 : ℤ) < (fa : ℤ) * ((⌊y⌋₊ : ℕ) : ℤ) + ν + 1 := by exact_mod_cast h'
    omega
  have hfa1 : 1 ≤ fa := hfa
  -- the band facts
  have hbandfacts := hAmp.2.2.2.2 x κ θ c hx1 hκ (by linarith)
  -- the counts
  have hprod := hproduct x hxP
  set R : ℝ := L ^ ε with hRdef
  have hR0 : 0 ≤ R := Real.rpow_nonneg hLpos.le _
  have hcountPower : (((MobPlan.Nstar x κ θ c + 1) ^ K0 : ℕ) : ℝ) ≤ R := by
    exact_mod_cast hprod.2.2.1
  have hcountLo : ((((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
      (fun T' => T'.card < K0)).card) : ℝ) ≤ R :=
    le_trans (by exact_mod_cast (hSplit.2.2.1 x κ θ c K0).1) hcountPower
  -- one set `T'`
  set V : ℝ := 2 * (KU' * (3 * (y / L)) * (Z * (D * L ^ s))) with hVdef
  have hV0 : 0 ≤ V := by positivity
  have hone : ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card < K0 →
      ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, (ArithmeticFunction.vonMangoldt n + Cof2.Lw w n) *
        Trunc.atR (fun m : ℕ =>
          if Nat.Coprime m (∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), p) then F m else 0)
          ((fa : ℤ) * (n : ℤ) + ν) ≤ V := by
    intro T' hT'
    set P := MobPlan.bandPrimes x κ θ c (univ \ T') with hPdef
    have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (hbandfacts.1 _ p hp).1
    have hPy : ∀ p ∈ P, (p : ℝ) ≤ y := by
      intro p hp
      have h1 := (hbandfacts.1 _ p hp).2.2
      have hLinv : L ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
      have h2 : (x ^ (1 / 2 : ℝ) / 2) * L ^ (-1 : ℝ) ≤ x ^ (1 / 2 : ℝ) / 2 :=
        mul_le_of_le_one_right (by positivity) hLinv
      linarith
    have hu := hunm y (le_trans hXU hy1) F P w hFnn hFC hPprime hw3 hwy
    have hΛ := (hu.2 hν).1
    have hW := (hu.2 hν).2
    have hsc1 := WRootW1234.unmarked_scale F hFnn.2.2 P hPprime x y KU _ hy2 hypos hPy hLpos hlogy hΛ
    have hsc2 := WRootW1234.unmarked_scale F hFnn.2.2 P hPprime x y KU _ hy2 hypos hPy hLpos hlogy hW
    have hde := (hdens x hxD F δ hFnn.2.2 hδ0 hδC hDen).2 T' hT'.le
    have hstep : KU' * (3 * (y / L)) * (Z * Real.exp (-(∑ q ∈ P, F q / (q : ℝ)))) ≤
        KU' * (3 * (y / L)) * (Z * (D * L ^ s)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hde hZpos.le
    have hsplit : ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, (ArithmeticFunction.vonMangoldt n + Cof2.Lw w n) *
        Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ P, p) then F m else 0)
          ((fa : ℤ) * (n : ℤ) + ν) =
        (∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ArithmeticFunction.vonMangoldt n *
          Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ P, p) then F m else 0)
            ((fa : ℤ) * (n : ℤ) + ν)) +
        ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, Cof2.Lw w n *
          Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ P, p) then F m else 0)
            ((fa : ℤ) * (n : ℤ) + ν) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro n _
      ring
    rw [hsplit, hVdef]
    linarith
  -- the values `|f(𝔞n + ν)| ≤ F(𝔞n + ν)` on the range
  have hg : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ‖Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖ ≤
      F (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
    intro n hn
    have hpos : 0 < (fa : ℤ) * (n : ℤ) + ν := by
      have hn' : ((⌊y⌋₊ : ℕ) : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast (mem_Ioc.mp hn).1
      have ha' : (1 : ℤ) ≤ (fa : ℤ) := by exact_mod_cast hfa1
      nlinarith
    have hN1 : 1 ≤ ((fa : ℤ) * (n : ℤ) + ν).toNat := by omega
    unfold Mob.atInt
    rw [if_pos hpos]
    exact hfF _ hN1
  have hlow := low_weighted hSplit x κ θ c fa ν ⌊y⌋₊ ⌊2 * y⌋₊ K0 hbase hfa1 F hFnn.2.2
    (fun n => ArithmeticFunction.vonMangoldt n + Cof2.Lw w n)
    (fun n => ‖Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν)‖)
    (fun n => add_nonneg ArithmeticFunction.vonMangoldt_nonneg (Lw_nonneg w n)) hg V R hV0 hone hcountLo
  -- the exponent
  have hexp : R * V = 6 * KU' * D * y * L ^ (-1 - δ * MobPlan.gam0 c κ θ +
      E0 * (θ - κ) / Real.log (8 * c) + ε) * Z := by
    have hpow : L ^ ε * L ^ (-1 : ℝ) * L ^ s =
        L ^ (-1 - δ * MobPlan.gam0 c κ θ + E0 * (θ - κ) / Real.log (8 * c) + ε) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      congr 1
      rw [hsdef]; ring
    rw [← hpow, hVdef, hRdef, div_eq_mul_inv, ← Real.rpow_neg_one L]
    ring
  calc _ ≤ R * V := hlow
    _ = _ := hexp

end WCUnmarked1272
