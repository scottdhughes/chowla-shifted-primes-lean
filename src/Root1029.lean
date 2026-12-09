import MarkedFinite1029
import LowFinite1029
import Parameters1029
import Endpoints1029
import Growth1029

open scoped BigOperators
open Finset Filter
open Classical
namespace MobRootLocal1029

set_option maxHeartbeats 1000000 in
/-- Local proof of precisely the frozen root, with no additional premises. -/
theorem root : MobPlan.RootMob := by
  intro hAmp hForms hMarked hSieve hProd hDyadic hSplit hCof hV
  intro η a1 a2 b1 b2 hη hηh ha1 ha2 hne
  obtain ⟨c, κ, θ, θ', ε, hc, hκ, hθ, hκθ, hθθ', hθ1, hcof, hβ, hε,
    hexp2, hexp1, hgamma⟩ := parameters η hη hηh
  let q : ℝ := -(1 / 2 : ℝ) + η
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
  have hfa : 1 ≤ MobPlan.dil a2 a1 := dil_positive a2 a1 ha2
  have hΔ := delta_nonzero a1 a2 b1 b2 ha1 ha2 hne
  obtain ⟨K, hK, hMK⟩ := hMarked hCof c κ θ θ' (1 - η) 2 (MobPlan.dil a2 a1)
    hc hκ hθ hθθ' hcof hβ (by norm_num) hfa
  obtain ⟨CM, XM, hmarked⟩ := hMK (MobPlan.Delta a1 a2 b1 b2) Q hΔ
  obtain ⟨XA, hampbad⟩ := hAmp.2.2.2.1 a2 b2 κ θ c ha2 hκ (by linarith)
  obtain ⟨CP, XP, hproduct⟩ := hProd hV c κ θ hc hκ hκθ K ε hε
  let M : ℝ := max 1 CM
  let P : ℝ := max 1 CP
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hP : 0 < P := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hCM : CM ≤ M := le_max_right _ _
  have hCP : CP ≤ P := le_max_right _ _
  obtain ⟨XG, hgrowth⟩ := eventually_atTop.mp (large_conditions κ θ P q a2 Q hκ hθ1 hP)
  let H0 : ℝ := (a2 : ℝ) * M * Q + 4 * P + 11
  refine ⟨H0 + 1, max XM (max XA (max XP XG)), ?_⟩
  intro x hx f g hf hg hgp
  have hxM : XM ≤ x := (le_max_left _ _).trans hx
  have hxA : XA ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxP : XP ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxG : XG ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  obtain ⟨hx1, hL1, hQlarge, hscale, hprime, hneg, hband, hrem, hlevel, hsmall⟩ := hgrowth x hxG
  let L : ℝ := Real.log x
  let z : ℝ := L ^ q
  let R : ℝ := L ^ ε
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hz : 0 ≤ z := Real.rpow_nonneg hLpos.le _
  have hR : 0 ≤ R := Real.rpow_nonneg hLpos.le _
  have hLinv : 0 ≤ L ^ (-1 : ℝ) := Real.rpow_nonneg hLpos.le _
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
  have hprimes : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, p.Prime ∧ ¬ p ∣ a2 := by
    intro p hp
    exact ⟨(hbandfacts.1 univ p hp).1, hcop p hp⟩
  let t (n : ℕ) : ℂ := Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) *
    Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)
  have ht : ∀ n, ‖t n‖ ≤ 1 := by
    intro n
    dsimp [t]
    rw [norm_mul]
    simpa using mul_le_mul (atInt_disc g hg.2.2 _) (atInt_disc f hf.2.2 _) (norm_nonneg _) zero_le_one
  have hlocal : ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → 2 * y ≤ x →
      ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, t n‖ ≤ (H0 * z) * y := by
    intro y hy hxy
    have hyQ : 2 * (Q : ℝ) ≤ y := hQlarge.trans hy
    have hypos : 0 ≤ y := le_trans (by positivity) hyQ
    have hscaleY : x ^ (1 / 3 : ℝ) ≤ y / 2 := by linarith
    obtain ⟨hbase1, hAlow, hAy, hAx, hBhi, hBlo, hlength⟩ :=
      endpoint_bounds x y Q a1 b1 ha1 hQa1 hyQ hxy hscaleY
    have hbase2 := (endpoint_bounds x y Q a2 b2 ha2 hQa2 hyQ hxy hscaleY).1
    let Y1 : ℕ := ⌊y⌋₊
    let Y2 : ℕ := ⌊2 * y⌋₊
    let A : ℤ := (a1 : ℤ) * (Y1 : ℤ) + b1
    let B : ℤ := (a1 : ℤ) * (Y2 : ℤ) + b1
    let U : ℝ := M * (Q : ℝ) * y * L ^ (-2 : ℝ)
    let E : ℝ := 2 * ((Y2 - Y1 : ℕ) : ℝ) * Real.exp (-L ^ κ) + Real.exp (L ^ θ)
    let V : ℝ := P * L ^ (-MobPlan.gam0 c κ θ + ε)
    let D : ℝ := x ^ (1 / 8 : ℝ)
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have hA0 : 0 ≤ (A : ℝ) := by exact_mod_cast hbase1
    have hAlowA : x ^ (1 / 3 : ℝ) ≤ (A : ℝ) := by simpa [A, Y1] using hAlow
    have hAyA : (A : ℝ) ≤ (Q : ℝ) * y := by simpa [A, Y1] using hAy
    have hAxA : (A : ℝ) ≤ (Q : ℝ) * x := by simpa [A, Y1] using hAx
    have hbound : ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data),
        T.card = K → MobPlan.TData x κ θ c T X →
        ∀ (r : ℕ) (ψ : DirichletCharacter ℂ a2),
        ‖∑ N ∈ Ioc A B, Mob.atInt g N *
          TypeI.Fb X (EngineEnd.sig (MobPlan.xiPsi f ψ))
            (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f))
            (((MobPlan.dil a2 a1 : ℤ) * N - MobPlan.Delta a1 a2 b1 b2).toNat)‖ ≤ U := by
      intro T X hcard hX r ψ
      have hγ := (hAmp.2.2.1 x κ θ c hx1.le (by linarith) T X (by omega) hX f hf.2.2).2.2
      have hm := hmarked x hxM A B hAlowA hAxA hBhi hBlo T X hcard hX
        (MobPlan.xiPsi f ψ) (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f)) g
        (xiPsi_disc f hf.2.2 ψ) (gamR_disc _ _ _ _ _ hγ) hg hgp
      apply hm.trans
      calc
        _ ≤ M * (A : ℝ) * L ^ (-2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLpos.le _)
          exact mul_le_mul_of_nonneg_right hCM hA0
        _ ≤ U := by
          dsimp [U]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAyA hM) (Real.rpow_nonneg hLpos.le (-2 : ℝ))
    have hbad : ∀ T : Finset (Fin (MobPlan.Nstar x κ θ c)),
        (((Ioc Y1 Y2).filter (fun n : ℕ =>
          ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T
            (((a2 : ℤ) * (n : ℤ) + b2).toNat))).card : ℝ) ≤ E := by
      intro T
      exact hampbad x hxA T Y1 Y2 hbase2
    have hhigh := high_marked_bound hAmp hForms x κ θ c hx1 hκ (by linarith)
      a1 a2 b1 b2 ha1 ha2 Y1 Y2 K hK hbase2 hcop f g hf hg.2.2 U E R hU hE hcountHi hbad hbound
    have hlogD : Real.log D = L / 8 := by
      dsimp [D, L]
      rw [Real.log_rpow hxpos]
      ring
    have hD : 1 ≤ D := by
      dsimp [D]
      exact Real.one_le_rpow hx1.le (by norm_num)
    have hlev : 4 * ∑ p ∈ MobPlan.bandPrimes x κ θ c univ, Real.log p / p ≤ Real.log D := by
      rw [hlogD]
      calc
        _ ≤ 4 * (P * L ^ θ) := by
          gcongr
          exact hprod.2.1.trans (mul_le_mul_of_nonneg_right hCP (Real.rpow_nonneg hLpos.le _))
        _ = 4 * P * L ^ θ := by ring
        _ ≤ _ := hlevel
    have hpV : ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card < K →
        ∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), (1 - 1 / (p : ℝ)) ≤ V := by
      intro T' hT'
      exact ((hprod.1 T' (by omega)).1).trans
        (mul_le_mul_of_nonneg_right hCP (Real.rpow_nonneg hLpos.le _))
    have hlow := low_marked_bound hSplit hSieve x κ θ c a2 b2 Y1 Y2 K hbase2
      hprimes D V R hD hV hlev hpV hcountLo t ht
    have hpow2 : R * L ^ (-2 : ℝ) ≤ z := by
      dsimp [R, z]
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [q]; linarith)
    have hpow1 : R * L ^ (-1 : ℝ) ≤ z := by
      dsimp [R, z]
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [q]; linarith)
    have hpowγ : R * L ^ (-MobPlan.gam0 c κ θ + ε) ≤ z := by
      dsimp [R, z]
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [q]; linarith)
    have hbandY : Real.exp (L ^ θ) ≤ y * L ^ (-1 : ℝ) :=
      hband.trans (mul_le_mul_of_nonneg_right hy hLinv)
    have hremY : D * (1 + Real.log D) ^ 3 ≤ y * L ^ (-1 : ℝ) := by
      rw [hlogD]
      exact hrem.trans (mul_le_mul_of_nonneg_right hy hLinv)
    have hEU : E ≤ 5 * y * L ^ (-1 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hneg
        (show 0 ≤ 2 * ((Y2 - Y1 : ℕ) : ℝ) by positivity)
      have hh := mul_le_mul_of_nonneg_right hlength hLinv
      dsimp [E]
      nlinarith
    have hRU : R * U ≤ M * (Q : ℝ) * y * z := by
      calc
        _ = (M * (Q : ℝ) * y) * (R * L ^ (-2 : ℝ)) := by dsimp [U]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have hRE : R * E ≤ 5 * y * z := by
      calc
        _ ≤ R * (5 * y * L ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left hEU hR
        _ = (5 * y) * (R * L ^ (-1 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow1 (by positivity)
    have hhigh' : ‖∑ n ∈ Ioc Y1 Y2,
        if K ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat)
        then Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * f (((a2 : ℤ) * (n : ℤ) + b2).toNat)
        else 0‖ ≤ ((a2 : ℝ) * M * Q + 10) * y * z := by
      apply hhigh.trans
      calc
        _ = (a2 : ℝ) * (R * U) + 2 * (R * E) := by ring
        _ ≤ (a2 : ℝ) * (M * (Q : ℝ) * y * z) + 2 * (5 * y * z) := by gcongr
        _ = _ := by ring
    have hlow' : ‖∑ n ∈ Ioc Y1 Y2,
        if Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat) < K
        then t n else 0‖ ≤ (4 * P + 1) * y * z := by
      apply hlow.trans
      calc
        _ = 2 * ((Y2 - Y1 : ℕ) : ℝ) * (R * V) + R * (D * (1 + Real.log D) ^ 3) := by ring
        _ ≤ 2 * (2 * y) * (P * z) + R * (y * L ^ (-1 : ℝ)) := by
          have hRV : R * V ≤ P * z := by
            dsimp [V]
            calc
              _ = P * (R * L ^ (-MobPlan.gam0 c κ θ + ε)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hpowγ hP.le
          gcongr
        _ = 4 * P * y * z + y * (R * L ^ (-1 : ℝ)) := by ring
        _ ≤ 4 * P * y * z + y * z := by gcongr
        _ = _ := by ring
    have hsum : (∑ n ∈ Ioc Y1 Y2, t n) =
        (∑ n ∈ Ioc Y1 Y2,
          if K ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat)
          then Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * f (((a2 : ℤ) * (n : ℤ) + b2).toNat)
          else 0) +
        (∑ n ∈ Ioc Y1 Y2,
          if Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat) < K
          then t n else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro n hn
      have hpos := affine_positive a2 b2 Y1 n ha2 hbase2 (mem_Ioc.mp hn).1
      have hat : Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2) = f (((a2 : ℤ) * (n : ℤ) + b2).toNat) := by
        simp only [Mob.atInt, if_pos hpos]
      by_cases hh : K ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat)
      · simp [hh, not_lt.mpr hh, t, hat]
      · simp [hh, Nat.lt_of_not_ge hh]
    change ‖∑ n ∈ Ioc Y1 Y2, t n‖ ≤ _
    rw [hsum]
    apply (norm_add_le _ _).trans
    calc
      _ ≤ (((a2 : ℝ) * M * Q + 10) * y * z) + ((4 * P + 1) * y * z) := add_le_add hhigh' hlow'
      _ = (H0 * z) * y := by dsimp [H0]; ring
  have hd := hDyadic t x (H0 * z) hx1.le ht hlocal
  change ‖∑ n ∈ Icc 1 ⌊x⌋₊, t n‖ ≤ _
  calc
    _ ≤ x ^ (1 / 2 : ℝ) + (H0 * z) * x := hd
    _ ≤ x * z + (H0 * z) * x := add_le_add hsmall (le_refl _)
    _ = (H0 + 1) * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by dsimp [z, L, q]; ring

end MobRootLocal1029
