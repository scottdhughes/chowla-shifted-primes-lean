import OmFinalF4Scales1635
import OmFinalArithmetic1635

open Finset Filter

namespace OmFinalF41635

open OmFinalPlan OmFinalF4Tools1635 OmFinalF4Scales1635

theorem scalar_bound (h0 : F0) (a b c κ θ x y C K N : ℝ) (k : ℕ)
    (ha : 0 < a) (hb : b < 3) (hal : a ≤ al k x) (halb : al k x ≤ b)
    (hgam : 1/2-dl a/4 < MobPlan.gam0 c κ θ)
    (hL : 16 ≤ Real.log x) (hy : 0 ≤ y)
    (hlog : Real.log x / 4 ≤ Real.log y) (hlog' : Real.log y ≤ Real.log x)
    (hC : 1 ≤ C) (hK : 0 ≤ K) (hN : N ≤ Real.log x ^ (dl a / 8))
    (P : Finset ℕ) (hP : ∀ q ∈ P, 2 < q)
    (hp : ∏ q ∈ P, (1-(1:ℝ)/q) ≤ C*Real.log x^(-MobPlan.gam0 c κ θ+dl a/8)) :
    N * ((rf (al k x)^k)⁻¹ *
      (K*y*Real.log y^(rf (al k x)-1)*Real.exp (-(rf (al k x)*∑ q ∈ P, (1:ℝ)/q)))) ≤
    (4 * (min (2*a) (3/2))⁻¹ * K * Real.exp ((3/2)*(4+Real.log C))) *
      y * Real.log x^(-Qf (al k x)-2*dl a) := by
  let r := rf (al k x)
  have hr : 0 < r := lt_min (by change 0 < 2 * al k x; linarith) (by norm_num)
  have hr3 : r ≤ 3/2 := min_le_right _ _
  have hm : 0 < min (2*a) (3/2 : ℝ) := lt_min (by linarith) (by norm_num)
  have hmr : min (2*a) (3/2 : ℝ) ≤ r := min_le_min (by linarith) le_rfl
  have hL0 : 0 < Real.log x := by linarith
  have hlogy : 0 < Real.log y := by linarith
  have hi := inverse_power k x r (min (2*a) (3/2)) (by linarith) hr hm hmr
  have hl := log_power (Real.log x) y r hL0 hlog hlog' hr
  have hd := density_power P hP (Real.log x) C
    (-MobPlan.gam0 c κ θ+dl a/8) r hL0 hC hr hr3 hp
  have hE := h0.1 a (al k x) ha hal (by linarith)
  have hexp := OmFinalArithmetic1635.exponent_bound r (dl a) (MobPlan.gam0 c κ θ)
    (Qf (al k x)) (al k x * Real.log r) hr.le hr3 (h0.2.2 a ha).1.le hgam.le hE
  have heq : dl a/8 + (-al k x*Real.log r) + (r-1) + r*(-MobPlan.gam0 c κ θ+dl a/8) =
      r*(1-MobPlan.gam0 c κ θ)-1-al k x*Real.log r+(1+r)*dl a/8 := by ring
  calc _ ≤ Real.log x^(dl a/8) * ((min (2*a) (3/2))⁻¹ *
        Real.log x^(-al k x*Real.log r) * (K*y*(4*Real.log x^(r-1)) *
          (Real.exp ((3/2)*(4+Real.log C))*Real.log x^(r*(-MobPlan.gam0 c κ θ+dl a/8))))) := by
          change N * ((r^k)⁻¹ * _) ≤ _
          gcongr
          all_goals positivity
      _ = (4*(min (2*a) (3/2))⁻¹*K*Real.exp ((3/2)*(4+Real.log C)))*y *
          Real.log x^(dl a/8 + (-al k x*Real.log r) + (r-1) + r*(-MobPlan.gam0 c κ θ+dl a/8)) := by
            rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0]
            ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        rw [heq]
        exact hexp

theorem f4_of (h0 : OmFinalPlan.F0) (hB : MobPlan.BandProduct)
    (hS : MobPlan.MarkedSplit) (hA : MobPlan.AmpBridge) : OmFinalPlan.F4 := by
  intro hR hV a b ha hab hb c κ θ hc hκ hκθ hθ hgam K0
  classical
  obtain ⟨KR, YR, hKR, hR⟩ := romega_coefficients hR
  obtain ⟨CB, XB, hB⟩ := hB hV c κ θ hc hκ hκθ K0 (dl a/8)
    (by linarith [(h0.2.2 a ha).1])
  obtain ⟨XG, hG⟩ := eventually_atTop.mp (growth κ θ YR hκ hθ)
  let C := max CB 1
  let D := Real.exp ((3/2)*(4+Real.log C))
  refine ⟨4*(min (2*a) (3/2))⁻¹*KR*D, max XB XG, ?_⟩
  intro x hx y hylo hyhi w hw hwy k hka hkb
  have hxB : XB ≤ x := (le_max_left _ _).trans hx
  have hxG : XG ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hx1, hL, hYR, hy2, hprime2, hband⟩ := hG x hxG
  have hy0 : 0 < y := by linarith
  have hlog : Real.log x/4 ≤ Real.log y := by
    have h := Real.log_le_log (by positivity : 0 < x^(1/2:ℝ)/2) hylo
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by linarith : 0 < x)] at h
    have := Real.log_two_lt_d9
    linarith
  have hlog' : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyhi
  have hbandfacts := (hA.2.2.2.2 x κ θ c hx1 hκ (by linarith)).1
  let T := (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter (fun t => t.card < K0)
  let P := fun t : Finset (Fin (MobPlan.Nstar x κ θ c)) => MobPlan.bandPrimes x κ θ c (univ \ t)
  let r := rf (al k x)
  have hr : 0 < r := lt_min (by change 0 < 2 * al k x; linarith) (by norm_num)
  have hr3 : r ≤ 3/2 := min_le_right _ _
  have hcount : (T.card : ℝ) ≤ Real.log x^(dl a/8) := by
    have h1 := (hS.2.2.1 x κ θ c K0).1
    have h2 := (hB x hxB).2.2.1
    exact (show (T.card : ℝ) ≤ ((MobPlan.Nstar x κ θ c : ℝ)+1)^K0 by exact_mod_cast h1).trans h2
  have hPs (t : Finset (Fin (MobPlan.Nstar x κ θ c))) :
      ∀ q ∈ P t, q.Prime ∧ 2 < q ∧ (q : ℝ) ≤ y := by
    intro q hq
    obtain ⟨hqPrime, hqlo, hqhi⟩ := hbandfacts (univ \ t) q hq
    have hq2 : (2 : ℝ) < q := hprime2.trans_lt hqlo
    exact ⟨hqPrime, by exact_mod_cast hq2, hqhi.trans (hband.trans hylo)⟩
  have hprod (t) (ht : t ∈ T) :
      ∏ q ∈ P t, (1-(1:ℝ)/q) ≤ C*Real.log x^(-MobPlan.gam0 c κ θ+dl a/8) := by
    have hh := ((hB x hxB).1 t (mem_filter.mp ht).2.le).1
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let R := fun t => (r^k)⁻¹ * (KR*y*Real.log y^(r-1)*Real.exp (-(r*∑ q ∈ P t, (1:ℝ)/q)))
  have hcoeff (t) := hR y (hYR.trans hylo) (hy2.trans hylo) r w hr hr3 hw hwy (P t) (hPs t) k
  have hcover (n : ℕ) (hn : Amp.varpi (MobPlan.bands x κ θ c) (n+2) < K0 ∧
      ArithmeticFunction.cardFactors (n+2) = k) :
      ∃ t ∈ T, (∀ q ∈ P t, ¬q ∣ n+2) ∧ ArithmeticFunction.cardFactors (n+2) = k := by
    obtain ⟨t, ht, hno⟩ := hS.2.1 x κ θ c K0 (n+2) hn.1
    exact ⟨t, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ht⟩, hno, hn.2⟩
  have hfinite (I : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
      (hone : ∀ t ∈ T, (∑ n ∈ I, if (∀ q ∈ P t, ¬q ∣ n+2) ∧
        ArithmeticFunction.cardFactors (n+2) = k then f n else 0) ≤ R t) :
      (∑ n ∈ I, if Amp.varpi (MobPlan.bands x κ θ c) (n+2) < K0 ∧
        ArithmeticFunction.cardFactors (n+2) = k then f n else 0) ≤
        (4*(min (2*a) (3/2))⁻¹*KR*D)*y*Real.log x^(-Qf (al k x)-2*dl a) := by
    have hu := cover_sum I T _ _ f hf (fun n _ hn => hcover n hn)
    have hsum : ∑ t ∈ T, R t ≤ ∑ _t ∈ T,
        (4*(min (2*a) (3/2))⁻¹*KR*D)*y*
          Real.log x^(-Qf (al k x)-2*dl a) / (T.card : ℝ) := by
      apply sum_le_sum
      intro t ht
      have hs := scalar_bound h0 a b c κ θ x y C KR (T.card : ℝ) k ha hb hka hkb hgam
        hL hy0.le hlog hlog' (le_max_right _ _) hKR hcount (P t)
        (fun q hq => (hPs t q hq).2.1) (hprod t ht)
      have hcard : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr ⟨t, ht⟩
      apply (le_div_iff₀ hcard).mpr
      simpa only [mul_comm] using hs
    by_cases hT : T = ∅
    · have hzero : (∑ n ∈ I, if Amp.varpi (MobPlan.bands x κ θ c) (n+2) < K0 ∧
          ArithmeticFunction.cardFactors (n+2) = k then f n else 0) ≤ 0 := by
        simpa [hT] using hu
      exact hzero.trans (by positivity)
    · have hcard : (T.card : ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)).ne'
      calc _ ≤ ∑ t ∈ T, R t := hu.trans (sum_le_sum hone)
        _ ≤ _ := by
          have h := hsum
          simpa only [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard] using h
  constructor
  · exact hfinite _ ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
      (fun t _ => (hcoeff t).1)
  · exact hfinite _ (fun n => SqModel.vw 2 w (n+2)) (fun n => vw_nonneg w (n+2))
      (fun t _ => (hcoeff t).2)


end OmFinalF41635
