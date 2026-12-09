import JointLevels1145

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace JointInstances1145
open JointFinite1145 JointBand1145 JointLevels1145

def budget (C x y : ℝ) (Q : Finset ℕ) : ℝ :=
  C*y*density Q + C*y*Real.log x^(-1 : ℝ)

theorem absorb (C a K L y V : ℝ) (ha : a ≤ C) (hK : 64*K ≤ C)
    (hL : 0 < L) (hy : 0 ≤ y) (hV : 0 ≤ V) :
    a*y*V + 64*K*y/L ≤ C*y*V + C*y*L^(-1 : ℝ) := by
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hy) hV)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hy) hL.le)

theorem jointAB_of (hpins : MobPlan.DefsPins) (hFirst : MertensV3.First)
    (hcz : CramerPlan.CzLog) (hJS : CramerPlan.JointSieve) :
    CramerPlan.JointSieveA ∧ CramerPlan.JointSieveB := by
  classical
  have common : ∀ (c κ θ : ℝ) (fa : ℕ) (ν : ℤ),
      2 ≤ c → 0 < κ → κ < θ → θ < 1 → 1 ≤ fa → ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ,
        x^(1/2 : ℝ)/2 ≤ y → y ≤ x →
        ∀ W : Finset (Fin (MobPlan.Nstar x κ θ c)),
          (∀ w : ℝ, w ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
            (∑ n ∈ (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun n : ℕ =>
              ∀ q ∈ MobPlan.bandPrimes x κ θ c W,
                ¬ (q : ℤ) ∣ (fa : ℤ)*n+ν), Cof2.Lw w n) ≤
                  budget C x y (MobPlan.bandPrimes x κ θ c W)) ∧
          (∑ n ∈ (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun n : ℕ => n.Prime ∧
            ∀ q ∈ MobPlan.bandPrimes x κ θ c W,
              ¬ (q : ℤ) ∣ (fa : ℤ)*n+ν), Real.log n) ≤
                budget C x y (MobPlan.bandPrimes x κ θ c W) := by
    intro c κ θ fa ν hc hκ hκθ hθ ha hν
    obtain ⟨CM, hCM, hM⟩ := hFirst.2
    obtain ⟨Cz, hCz⟩ := hcz.2
    let K : ℝ := max Cz 1 + 2
    have hK2 : 2 ≤ K := by dsimp [K]; linarith [le_max_right Cz 1]
    have hK0 : 0 ≤ K := by linarith
    have hCzK : Cz ≤ K := by dsimp [K]; linarith [le_max_left Cz 1]
    let C : ℝ := 80 + 64*K
    have hC80 : 80 ≤ C := by dsimp [C]; nlinarith
    have hC64 : 64*K ≤ C := by dsimp [C]; linarith
    obtain ⟨x0, hx0⟩ := (eventually_atTop.mp
      (log_conditions κ θ CM (((fa : ℤ)*ν).natAbs) hκ (lt_trans hκ hκθ) hθ))
    refine ⟨C, x0, ?_⟩
    intro x hxx y hy hyx W
    rcases hx0 x hxx with ⟨hx, hL48, hbig, hcap, hlog, hm⟩
    let L := Real.log x
    let D := y/L^10
    let Q := MobPlan.bandPrimes x κ θ c W
    have hLp : 0 < L := by dsimp [L]; linarith
    have hL1 : 1 ≤ L := by dsimp [L]; linarith
    rcases dyadic_logs x y hx hL48 hy hyx with ⟨hy4, htlo, hthi, hlogU, hzfloor, hlen⟩
    have hyp : 0 < y := by linarith
    have hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ)*ν :=
      band_admissible hpins x κ θ c fa ν hx hc ha hν hbig W
    have hV : 0 ≤ density Q := density_nonneg Q (fun q hq => (hQ q hq).1)
    have hBand : (∑ q ∈ Q, Real.log q / q) ≤ L^θ + CM :=
      moment_cap CM hM (L^θ) hcap Q (fun q hq =>
        ⟨(hQ q hq).1, (band_bounds hpins x κ θ c hx hc W hq).2.2⟩)
    rcases level_data L y hL48 hyp htlo hthi hlog with ⟨hD, hDlog0, hDlog⟩
    have herror (weight : ℝ) (hw0 : 0 ≤ weight) (hw : weight ≤ K*L) :
        weight*D*(1+Real.log D)^6 ≤ 64*K*y/L :=
      weighted_error L y K weight hL1 hyp.le hK0 hw0 hw hDlog0 hDlog
    constructor
    · intro w hw
      have hlog2 : Real.log 2 ≤ 1 := by
        simpa only [show (2 : ℝ)-1=1 by norm_num] using
          Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have hsqrt1 : (1 : ℝ) ≤ L^(1/2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      have hA : (∑ p ∈ smallPrimes w, Real.log p / p) ≤ L^(1/2 : ℝ) + CM :=
        moment_cap CM hM (L^(1/2 : ℝ)) (hlog2.trans hsqrt1)
          (smallPrimes w) (fun p hp =>
            ⟨((small_mem w p).mp hp).1, (((small_mem w p).mp hp).2).trans hw⟩)
      have hlevel := level_model L y CM _ _ θ hL48 hyp htlo hlog hm hA hBand
      have hweight : Rough.cZ w ≤ K*L := by
        by_cases hw2 : 2 ≤ w
        · have hwpos : 0 < w := by linarith
          have hlogw : Real.log w ≤ L^(1/2 : ℝ) := by
            have hh := Real.log_le_log hwpos hw
            simpa only [Real.log_exp] using hh
          have hsqrt : L^(1/2 : ℝ) ≤ L := Real.rpow_le_self_of_one_le hL1 (by norm_num)
          exact (hCz w hw2).trans
            ((mul_le_mul_of_nonneg_right hCzK (Real.log_nonneg (by linarith))).trans
              (mul_le_mul_of_nonneg_left (hlogw.trans hsqrt) hK0))
        · rw [cz_small w (lt_of_not_ge hw2)]
          nlinarith
      have h := model_finite hJS Q fa ν w D ⌊y⌋₊ ⌊2*y⌋₊ hQ hD hlevel
      have he := herror (Rough.cZ w) (cz_pos w).le hweight
      calc
        _ ≤ 2*((⌊2*y⌋₊-⌊y⌋₊ : ℕ) : ℝ)*density Q + 64*K*y/L :=
          h.trans (add_le_add le_rfl he)
        _ ≤ 4*y*density Q + 64*K*y/L := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right (by linarith :
              2*((⌊2*y⌋₊-⌊y⌋₊ : ℕ) : ℝ) ≤ 4*y) hV) le_rfl
        _ ≤ _ := absorb C 4 K L y (density Q) (by linarith) hC64 hLp hyp.le hV
    · let z := y^(1/10 : ℝ)
      have hzexp : z = Real.exp (Real.log y/10) := by
        dsimp [z]
        rw [Real.rpow_def_of_pos hyp]
        congr 1
        ring
      have hlog2 : Real.log 2 ≤ 1 := by
        simpa only [show (2 : ℝ)-1=1 by norm_num] using
          Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have hzcap : Real.log 2 ≤ Real.log y/10 := by dsimp [L] at *; linarith
      have hA : (∑ p ∈ smallPrimes z, Real.log p / p) ≤ Real.log y/10 + CM :=
        moment_cap CM hM (Real.log y/10) hzcap (smallPrimes z) (fun p hp =>
          ⟨((small_mem z p).mp hp).1, by simpa only [← hzexp] using ((small_mem z p).mp hp).2⟩)
      have hlevel := level_prime L y CM _ _ θ hL48 hyp htlo hlog hm hA hBand
      have h := prime_finite hJS Q fa ν z D (2*y) ⌊y⌋₊ ⌊2*y⌋₊ hQ hD
        (by linarith) (Nat.floor_le (by positivity)) hzfloor hlevel
      have hlogU0 : 0 ≤ Real.log (2*y) := Real.log_nonneg (by linarith)
      have he := herror (Real.log (2*y)) hlogU0
        (hlogU.trans (mul_le_mul_of_nonneg_right hK2 hLp.le))
      have hVbase : 0 ≤ density (smallPrimes z) :=
        density_nonneg _ (fun p hp => ((small_mem z p).mp hp).1)
      have hz1 : 1 ≤ z := Real.one_le_rpow (by linarith : 1 ≤ y) (by norm_num)
      have hbase : Real.log z * density (smallPrimes z) ≤ 1 := by
        exact (mul_le_mul_of_nonneg_right (hcz.1 z hz1) hVbase).trans_eq (cz_density z)
      have hratio : Real.log (2*y) * density (smallPrimes z) ≤ 20 := by
        have hU : Real.log (2*y) ≤ 20*Real.log z := by
          rw [hzexp, Real.log_exp, Real.log_mul (by norm_num) hyp.ne']
          have ht2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
          linarith
        calc
          _ ≤ (20*Real.log z)*density (smallPrimes z) :=
            mul_le_mul_of_nonneg_right hU hVbase
          _ = 20*(Real.log z*density (smallPrimes z)) := by ring
          _ ≤ 20 := by linarith
      calc
        _ ≤ (2*((⌊2*y⌋₊-⌊y⌋₊ : ℕ) : ℝ)*density Q) *
              (Real.log (2*y)*density (smallPrimes z)) +
                Real.log (2*y)*D*(1+Real.log D)^6 := by
          convert h using 1 <;> ring
        _ ≤ (2*((⌊2*y⌋₊-⌊y⌋₊ : ℕ) : ℝ)*density Q)*20 + 64*K*y/L :=
          add_le_add (mul_le_mul_of_nonneg_left hratio (by positivity)) he
        _ ≤ 80*y*density Q + 64*K*y/L := by
          apply add_le_add _ le_rfl
          have hh := mul_le_mul_of_nonneg_right hlen hV
          nlinarith
        _ ≤ _ := absorb C 80 K L y (density Q) hC80 hC64 hLp hyp.le hV
  constructor
  · intro c κ θ fa ν hc hκ hκθ hθ ha hν
    obtain ⟨C, x0, h⟩ := common c κ θ fa ν hc hκ hκθ hθ ha hν
    refine ⟨C, x0, ?_⟩
    intro x hx y hy hyx W w hw
    exact (h x hx y hy hyx W).1 w hw
  · intro c κ θ fa ν hc hκ hκθ hθ ha hν
    obtain ⟨C, x0, h⟩ := common c κ θ fa ν hc hκ hκθ hθ ha hν
    refine ⟨C, x0, ?_⟩
    intro x hx y hy hyx W
    exact (h x hx y hy hyx W).2


theorem jointA (hpins : MobPlan.DefsPins) (hFirst : MertensV3.First)
    (hcz : CramerPlan.CzLog) (hJS : CramerPlan.JointSieve) : CramerPlan.JointSieveA :=
  (jointAB_of hpins hFirst hcz hJS).1

theorem jointB (hpins : MobPlan.DefsPins) (hFirst : MertensV3.First)
    (hcz : CramerPlan.CzLog) (hJS : CramerPlan.JointSieve) : CramerPlan.JointSieveB :=
  (jointAB_of hpins hFirst hcz hJS).2

end JointInstances1145
