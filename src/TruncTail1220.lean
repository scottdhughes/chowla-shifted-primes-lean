import TruncPlan

namespace TruncTail1220
open Finset Dirty TruncPlan

theorem av_pos {X : Data} (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) :
    0 < TypeI.av a := by
  exact Finset.prod_pos fun i _ => (mem_filter.mp (a i).2).2.pos

theorem sig_bound {X : Data} (C : ℕ) (hC : 1 ≤ C) (ξ : ℕ → ℂ)
    (hξ : ∀ p, ‖ξ p‖ ≤ (C : ℝ))
    (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) :
    ‖EngineEnd.sig ξ (TypeI.av a)‖ ≤ (C : ℝ) ^ X.K := by
  classical
  have hs : (TypeI.av a).primeFactors ⊆ univ.image (fun i => (a i).1) := by
    intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun i => (a i).1)).mp hd
    have hi' := (Nat.dvd_prime (mem_filter.mp (a i).2).2).mp hi
    exact mem_image.mpr ⟨i, mem_univ _, (hi'.resolve_left hp.ne_one).symm⟩
  have hcard : (TypeI.av a).primeFactors.card ≤ X.K :=
    (card_le_card hs).trans (by simpa using (card_image_le (s := (univ : Finset (Fin X.K))) (f := fun i => (a i).1)))
  calc ‖EngineEnd.sig ξ (TypeI.av a)‖
      = ∏ p ∈ (TypeI.av a).primeFactors, ‖ξ p‖ := by simp [EngineEnd.sig, norm_prod]
    _ ≤ ∏ _p ∈ (TypeI.av a).primeFactors, (C : ℝ) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)
    _ = (C : ℝ) ^ (TypeI.av a).primeFactors.card := by simp
    _ ≤ (C : ℝ) ^ X.K := pow_le_pow_right₀ (by exact_mod_cast hC) hcard

theorem reciprocal_sum (X : Data) :
    (∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, (1 : ℝ) / TypeI.av a) =
      ∏ i, Vb X i := by
  classical
  have hV : ∀ i : Fin X.K, Vb X i = ∑ p : {p : ℕ // p ∈ P X i}, (1 : ℝ) / (p : ℕ) := by
    intro i
    exact (sum_coe_sort (P X i) (fun p => (1 : ℝ) / p)).symm
  simp_rw [hV]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  simp [TypeI.av, Nat.cast_prod, one_div, prod_inv_distrib]

theorem high_bound (C : ℕ) (γ : ℕ → ℂ) (hγ : ∀ h, 0 < h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ))
    (V : ℝ) (hV : 0 < V) (h : ℕ) :
    ‖gHigh V γ h‖ ≤ (TypeI.tau C h : ℝ)^2 / V := by
  unfold gHigh
  split_ifs with hh
  · apply (le_div_iff₀ hV).mpr
    have := hγ h hh.1
    nlinarith [norm_nonneg (γ h), sq_nonneg ((TypeI.tau C h : ℝ) - ‖γ h‖)]
  · simp only [norm_zero]
    positivity

theorem affine_bounds (fa : ℕ) (ν : ℤ) (x : ℝ) (hfa : 1 ≤ fa)
    (hx : max 1 (|((ν : ℤ) : ℝ)| + 1) ≤ x) (n : ℕ)
    (hn : n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊) :
    0 < (fa : ℤ) * n + ν ∧
      ((((fa : ℤ) * n + ν).toNat : ℕ) : ℝ) ≤ (2 * (fa : ℝ) + 1) * x := by
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxν : |(ν : ℝ)| + 1 ≤ x := (le_max_right _ _).trans hx
  have hnlo : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
  have hnhi : (n : ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
  have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hposR : (0 : ℝ) < (fa : ℝ) * n + ν := by
    nlinarith [neg_abs_le (ν : ℝ), mul_le_mul_of_nonneg_right hfaR hn0]
  have hpos : 0 < (fa : ℤ) * n + ν := by exact_mod_cast hposR
  refine ⟨hpos, ?_⟩
  have heq : (((((fa : ℤ) * n + ν).toNat : ℕ) : ℤ) : ℝ) = (fa : ℝ) * n + ν := by
    rw [Int.toNat_of_nonneg hpos.le]; push_cast; rfl
  push_cast at heq
  rw [heq]
  nlinarith [le_abs_self (ν : ℝ), mul_le_mul_of_nonneg_left hnhi (Nat.cast_nonneg fa)]

theorem quotient_sum (C fa a : ℕ) (ν : ℤ) (x B : ℝ) (ha : 0 < a)
    (hfa : 1 ≤ fa) (hB : 0 ≤ B*x)
    (hb : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊,
      0 < (fa : ℤ)*n+ν ∧ (((fa : ℤ)*(n : ℤ)+ν).toNat : ℝ) ≤ B*x) :
    (∑ n ∈ (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n : ℕ => a ∣ ((fa : ℤ)*(n : ℤ)+ν).toNat),
      (TypeI.tau C (((fa : ℤ)*(n : ℤ)+ν).toNat / a) : ℝ)^2) ≤
    ∑ h ∈ Icc 1 ⌊B*x/a⌋₊, (TypeI.tau C h : ℝ)^2 := by
  classical
  apply sum_le_sum_of_injOn (fun n : ℕ => ((fa : ℤ)*(n : ℤ)+ν).toNat / a)
  · intro n hn m hm heq
    obtain ⟨hn, hdn⟩ := mem_filter.mp hn
    obtain ⟨hm, hdm⟩ := mem_filter.mp hm
    dsimp only at heq
    have heqN : ((fa : ℤ)*(n : ℤ)+ν).toNat = ((fa : ℤ)*m+ν).toNat := by
      rw [← Nat.div_mul_cancel hdn, ← Nat.div_mul_cancel hdm, heq]
    have heqZ := congrArg (fun k : ℕ => (k : ℤ)) heqN
    rw [Int.toNat_of_nonneg (hb n hn).1.le, Int.toNat_of_nonneg (hb m hm).1.le] at heqZ
    have : (n : ℤ) = m := by nlinarith [show (1 : ℤ) ≤ fa by exact_mod_cast hfa]
    exact_mod_cast this
  · intro h hh
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    have hp := (hb n hn).1
    have hN : 0 < ((fa : ℤ)*(n : ℤ)+ν).toNat := by omega
    have haq : (0 : ℝ) < a := by exact_mod_cast ha
    apply mem_Icc.mpr
    refine ⟨Nat.div_pos (Nat.le_of_dvd hN hd) ha, ?_⟩
    apply Nat.le_floor
    rw [Nat.cast_div hd (ne_of_gt haq)]
    exact div_le_div_of_nonneg_right (hb n hn).2 haq.le
  · intro n _; exact le_rfl
  · intro n _ _; positivity


theorem moment_bound (hM : Trunc.DCMoment) (C a : ℕ) (hC : 1 ≤ C) (ha : 0 < a)
    (B x : ℝ) (hB : 1 ≤ B) (hx : Real.exp 1 ≤ x) :
    (∑ h ∈ Icc 1 ⌊B*x/a⌋₊, (TypeI.tau C h : ℝ)^2) ≤
      B*x/a * ((2 + Real.log B) * Real.log x)^(C^2-1) := by
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  have hL : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hBpos : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hY : 0 ≤ B*x/a := by positivity
  have hfloor : (⌊B*x/a⌋₊ : ℝ) ≤ B*x/a := Nat.floor_le hY
  by_cases hzero : ⌊B*x/a⌋₊ = 0
  · simp only [hzero, Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1), sum_empty]
    positivity
  · have hpos : (0 : ℝ) < (⌊B*x/a⌋₊ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have h1 : (1 : ℝ) ≤ (⌊B*x/a⌋₊ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hlog0 : 0 ≤ Real.log (⌊B*x/a⌋₊ : ℝ) := Real.log_nonneg h1
    have hlog : Real.log (⌊B*x/a⌋₊ : ℝ) ≤ Real.log B + Real.log x := by
      rw [← Real.log_mul hBpos.ne' hxpos.ne']
      apply Real.log_le_log hpos
      exact hfloor.trans ((div_le_self (by positivity) ha1))
    calc _ ≤ (⌊B*x/a⌋₊ : ℝ) * (1 + Real.log (⌊B*x/a⌋₊ : ℝ))^(C^2-1) := hM C _ hC
      _ ≤ B*x/a * ((2 + Real.log B) * Real.log x)^(C^2-1) := by
        apply mul_le_mul hfloor
        · apply pow_le_pow_left₀ (by linarith)
          nlinarith [mul_nonneg hlogB (sub_nonneg.mpr hL)]
        · positivity
        · positivity

theorem tail_finite (hM : Trunc.DCMoment) (C fa : ℕ) (ν : ℤ) (X : Data)
    (ξ γ ω : ℕ → ℂ) (x B V W : ℝ)
    (hC : 1 ≤ C) (hfa : 1 ≤ fa) (hB : 1 ≤ B) (hx : Real.exp 1 ≤ x)
    (hb : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊,
      0 < (fa : ℤ)*(n : ℤ)+ν ∧ (((fa : ℤ)*(n : ℤ)+ν).toNat : ℝ) ≤ B*x)
    (hξ : ∀ p, ‖ξ p‖ ≤ (C : ℝ))
    (hγ : ∀ h, 0 < h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ))
    (hV : 0 < V) (hW : 0 ≤ W)
    (hω : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, ‖ω n‖ ≤ W) :
    ‖WS X ω ξ (gHigh V γ) fa ν x‖ ≤
      W * (C : ℝ)^X.K / V * (B*x * ((2+Real.log B)*Real.log x)^(C^2-1)) *
        ∏ i, Vb X i := by
  classical
  have hBx : 0 ≤ B*x := mul_nonneg (by linarith) ((Real.exp_pos 1).le.trans hx)
  unfold WS TypeI.Fb
  simp_rw [mul_sum]
  rw [sum_comm]
  calc _ ≤ ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
      W * (C : ℝ)^X.K / V * (B*x/TypeI.av a * ((2+Real.log B)*Real.log x)^(C^2-1)) := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro a _
        have hcoef : 0 ≤ W * (C : ℝ)^X.K / V := by positivity
        calc _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊,
            ‖ω n * (if TypeI.av a ∣ ((fa : ℤ)*(n : ℤ)+ν).toNat then
              EngineEnd.sig ξ (TypeI.av a) * gHigh V γ (((fa : ℤ)*(n : ℤ)+ν).toNat / TypeI.av a) else 0)‖ :=
            norm_sum_le _ _
          _ ≤ W * (C : ℝ)^X.K / V *
            (∑ n ∈ (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter
              (fun n : ℕ => TypeI.av a ∣ ((fa : ℤ)*(n : ℤ)+ν).toNat),
                (TypeI.tau C (((fa : ℤ)*(n : ℤ)+ν).toNat / TypeI.av a) : ℝ)^2) := by
            rw [sum_filter, mul_sum]
            apply sum_le_sum
            intro n hn
            split_ifs with hd
            · simp only [norm_mul]
              calc _ ≤ W * ((C : ℝ)^X.K *
                  ((TypeI.tau C (((fa : ℤ)*(n : ℤ)+ν).toNat / TypeI.av a) : ℝ)^2 / V)) :=
                    mul_le_mul (hω n hn)
                      (mul_le_mul (sig_bound C hC ξ hξ a) (high_bound C γ hγ V hV _)
                        (norm_nonneg _) (by positivity)) (by positivity) hW
                _ = _ := by ring
            · simp
          _ ≤ W * (C : ℝ)^X.K / V *
            (∑ h ∈ Icc 1 ⌊B*x/TypeI.av a⌋₊, (TypeI.tau C h : ℝ)^2) :=
              mul_le_mul_of_nonneg_left (quotient_sum C fa (TypeI.av a) ν x B
                (av_pos a) hfa hBx hb) hcoef
          _ ≤ _ := mul_le_mul_of_nonneg_left (moment_bound hM C (TypeI.av a) hC (av_pos a) B x hB hx) hcoef
    _ = _ := by
      rw [← reciprocal_sum X, mul_sum]
      apply sum_congr rfl
      intro a _
      ring

theorem tail (hM : Trunc.DCMoment) (hBands : BandSum) : Tail := by
  classical
  intro C c fa K0 ν hC hc hfa
  obtain ⟨D, hD, hband⟩ := hBands
  let H := Real.log c + D / Real.log 2
  let B : ℝ := 2 * (fa : ℝ) + 1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hH : 0 ≤ H := add_nonneg (Real.log_nonneg hc) (div_nonneg hD hlog2.le)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [show (0 : ℝ) ≤ (fa : ℝ) from Nat.cast_nonneg fa]
  refine ⟨(C : ℝ)^K0 * B * (2+Real.log B)^(C^2-1) * H^K0,
    max (Real.exp 1) (max 1 (|(ν : ℝ)| + 1)), ?_⟩
  intro x hx X hK ξ γ ω V W hb hw hξ hγ hV hW hω
  have hxexp : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hxν : max 1 (|(ν : ℝ)|+1) ≤ x := (le_max_right _ _).trans hx
  have hb' := affine_bounds fa ν x hfa hxν
  have hfin := tail_finite hM C fa ν X ξ γ ω x B V W hC hfa hB hxexp hb' hξ hγ hV hW hω
  have hprod : ∏ i, Vb X i ≤ H^K0 := by
    calc ∏ i, Vb X i ≤ ∏ _i : Fin X.K, H := by
          apply prod_le_prod₀
          · intro i _; exact sum_nonneg fun p _ => by positivity
          · intro i _
            apply (hband c X i hc (hb i) (hw i)).trans
            dsimp [H]
            exact add_le_add_right (div_le_div_of_nonneg_left hD hlog2 (hw i)) _
      _ = _ := by simp [hK]
  apply hfin.trans
  calc _ ≤ W * (C : ℝ)^X.K / V * (B*x * ((2+Real.log B)*Real.log x)^(C^2-1)) * H^K0 := by
        apply mul_le_mul_of_nonneg_left hprod
        have : 0 ≤ Real.log x := le_trans (by norm_num : (0 : ℝ) ≤ 1) (by
          simpa using Real.log_le_log (Real.exp_pos 1) hxexp)
        have : 0 ≤ Real.log B := Real.log_nonneg hB
        have : 0 ≤ B := by linarith
        have : 0 ≤ x := (Real.exp_pos 1).le.trans hxexp
        positivity
    _ = _ := by rw [hK, mul_pow]; ring

end TruncTail1220
