import TruncPlan

namespace TruncBrunCallPf1221

open Finset

 theorem interval_real {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hn : n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊) : x < (n : ℝ) ∧ (n : ℝ) ≤ 2*x := by
  exact ⟨(Nat.floor_lt hx).mp (mem_Ioc.mp hn).1,
    (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hn).2⟩

 theorem transport_geometry (a x v : ℝ) (ha : 1 ≤ a) (hx : 3 ≤ x)
    (hv : |v| ≤ x) (hK : 2*a+1 ≤ x) :
    let T := 2*a*x+|v|
    let y := T-(a*x+v)
    x ≤ T ∧ T ≤ x^2 ∧ x ≤ y ∧ y ≤ (a+2)*x ∧ y ≤ T ∧ T^(1/4 : ℝ) < y := by
  dsimp
  have hx0 : 0 < x := by linarith
  have hav := neg_abs_le v
  have hav' := le_abs_self v
  have hT1 : x ≤ 2*a*x+|v| := by nlinarith [abs_nonneg v]
  have hT2 : 2*a*x+|v| ≤ x^2 := by nlinarith
  have hy : x ≤ 2*a*x+|v|-(a*x+v) := by nlinarith
  refine ⟨hT1, hT2, hy, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have h1 : (2*a*x+|v|)^(1/4 : ℝ) ≤ (x^2)^(1/4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT2 (by norm_num)
    have h2 : (x^2)^(1/4 : ℝ) = x^(1/2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    have h3 : x^(1/2 : ℝ) < x := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < x)
        (by norm_num : (1/2 : ℝ) < 1)
    exact (h1.trans_eq h2).trans_lt (h3.trans_le hy)

 theorem harmonic_tail (hRecip : TruncPlan.RecipAbs) :
    ∃ D : ℝ, ∀ (a x T : ℝ), 1 ≤ a → 3 ≤ x → 2*a+1 ≤ x →
      x ≤ T → T ≤ (2*a+1)*x →
      (∑ p ∈ (Icc 1 ⌊T⌋₊).filter Nat.Prime, (1 : ℝ)/(p : ℝ)) -
        (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ)/(p : ℝ)) ≤ D := by
  obtain ⟨D,hD⟩ := hRecip
  refine ⟨2*D+Real.log 2, ?_⟩
  intro a x T ha hx hK hxT hT
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < T := hxpos.trans_le hxT
  have hKpos : 0 < 2*a+1 := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have ht : Real.log T ≤ 2*Real.log x := by
    calc Real.log T ≤ Real.log ((2*a+1)*x) := Real.log_le_log hTpos hT
      _ = Real.log (2*a+1)+Real.log x := Real.log_mul hKpos.ne' hxpos.ne'
      _ ≤ _ := by linarith [Real.log_le_log hKpos hK]
  have htt : Real.log (Real.log T) ≤ Real.log (Real.log x)+Real.log 2 := by
    calc Real.log (Real.log T) ≤ Real.log (2*Real.log x) :=
        Real.log_le_log (Real.log_pos (by linarith)) ht
      _ = Real.log (Real.log x)+Real.log 2 := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlog.ne']; ring
  have h1 := (abs_le.mp (hD T (by linarith))).2
  have h2 := (abs_le.mp (hD x (by linarith))).1
  linarith

 theorem exponent_tail {A1 : ℝ} {A2 : ℝ → ℝ} {F : ℕ → ℝ} {E : ℕ → Finset ℕ}
    (hF : Trunc.PClass A1 A2 F) (hA1 : 0 ≤ A1) {x T D : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T)
    (hE : ∀ p : ℕ, p.Prime → x < (p : ℝ) → E p = ∅)
    (hD : (∑ p ∈ (Icc 1 ⌊T⌋₊).filter Nat.Prime, (1 : ℝ)/(p : ℝ)) -
        (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ)/(p : ℝ)) ≤ D) :
    (∑ p ∈ (Icc 1 ⌊T⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ))/(p : ℝ)) ≤
      (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ))/(p : ℝ)) + A1*D := by
  classical
  let P := (Icc 1 ⌊T⌋₊).filter Nat.Prime
  let Q := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  have hQP : Q ⊆ P := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hp,hpr⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp).1,
      (mem_Icc.mp hp).2.trans (Nat.floor_mono hxT)⟩,hpr⟩
  have htail : ∑ p ∈ P \ Q, (F p - ((E p).card : ℝ))/(p : ℝ) ≤
      A1 * (∑ p ∈ P \ Q, (1 : ℝ)/(p : ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rcases mem_sdiff.mp hp with ⟨hp,hnq⟩
    have hpr := (mem_filter.mp hp).2
    have hpx : x < (p : ℝ) := by
      by_contra! h
      apply hnq
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le,(Nat.le_floor_iff hx).mpr h⟩,hpr⟩
    rw [hE p hpr hpx]
    simp only [card_empty, Nat.cast_zero, sub_zero, mul_one_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa using hF.2.1 p 1 hpr le_rfl
  have hrec : ∑ p ∈ P \ Q, (1 : ℝ)/(p : ℝ) ≤ D := by
    have heq := sum_sdiff hQP (f := fun p : ℕ => (1 : ℝ)/(p : ℝ))
    change (∑ p ∈ P, (1 : ℝ)/(p : ℝ)) - (∑ p ∈ Q, (1 : ℝ)/(p : ℝ)) ≤ D at hD
    linarith
  have hsplit := sum_sdiff hQP (f := fun p => (F p - ((E p).card : ℝ))/(p : ℝ))
  have htail' := htail.trans (mul_le_mul_of_nonneg_left hrec hA1)
  change (∑ p ∈ P, _) ≤ (∑ p ∈ Q, _) + _
  linarith


 theorem brunCall (hRecip : TruncPlan.RecipAbs) : TruncPlan.BrunCall := by
  classical
  intro hPoll A1 A2 fa ν hA1 hA2 hfa
  obtain ⟨CP, X0, hPoll⟩ := hPoll (1/4) 1 A1 A2 (by norm_num) (by norm_num) hA1 hA2
  obtain ⟨D,hD⟩ := harmonic_tail hRecip
  let a : ℝ := fa
  let v : ℝ := ν
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast hfa
  let C : ℝ := max CP 0 * (a+2) * Real.exp (A1*D)
  refine ⟨C, max 3 (max (2*a+1) (max |v| X0)), ?_⟩
  intro x hx F E S hF hE hE0 hS hav
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hxrest := (le_max_right _ _).trans hx
  have hK : 2*a+1 ≤ x := (le_max_left _ _).trans hxrest
  have hxrest' := (le_max_right _ _).trans hxrest
  have hv : |v| ≤ x := (le_max_left _ _).trans hxrest'
  have hX0 : X0 ≤ x := (le_max_right _ _).trans hxrest'
  have hxpos : 0 < x := by linarith
  let T : ℝ := 2*a*x+|v|
  let y : ℝ := T-(a*x+v)
  obtain ⟨hxT,hT2,hxy,hybound,hyT,hybeta⟩ := transport_geometry a x v ha hx3 hv hK
  have hTpos : 0 < T := hxpos.trans_le hxT
  have hTupper : T ≤ (2*a+1)*x := by dsimp [T]; nlinarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogT : Real.log x ≤ Real.log T := Real.log_le_log hxpos hxT
  let f : ℕ → ℕ := fun n => ((fa : ℤ)*(n : ℤ)+ν).toNat
  have hmpos : ∀ n ∈ S, 0 < (fa : ℤ)*(n : ℤ)+ν := by
    intro n hn
    obtain ⟨hn1,hn2⟩ := interval_real hxpos.le (hS hn)
    have hreal : 0 < a*(n : ℝ)+v := by nlinarith [neg_abs_le v]
    change 0 < (fa : ℝ)*(n : ℝ)+(ν : ℝ) at hreal
    exact_mod_cast hreal
  have hcast : ∀ n ∈ S, (f n : ℝ) = a*(n : ℝ)+v := by
    intro n hn
    have h := Int.toNat_of_nonneg (hmpos n hn).le
    dsimp [f,a,v]
    exact_mod_cast h
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro n hn m hm heq
    have heq' : a*(n : ℝ)+v = a*(m : ℝ)+v := by rw [←hcast n hn, ←hcast m hm, heq]
    have hnm : (n : ℝ) = (m : ℝ) := mul_left_cancel₀ (by linarith : a ≠ 0) (add_right_cancel heq')
    exact_mod_cast hnm
  let P := (Icc 1 ⌊T⌋₊).filter (fun m : ℕ => T-y < (m : ℝ) ∧
    ∀ p ∈ (Icc 1 ⌊T⌋₊).filter Nat.Prime, m % p ∉ E p)
  have hsub : S.image f ⊆ P := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn1,hn2⟩ := interval_real hxpos.le (hS hn)
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩
    · dsimp [f]
      have := hmpos n hn
      omega
    · apply (Nat.le_floor_iff hTpos.le).mpr
      rw [hcast n hn]
      dsimp [T]
      nlinarith [le_abs_self v]
    · rw [hcast n hn]
      dsimp [y]
      nlinarith
    · intro p hp
      have hpr := (mem_filter.mp hp).2
      by_cases hpx : (p : ℝ) ≤ x
      · exact hav n hn p hpr hpx
      · rw [hE0 p hpr (lt_of_not_ge hpx)]
        simp
  have hsumbound : ∑ n ∈ S, Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) ≤
      max CP 0 * (y/Real.log T) * Real.exp
        (∑ p ∈ (Icc 1 ⌊T⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ))/(p : ℝ)) := by
    calc _ = ∑ n ∈ S, F (f n) := by
            apply sum_congr rfl
            intro n hn
            simp [Trunc.atR, hmpos n hn, f]
      _ = ∑ m ∈ S.image f, F m := (sum_image hinj).symm
      _ ≤ ∑ m ∈ P, F m := sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hF.1.2.2 m)
      _ ≤ CP * (y/Real.log T) * Real.exp
          (∑ p ∈ (Icc 1 ⌊T⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ))/(p : ℝ)) :=
          hPoll T (hX0.trans hxT) F E hF (fun p hp _ => hE p hp) y hybeta hyT
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (hxpos.le.trans hxy) (hlogx.le.trans hlogT)))
        (Real.exp_pos _).le
  have hexp := exponent_tail hF hA1.le hxpos.le hxT hE0 (hD a x T ha hx3 hK hxT hTupper)
  have hydiv : y/Real.log T ≤ (a+2)*(x/Real.log x) := by
    calc y/Real.log T ≤ y/Real.log x := div_le_div_of_nonneg_left (hxpos.le.trans hxy) hlogx hlogT
      _ ≤ ((a+2)*x)/Real.log x := div_le_div_of_nonneg_right hybound hlogx.le
      _ = _ := by ring
  calc _ ≤ max CP 0 * (y/Real.log T) * Real.exp
        (∑ p ∈ (Icc 1 ⌊T⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ))/(p : ℝ)) := hsumbound
    _ ≤ max CP 0 * ((a+2)*(x/Real.log x)) * Real.exp
        ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ))/(p : ℝ)) + A1*D) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hydiv (le_max_right _ _)
          · exact Real.exp_le_exp.mpr hexp
          · exact (Real.exp_pos _).le
          · exact mul_nonneg (le_max_right _ _) (mul_nonneg (by linarith) (div_nonneg hxpos.le hlogx.le))
    _ = C * (x/Real.log x) * Real.exp
        (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (F p - ((E p).card : ℝ))/(p : ℝ)) := by
          dsimp [C]
          rw [Real.exp_add]
          ring

end TruncBrunCallPf1221
