import MobPlan
import MobPins

namespace MarkedProbe1023
open Finset MobPlan

lemma sig_norm_le (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) :
    ‖EngineEnd.sig ξ n‖ ≤ 1 := by
  unfold EngineEnd.sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

lemma fb_norm_le (X : Dirty.Data) (ξ γ : ℕ → ℂ)
    (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hγ : ∀ h, ‖γ h‖ ≤ 1) (N : ℕ) :
    ‖TypeI.Fb X (EngineEnd.sig ξ) γ N‖ ≤
      (Fintype.card ((i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) : ℝ) := by
  classical
  unfold TypeI.Fb
  calc
    _ ≤ ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i},
        ‖if TypeI.av a ∣ N then EngineEnd.sig ξ (TypeI.av a) * γ (N / TypeI.av a) else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}, (1 : ℝ) := by
      apply sum_le_sum
      intro a _
      split_ifs
      · rw [norm_mul]
        exact mul_le_one₀ (sig_norm_le ξ hξ _) (norm_nonneg _) (hγ _)
      · simp
    _ = _ := by simp

lemma fb_at_zero (X : Dirty.Data) (ξ γ : ℕ → ℂ) :
    TypeI.Fb X ξ γ 0 =
      (∑ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}, ξ (TypeI.av a)) * γ 0 := by
  classical
  simp [TypeI.Fb, sum_mul]

lemma endpoint_nonpositive (X : Dirty.Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (N ν : ℤ)
    (h : (fa : ℤ) * N ≤ ν) :
    TypeI.Fb X ξ γ (((fa : ℤ) * N - ν).toNat) =
      (∑ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}, ξ (TypeI.av a)) * γ 0 := by
  rw [Int.toNat_eq_zero.mpr (sub_nonpos.mpr h)]
  exact fb_at_zero X ξ γ

lemma tdata_card {x κ θ c : ℝ} {T : Finset (Fin (Nstar x κ θ c))}
    {X : Dirty.Data} (hT : TData x κ θ c T X) : X.K = T.card := by
  classical
  obtain ⟨e, he, hIm, _⟩ := hT
  rw [← hIm, card_image_of_injective _ he.injective]
  simp

lemma bw_mono (x κ c : ℝ) (hx : 0 ≤ Real.log x) (hc : 1 ≤ 8 * c) : Monotone (bw x κ c) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hij) (Real.rpow_nonneg hx _)

lemma nstar_upper {x κ θ c : ℝ} (hx : 0 ≤ Real.log x) (hc : 1 ≤ c) {i : ℕ}
    (hi : i < Nstar x κ θ c) : c * bw x κ c i ≤ Real.log x ^ θ := by
  by_contra h
  have hm := bw_mono x κ c hx (by linarith : 1 ≤ 8 * c)
  have hs : {j : ℕ | c * bw x κ c j ≤ Real.log x ^ θ} ⊆ Set.Iio i := by
    intro j hj
    change j < i
    by_contra hji
    have hmono := mul_le_mul_of_nonneg_left (hm (Nat.le_of_not_lt hji)) (by linarith : 0 ≤ c)
    exact h (hmono.trans hj)
  have hn := Set.ncard_le_ncard hs (Set.finite_Iio i)
  have hn' : Nstar x κ θ c ≤ i := by simpa [Nstar] using hn
  omega

lemma band_transfer {x κ θ c y θ' F : ℝ} (hx : 0 ≤ Real.log x) (hc : 2 ≤ c)
    {T : Finset (Fin (Nstar x κ θ c))} {X : Dirty.Data}
    (hT : TData x κ θ c T X)
    (hlow : F * Real.log (Real.log y) ≤ Real.log x ^ κ)
    (hupp : Real.log x ^ θ ≤ Real.log y ^ θ') :
    (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
       (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
    (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
    (∀ i : Fin X.K, F * Real.log (Real.log y) ≤ X.w i) ∧
    (∀ i : Fin X.K, c * X.w i ≤ Real.log y ^ θ') := by
  obtain ⟨e, he, _, hw⟩ := hT
  have hc8 : 1 ≤ 8 * c := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [(hw i).1, (hw i).2]
    rfl
  · intro i j hij
    rw [(hw i).2, (hw j).2]
    have hij' : (e i).val + 1 ≤ (e j).val := by
      have hi : i < j := by exact Fin.mk_lt_mk.mpr (by omega)
      exact he hi
    calc
      8 * c * bw x κ c (e i) = bw x κ c ((e i).val + 1) := by
        unfold bw
        rw [pow_succ]
        ring
      _ ≤ _ := bw_mono x κ c hx hc8 hij'
  · intro i
    rw [(hw i).2]
    apply hlow.trans
    exact le_mul_of_one_le_right (Real.rpow_nonneg hx _) (one_le_pow₀ hc8)
  · intro i
    rw [(hw i).2]
    exact (nstar_upper hx (by linarith : 1 ≤ c) (e i).isLt).trans hupp

lemma mobtype_of_cutoff (pin : MobPins.MobTypeMultD) {x y κ β : ℝ} {g : ℕ → ℂ}
    (hg : Mob.MultD g)
    (hcut : Real.log x ^ β ≤ Real.log y ^ (1 - κ))
    (hp : ∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ β) < (p : ℝ) → g p = -1) :
    Cof.MobType y κ g g := by
  apply pin y κ g hg
  intro p hprime hlarge
  exact hp p hprime ((Real.exp_le_exp.mpr hcut).trans_lt hlarge)

lemma tuple_card_bound (X : Dirty.Data) (U : ℝ)
    (hU : ∀ i : Fin X.K, ∀ p ∈ Dirty.P X i, (p : ℝ) ≤ U) :
    Fintype.card ((i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) ≤ (⌊U⌋₊ + 1) ^ X.K := by
  classical
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _i : Fin X.K, (⌊U⌋₊ + 1) := by
      apply Finset.prod_le_prod
      intro i _
      rw [Fintype.card_coe]
      apply (card_le_card (show Dirty.P X i ⊆ range (⌊U⌋₊ + 1) from ?_)).trans_eq (card_range _)
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hU i p hp)))
    _ = _ := by simp

lemma band_prime_upper {x κ θ c : ℝ} (hx : 0 ≤ Real.log x) (hc : 2 ≤ c)
    {T : Finset (Fin (Nstar x κ θ c))} {X : Dirty.Data}
    (hT : TData x κ θ c T X) :
    ∀ i : Fin X.K, ∀ p ∈ Dirty.P X i, (p : ℝ) ≤ Real.exp (Real.log x ^ θ) := by
  obtain ⟨e, _, _, hw⟩ := hT
  intro i p hp
  have hband := (mem_filter.mp hp).1
  rw [(hw i).1] at hband
  have hrange := (mem_filter.mp hband).1
  have hp' : p ≤ ⌊Real.exp (c * bw x κ c (e i))⌋₊ := by
    exact Nat.le_of_lt_succ (mem_range.mp hrange)
  have h1 : (p : ℝ) ≤ Real.exp (c * bw x κ c (e i)) :=
    (show (p : ℝ) ≤ (⌊Real.exp (c * bw x κ c (e i))⌋₊ : ℝ) by exact_mod_cast hp').trans (Nat.floor_le (Real.exp_pos _).le)
  exact h1.trans (Real.exp_le_exp.mpr (nstar_upper hx (by linarith) (e i).isLt))

lemma sum_int_nat (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (f : ℤ → ℂ) :
    ∑ N ∈ Ioc A B, f N = ∑ n ∈ Ioc A.toNat B.toNat, f (n : ℤ) := by
  apply sum_bij (fun N _ => N.toNat)
  · intro N hN
    have h := mem_Ioc.mp hN
    apply mem_Ioc.mpr
    omega
  · intro N hN M hM heq
    have h := mem_Ioc.mp hN
    have h' := mem_Ioc.mp hM
    omega
  · intro n hn
    have h := mem_Ioc.mp hn
    refine ⟨(n : ℤ), ?_, by simp⟩
    apply mem_Ioc.mpr
    omega
  · intro N hN
    have h := mem_Ioc.mp hN
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ N)]

lemma norm_interval_error (A B V : ℤ) (D : ℕ) (f : ℤ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hBV : B ≤ V + D) (hVB : V ≤ B + D) :
    ‖∑ n ∈ Ioc A B, f n - ∑ n ∈ Ioc A V, f n‖ ≤ 2 * (D : ℝ) * M := by
  classical
  let S := Ioc A B
  let T := Ioc A V
  have hcard (b v : ℤ) (h : b ≤ v + D) : ((Ioc A b \ Ioc A v).card : ℝ) ≤ D := by
    have hs : Ioc A b \ Ioc A v ⊆ Ioc v (v + D) := by
      intro n hn
      simp only [mem_sdiff, mem_Ioc] at hn ⊢
      omega
    have hh := card_le_card hs
    rw [Int.card_Ioc] at hh
    have hh' : (Ioc A b \ Ioc A v).card ≤ D := by simpa using hh
    exact_mod_cast hh'
  have herr : (∑ n ∈ S, f n) - ∑ n ∈ T, f n =
      (∑ n ∈ S \ T, f n) - ∑ n ∈ T \ S, f n := by
    have h1 := sum_inter_add_sum_sdiff S T f
    have h2 := sum_inter_add_sum_sdiff T S f
    rw [inter_comm T S] at h2
    linear_combination -h1 + h2
  have hbound (s : Finset ℤ) : ‖∑ n ∈ s, f n‖ ≤ (s.card : ℝ) * M := by
    calc
      _ ≤ ∑ n ∈ s, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ s, M := sum_le_sum (fun n _ => hf n)
      _ = _ := by simp
  change ‖(∑ n ∈ S, f n) - ∑ n ∈ T, f n‖ ≤ _
  rw [herr]
  calc
    _ ≤ ‖∑ n ∈ S \ T, f n‖ + ‖∑ n ∈ T \ S, f n‖ := norm_sub_le _ _
    _ ≤ ((S \ T).card : ℝ) * M + ((T \ S).card : ℝ) * M := add_le_add (hbound _) (hbound _)
    _ ≤ (D : ℝ) * M + (D : ℝ) * M :=
      add_le_add (mul_le_mul_of_nonneg_right (hcard B V hBV) hM)
        (mul_le_mul_of_nonneg_right (hcard V B hVB) hM)
    _ = _ := by ring

open Filter in
lemma eventually_power_dom {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * L ^ a ≤ L ^ b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop C] with L hL h
  have hh := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hL.le a)
  have he : L ^ (b - a) * L ^ a = L ^ b := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  simpa only [he] using hh

lemma scale_power {L t a b : ℝ} (hL : 0 < L) (hb : 0 ≤ b)
    (ht : L / 3 ≤ t) (h : (3 : ℝ) ^ b * L ^ a ≤ L ^ b) : L ^ a ≤ t ^ b := by
  apply le_trans _ (Real.rpow_le_rpow (by positivity : 0 ≤ L / 3) ht hb)
  rw [Real.div_rpow hL.le (by norm_num)]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) b)).mpr (by nlinarith [h])

open Filter in
lemma eventual_flat {κ F : ℝ} (hκ : 0 < κ) (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, L / 3 ≤ t → t ≤ 2 * L →
      F * Real.log t ≤ L ^ κ := by
  have hh := ((isLittleO_log_rpow_atTop hκ).const_mul_left (2 * F)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hh] with L hL hbound
  intro t htlo hthi
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by linarith
  have hlog2 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL
  have hlog : Real.log t ≤ 2 * Real.log L := by
    have h := Real.log_le_log ht0 hthi
    rw [Real.log_mul (by norm_num) hL0.ne'] at h
    linarith
  have hh' : 2 * F * Real.log L ≤ L ^ κ := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hL0.le κ)] using hbound
  exact (mul_le_mul_of_nonneg_left hlog hF).trans (by nlinarith [hh'])

open Filter in
lemma eventual_tuple_small {θ : ℝ} (hθ : θ < 1) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ((⌊Real.exp (L ^ θ)⌋₊ + 1 : ℕ) : ℝ) ^ K ≤ Real.exp (L / 6) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_power_dom hθ (12 * (K : ℝ)),
    eventually_power_dom (by norm_num : (0 : ℝ) < 1) (12 * (K : ℝ))] with L hL hpow hconst
  simp only [Real.rpow_one, Real.rpow_zero, mul_one] at hpow hconst
  have hLp : 0 ≤ L ^ θ := Real.rpow_nonneg hL.le θ
  have hexp : 1 ≤ Real.exp (L ^ θ) := Real.one_le_exp_iff.mpr hLp
  have hbase : ((⌊Real.exp (L ^ θ)⌋₊ + 1 : ℕ) : ℝ) ≤ Real.exp (L ^ θ + 1) := by
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.exp (L ^ θ) + 1 := by linarith [Nat.floor_le (Real.exp_pos (L ^ θ)).le]
      _ ≤ Real.exp (L ^ θ) * 2 := by linarith
      _ ≤ Real.exp (L ^ θ) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  calc
    _ ≤ Real.exp (L ^ θ + 1) ^ K := pow_le_pow_left₀ (by positivity) hbase K
    _ = Real.exp ((K : ℝ) * (L ^ θ + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (L / 6) := Real.exp_le_exp.mpr (by nlinarith)

open Filter in
lemma eventual_boundary {θ Asv : ℝ} (hθ : θ < 1) (K D : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      2 * (D : ℝ) * ((⌊Real.exp (L ^ θ)⌋₊ + 1 : ℕ) : ℝ) ^ K ≤
        Real.exp (L / 3) * L ^ (-Asv) := by
  have hh := ((isLittleO_exp_mul_rpow_of_lt Asv (by norm_num : (1/6 : ℝ) < 1/3)).const_mul_left
    (2 * (D : ℝ))).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventual_tuple_small hθ K, hh] with L hL hsmall hbound
  have hb : 2 * (D : ℝ) * (Real.exp (L / 6) * L ^ Asv) ≤ Real.exp (L / 3) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.exp_pos _),
      one_div_mul_eq_div] using hbound
  have hm := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hL.le (-Asv))
  have he : L ^ Asv * L ^ (-Asv) = 1 := by rw [← Real.rpow_add hL]; simp
  calc
    _ ≤ 2 * (D : ℝ) * Real.exp (L / 6) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = (2 * (D : ℝ) * (Real.exp (L / 6) * L ^ Asv)) * L ^ (-Asv) := by
      rw [mul_assoc (2 * (D : ℝ)), mul_assoc (Real.exp _), he, mul_one]
    _ ≤ _ := hm

lemma negative_power_scale {L t s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (ht : L / 3 ≤ t) :
    t ^ (-s) ≤ (3 : ℝ) ^ s * L ^ (-s) := by
  calc
    _ ≤ (L / 3) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)
    _ = _ := by
      rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      simp [div_eq_mul_inv, mul_comm]

open Filter in
lemma uniform_bounds {κ θ θ' β Asv F : ℝ}
    (hκ : 0 < κ) (hθ' : 0 < θ') (hθθ' : θ < θ') (hθ : θ < 1)
    (hq : 0 < 1 - κ) (hβ : β < 1 - κ) (hs : 0 ≤ Asv) (hF : 0 ≤ F)
    (K D : ℕ) (y0 : ℝ) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → 1 < x ∧
      ∀ y : ℝ, x ^ (1/3 : ℝ) ≤ y → y ≤ (D : ℝ) * x →
        0 < y ∧ y0 ≤ y ∧ Real.log x / 3 ≤ Real.log y ∧
        F * Real.log (Real.log y) ≤ Real.log x ^ κ ∧
        Real.log x ^ θ ≤ Real.log y ^ θ' ∧
        Real.log x ^ β ≤ Real.log y ^ (1 - κ) ∧
        2 * (D : ℝ) * ((⌊Real.exp (Real.log x ^ θ)⌋₊ + 1 : ℕ) : ℝ) ^ K ≤ y * Real.log x ^ (-Asv) ∧
        Real.log y ^ (-Asv) ≤ (3 : ℝ) ^ Asv * Real.log x ^ (-Asv) := by
  apply Filter.Eventually.exists_forall_of_atTop
  have epθ := Real.tendsto_log_atTop.eventually (eventually_power_dom hθθ' ((3 : ℝ) ^ θ'))
  have epβ := Real.tendsto_log_atTop.eventually (eventually_power_dom hβ ((3 : ℝ) ^ (1 - κ)))
  have eflat := Real.tendsto_log_atTop.eventually (eventual_flat hκ hF)
  have eb := Real.tendsto_log_atTop.eventually (eventual_boundary (Asv := Asv) hθ K D)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log (max (D : ℝ) 1)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).eventually_ge_atTop y0,
    epθ, epβ, eflat, eb] with x hx hxlog hxy0 hpθ hpβ hf hb
  refine ⟨hx, ?_⟩
  intro y hlo hhi
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hy : 0 < y := (Real.rpow_pos_of_pos hx0 _).trans_le hlo
  have hloglo : Real.log x / 3 ≤ Real.log y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 (1/3 : ℝ)) hlo
    rw [Real.log_rpow hx0] at h
    linarith
  have hd : 0 < max (D : ℝ) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hloghi : Real.log y ≤ 2 * Real.log x := by
    have hyy : y ≤ max (D : ℝ) 1 * x :=
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le)
    have hh := Real.log_le_log hy hyy
    rw [Real.log_mul hd.ne' hx0.ne'] at hh
    linarith
  have hexp : Real.exp (Real.log x / 3) ≤ y := by
    convert hlo using 1
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    ring
  refine ⟨hy, hxy0.trans hlo, hloglo, hf _ hloglo hloghi,
    scale_power hL hθ'.le hloglo hpθ,
    scale_power hL hq.le hloglo hpβ, ?_, negative_power_scale hL hs hloglo⟩
  exact hb.trans (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hL.le _))

lemma exact_dyadic_sum (A : ℤ) (hA : 0 ≤ A) (fa : ℕ) (ν : ℤ)
    (X : Dirty.Data) (ξ γ g : ℕ → ℂ) :
    (∑ N ∈ Ioc A (2 * A), Mob.atInt g N * TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * N - ν).toNat)) =
      ∑ n ∈ Ioc ⌊(A : ℝ)⌋₊ ⌊2 * (A : ℝ)⌋₊,
        g n * TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * (n : ℤ) + (-ν)).toNat) := by
  rw [sum_int_nat A (2 * A) hA (by omega)]
  have hf (a : ℤ) : ⌊(a : ℝ)⌋₊ = a.toNat := by rw [← Int.floor_toNat, Int.floor_intCast]
  rw [hf A, show 2 * (A : ℝ) = ((2 * A : ℤ) : ℝ) by push_cast; rfl, hf (2 * A)]
  apply sum_congr rfl
  intro n hn
  have hnpos : 0 < (n : ℤ) := by
    have h := mem_Ioc.mp hn
    omega
  simp only [Mob.atInt, if_pos hnpos, Int.toNat_natCast, sub_eq_add_neg]

lemma atInt_norm_le (g : ℕ → ℂ) (hg : Mob.MultD g) (N : ℤ) : ‖Mob.atInt g N‖ ≤ 1 := by
  unfold Mob.atInt
  split_ifs
  · exact hg.2.2 _
  · simp

/-- The exact frozen n85 proposition, conditional only on the named pin n77.
 CofBody remains the explicit antecedent already present inside MarkedTerm. -/
theorem main (pin : MobPins.MobTypeMultD) : MobPlan.MarkedTerm := by
  intro hcof c κ θ θ' β Asv fa hc hκ hθ hθθ' hbudget hβ hs hfa
  have hθ' : 0 < θ' := hθ.trans hθθ'
  have hθ1 : θ < 1 := by linarith
  have hq : 0 < 1 - κ := by linarith
  obtain ⟨K, hK, F0, hcofK⟩ := hcof c κ θ' Asv fa hc hκ hθ' hbudget hs hfa
  refine ⟨K, hK, ?_⟩
  intro ν D hν
  let F : ℝ := max F0 0
  obtain ⟨C, y0, hbound⟩ := hcofK F (le_max_left _ _) (-ν) (neg_ne_zero.mpr hν)
  obtain ⟨x0, hx0⟩ := uniform_bounds hκ hθ' hθθ' hθ1 hq hβ hs.le
    (show 0 ≤ F from le_max_right _ _) K D y0
  refine ⟨max C 0 * (3 : ℝ) ^ Asv + 1, x0, ?_⟩
  intro x hx A B hAlo hAhi hBhi hBlo T X hTK hTX ξ γ g hξ hγ hg hgp
  obtain ⟨hx1, hxscale⟩ := hx0 x hx
  obtain ⟨hA, hy0, hloglo, hflat, hupp, hcut, hboundary, hneg⟩ :=
    hxscale (A : ℝ) hAlo hAhi
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hAz : 0 ≤ A := by exact_mod_cast hA.le
  have hlogA : 0 < Real.log (A : ℝ) := by linarith
  have hcard : X.K = K := (tdata_card hTX).trans hTK
  obtain ⟨hband, hspace, hflatX, huppX⟩ := band_transfer hL.le hc hTX hflat hupp
  have hmob := mobtype_of_cutoff pin hg hcut hgp
  have hcofb := hbound (A : ℝ) hy0 X hcard ξ γ g g hband hspace hflatX huppX hξ hγ hmob
  let f : ℤ → ℂ := fun N => Mob.atInt g N *
    TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * N - ν).toNat)
  have hbase : ‖∑ N ∈ Ioc A (2 * A), f N‖ ≤
      (max C 0 * (3 : ℝ) ^ Asv) * (A : ℝ) * Real.log x ^ (-Asv) := by
    calc
      _ ≤ C * (A : ℝ) * Real.log (A : ℝ) ^ (-Asv) := by
        dsimp only [f]
        rw [exact_dyadic_sum A hAz fa ν X ξ γ g]
        exact hcofb
      _ ≤ max C 0 * (A : ℝ) * Real.log (A : ℝ) ^ (-Asv) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA.le)
          (Real.rpow_nonneg hlogA.le _)
      _ ≤ max C 0 * (A : ℝ) * ((3 : ℝ) ^ Asv * Real.log x ^ (-Asv)) :=
        mul_le_mul_of_nonneg_left hneg (mul_nonneg (le_max_right _ _) hA.le)
      _ = _ := by ring
  let M : ℝ := ((⌊Real.exp (Real.log x ^ θ)⌋₊ + 1 : ℕ) : ℝ) ^ K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpoint (N : ℤ) : ‖f N‖ ≤ M := by
    dsimp only [f]
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * N - ν).toNat)‖ :=
        mul_le_mul_of_nonneg_right (atInt_norm_le g hg N) (norm_nonneg _)
      _ ≤ (Fintype.card ((i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) : ℝ) := by
        simpa only [one_mul] using fb_norm_le X ξ γ hξ hγ (((fa : ℤ) * N - ν).toNat)
      _ ≤ M := by
        have ht := tuple_card_bound X (Real.exp (Real.log x ^ θ)) (band_prime_upper hL.le hc hTX)
        conv at ht => rhs; rw [hcard]
        dsimp only [M]
        exact_mod_cast ht
  have herr := norm_interval_error A B (2 * A) D f M hM hpoint hBhi hBlo
  have herr' : ‖(∑ N ∈ Ioc A B, f N) - ∑ N ∈ Ioc A (2 * A), f N‖ ≤
      (A : ℝ) * Real.log x ^ (-Asv) := herr.trans hboundary
  change ‖∑ N ∈ Ioc A B, f N‖ ≤ _
  calc
    _ = ‖((∑ N ∈ Ioc A B, f N) - ∑ N ∈ Ioc A (2 * A), f N) +
          ∑ N ∈ Ioc A (2 * A), f N‖ := by rw [sub_add_cancel]
    _ ≤ ‖(∑ N ∈ Ioc A B, f N) - ∑ N ∈ Ioc A (2 * A), f N‖ +
          ‖∑ N ∈ Ioc A (2 * A), f N‖ := norm_add_le _ _
    _ ≤ (A : ℝ) * Real.log x ^ (-Asv) +
          (max C 0 * (3 : ℝ) ^ Asv) * (A : ℝ) * Real.log x ^ (-Asv) := add_le_add herr' hbase
    _ = _ := by ring

/- Non-vacuity: these results add no assumption to main. -/
lemma band_index_set_finite {x κ θ c : ℝ} (hx : 1 < x) (hc : 2 ≤ c) :
    Set.Finite {j : ℕ | c * bw x κ c j ≤ Real.log x ^ θ} := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hlead : 0 < c * Real.log x ^ κ := mul_pos (by linarith) (Real.rpow_pos_of_pos hL _)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Real.log x ^ θ / (c * Real.log x ^ κ))
    (by linarith : 1 < 8 * c)
  have hbad : Real.log x ^ θ < c * bw x κ c m := by
    have hh := (div_lt_iff₀ hlead).mp hm
    dsimp only [bw]
    nlinarith only [hh]
  apply (Set.finite_Iio m).subset
  intro j hj
  change j < m
  by_contra h
  have hmm := mul_le_mul_of_nonneg_left (bw_mono x κ c hL.le (by linarith) (Nat.le_of_not_lt h))
    (by linarith : 0 ≤ c)
  exact (not_lt_of_ge (hmm.trans hj)) hbad

lemma nstar_at_least {x κ θ c : ℝ} (hx : 1 < x) (hc : 2 ≤ c) (K : ℕ)
    (h : ∀ i : ℕ, i < K → c * bw x κ c i ≤ Real.log x ^ θ) :
    K ≤ Nstar x κ θ c := by
  have hs : Set.Iio K ⊆ {j : ℕ | c * bw x κ c j ≤ Real.log x ^ θ} := h
  have hh := Set.ncard_le_ncard hs (band_index_set_finite hx hc)
  simpa [Nstar] using hh

open Filter in
lemma eventually_many_bands {κ θ c : ℝ} (hc : 2 ≤ c) (hκθ : κ < θ) (K : ℕ) :
    ∀ᶠ x : ℝ in atTop, K ≤ Nstar x κ θ c := by
  have hh := Real.tendsto_log_atTop.eventually (eventually_power_dom hκθ (c * (8 * c) ^ K))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hh] with x hx hpow
  apply nstar_at_least hx hc K
  intro i hi
  have hL : 0 ≤ Real.log x := (Real.log_pos hx).le
  have hmono := bw_mono x κ c hL (by linarith) hi.le
  calc
    c * bw x κ c i ≤ c * bw x κ c K := mul_le_mul_of_nonneg_left hmono (by linarith)
    _ = (c * (8 * c) ^ K) * Real.log x ^ κ := by dsimp [bw]; ring
    _ ≤ _ := hpow

def rootPositions : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    simp only [mem_singleton] at hz
    subst z
    norm_num [Count.Primitive, Count.e1]
  root_mem := by simp
  ratio_bounds := by
    intro z hz z' hz'
    simp only [mem_singleton] at hz hz'
    subst z
    subst z'
    norm_num [Count.tau, Count.e1]

def rootCompanion : Count.CompanionChoice rootPositions where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    have hz : z.val = Count.e1 := by simpa [rootPositions] using z.property
    rw [hz]
    norm_num [Count.det, Count.e1]

noncomputable def firstData (x κ c : ℝ) (K : ℕ) : Dirty.Data where
  K := K
  J := 0
  band := fun i => band x κ c i
  w := fun i => bw x κ c i
  ρ := 0
  Zz := rootPositions
  W := rootCompanion

lemma tdata_of_enough {x κ θ c : ℝ} {K : ℕ} (hK : K ≤ Nstar x κ θ c) :
    ∃ (T : Finset (Fin (Nstar x κ θ c))) (X : Dirty.Data), T.card = K ∧ TData x κ θ c T X := by
  classical
  let e : Fin K → Fin (Nstar x κ θ c) := Fin.castLE hK
  have he : StrictMono e := fun _ _ h => h
  refine ⟨univ.image e, firstData x κ c K, ?_, ?_⟩
  · rw [card_image_of_injective _ he.injective]
    simp
  · exact ⟨e, he, rfl, fun _ => ⟨rfl, rfl⟩⟩

lemma mu_multD : Mob.MultD (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro m n hmn
    dsimp only
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul]
  · intro n
    dsimp only
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> rw [h] <;> norm_num

lemma mu_prime (p : ℕ) (hp : p.Prime) : ((ArithmeticFunction.moebius p : ℤ) : ℂ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_prime hp]
  norm_num

lemma live_parameters :
    (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1/24 ∧ (0 : ℝ) < 1/3 ∧ (1/3 : ℝ) < 3/8 ∧
    2 * (3/8 : ℝ) + 3 * (1/24 : ℝ) < 1 ∧ (1/2 : ℝ) < 1 - (1/24 : ℝ) ∧
    (0 : ℝ) < 1 ∧ 1 ≤ (1 : ℕ) := by norm_num

/- For each K, arbitrarily large x have a K-set and a carrying Data instance;
 the remaining function premises have the fixed witness g=mu, xi=gamma=1. -/
lemma live_data (K : ℕ) (x0 : ℝ) :
    ∃ x : ℝ, x0 ≤ x ∧ 1 < x ∧
      ∃ (T : Finset (Fin (Nstar x (1/24) (1/3) 2))) (X : Dirty.Data),
        T.card = K ∧ TData x (1/24) (1/3) 2 T X := by
  have hh := eventually_many_bands (κ := (1/24 : ℝ)) (θ := (1/3 : ℝ)) (c := 2)
    (by norm_num) (by norm_num) K
  obtain ⟨x, hxmin, hx1, hK⟩ := (Filter.eventually_ge_atTop x0 |>.and
    ((Filter.eventually_gt_atTop (1 : ℝ)).and hh)).exists
  obtain ⟨T, X, hT, hTX⟩ := tdata_of_enough hK
  exact ⟨x, hxmin, hx1, T, X, hT, hTX⟩

lemma all_hypotheses_live (K : ℕ) (x0 : ℝ) :
    ∃ (x : ℝ) (A B : ℤ), x0 ≤ x ∧ 1 < x ∧ x ^ (1/3 : ℝ) ≤ (A : ℝ) ∧
      (A : ℝ) ≤ (2 : ℝ) * x ∧ B ≤ 2 * A + (2 : ℕ) ∧ 2 * A ≤ B + (2 : ℕ) ∧
      ∃ (T : Finset (Fin (Nstar x (1/24) (1/3) 2))) (X : Dirty.Data), T.card = K ∧
        TData x (1/24) (1/3) 2 T X ∧
        (∀ p : ℕ, ‖(1 : ℂ)‖ ≤ 1) ∧ (∀ h : ℕ, ‖(1 : ℂ)‖ ≤ 1) ∧
        Mob.MultD (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) ∧
        ∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1/2 : ℝ)) < (p : ℝ) →
          ((ArithmeticFunction.moebius p : ℤ) : ℂ) = -1 := by
  obtain ⟨x, hxmin, hx, T, X, hT, hTX⟩ := live_data K x0
  let A : ℤ := (⌈x⌉₊ : ℕ)
  have hpow : x ^ (1/3 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1/3 : ℝ) ≤ 1)
  have hceil : x ≤ (A : ℝ) := by simpa [A] using Nat.le_ceil x
  have hceil' : (A : ℝ) < x + 1 := by simpa [A] using Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  refine ⟨x, A, 2 * A, hxmin, hx, hpow.trans hceil, by linarith, by omega, by omega,
    T, X, hT, hTX, by simp, by simp, mu_multD, ?_⟩
  intro p hp _
  exact mu_prime p hp

/-- Control: the strict exponent gaps cannot simply be replaced by equalities. -/
lemma equal_exponent_scale_fails {L b : ℝ} (hL : 0 < L) (hb : 0 < b) :
    (L / 3) ^ b < L ^ b :=
  Real.rpow_lt_rpow (by positivity) (by linarith) hb

lemma nstar_zero_when_kappa_ge_theta {x κ θ c : ℝ}
    (hL : 1 ≤ Real.log x) (hc : 2 ≤ c) (hθκ : θ ≤ κ) : Nstar x κ θ c = 0 := by
  have hp : 0 < Real.log x ^ κ := Real.rpow_pos_of_pos (by linarith) _
  have ht : Real.log x ^ θ ≤ Real.log x ^ κ := Real.rpow_le_rpow_of_exponent_le hL hθκ
  have hnone : {i : ℕ | c * bw x κ c i ≤ Real.log x ^ θ} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hb : Real.log x ^ κ ≤ bw x κ c i := by
      exact le_mul_of_one_le_right hp.le (one_le_pow₀ (by linarith : 1 ≤ 8 * c))
    have hb0 : 0 ≤ bw x κ c i := hp.le.trans hb
    have htwo : 2 * bw x κ c i ≤ c * bw x κ c i := mul_le_mul_of_nonneg_right hc hb0
    change c * bw x κ c i ≤ Real.log x ^ θ at hi
    linarith
  simp [Nstar, hnone]

end MarkedProbe1023
