import ModuliLowPlan
import ModuliModelAnalytic1506
import ModuliLowCertificates1539

namespace ModuliLowModel1539
open Finset Filter ModuliPlan ModuliLowPlan
open scoped Topology

noncomputable instance prefixFintype (N : ℕ) (F x : ℝ) : Fintype (PrefixL N F x) :=
  inferInstanceAs (Fintype ((i : Fin N) → {p : ℕ // p ∈ Moduli.band 2 (wL N F x i.castSucc)}))

lemma sum_snoc (N : ℕ) (α : Fin (N+1) → Type) [∀ i, Fintype (α i)]
    (f : ((i : Fin (N+1)) → α i) → ℝ) :
    (∑ a, f a) = ∑ a : ((i : Fin N) → α i.castSucc), ∑ p : α (Fin.last N), f (Fin.snoc a p) := by
  classical
  rw [← (Fin.snocEquiv α).sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

set_option maxHeartbeats 600000 in
lemma mass_split (ν : ℤ) (N : ℕ) (B F x : ℝ) (h : ℕ) :
    massL ν N B F x h =
      ∑ a : PrefixL N F x, sliceModelL ν N B F x h (prefixProdL N F x a) := by
  classical
  unfold massL Moduli.Sh
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re]
  rw [sum_snoc]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  change PrefixL N F x at a
  change (∑ p : {p : ℕ // p ∈ Moduli.band 2 (wLastL N F x)},
    if x < (shifted ν h (prefixProdL N F x a) p.val : ℝ) ∧
      (shifted ν h (prefixProdL N F x a) p.val : ℝ) ≤ 2*x then
      Moduli.Lw (W B x) (shifted ν h (prefixProdL N F x a) p.val).toNat else 0) = _
  simpa only [sliceModelL, lastPrimesL, Finset.sum_filter] using
    (Finset.sum_coe_sort (Moduli.band 2 (wLastL N F x)) (fun p : ℕ =>
      if x < (shifted ν h (prefixProdL N F x a) p : ℝ) ∧
        (shifted ν h (prefixProdL N F x a) p : ℝ) ≤ 2*x then
        Moduli.Lw (W B x) (shifted ν h (prefixProdL N F x a) p).toNat else 0))

lemma prefix_reciprocal_sum (N : ℕ) (F x : ℝ) :
    (∑ a : PrefixL N F x, (1 : ℝ) / prefixProdL N F x a) =
      ∏ i : Fin N, Moduli.Vsum 2 (wL N F x i.castSucc) := by
  classical
  symm
  calc
    _ = ∏ i : Fin N, ∑ p : {p : ℕ // p ∈ Moduli.band 2 (wL N F x i.castSucc)},
        (1 : ℝ) / p.val := by
      apply Finset.prod_congr rfl
      intro i _
      exact (Finset.sum_coe_sort _ _).symm
    _ = ∑ a : PrefixL N F x, ∏ i : Fin N, (1 : ℝ) / (a i).val := Fintype.prod_sum _
    _ = _ := by simp only [prefixProdL, Nat.cast_prod, one_div, Finset.prod_inv_distrib]

lemma prefix_sum_lower (N : ℕ) (F x : ℝ)
    (hb : ∀ i : Fin (N+1), (1/2 : ℝ) ≤ Moduli.Vsum 2 (wL N F x i)) :
    (1/2 : ℝ)^N ≤ ∑ a : PrefixL N F x, (1 : ℝ)/prefixProdL N F x a := by
  rw [prefix_reciprocal_sum]
  calc
    (1/2 : ℝ)^N = ∏ _i : Fin N, (1/2 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hb i.castSucc)

/-- The open interval endpoint may lose at most one integer from the dyadic interval. -/
lemma dyadic_card_le {y v : ℝ} (hy : 2 ≤ y) (hv : 2*y-1 < v)
    (s : Finset ℕ) (hs : ∀ p : ℕ, p ∈ s ↔ p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ v) :
    Moduli.dyadicCount y ≤ s.card + 1 := by
  classical
  let t := (Icc 1 ⌊2*y⌋₊).filter fun p : ℕ => p.Prime ∧ y < (p : ℝ)
  have hmiss : ∀ p ∈ t \ s, 2*y-1 < (p : ℝ) ∧ (p : ℝ) ≤ 2*y := by
    intro p hp
    obtain ⟨hpt, hps⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpI, hpP, hpy⟩ := Finset.mem_filter.mp hpt
    have hpu := (Nat.le_floor_iff (by linarith : 0 ≤ 2*y)).mp (Finset.mem_Icc.mp hpI).2
    have hvp : v < (p : ℝ) := by
      by_contra hn
      exact hps ((hs p).mpr ⟨hpP, hpy, le_of_not_gt hn⟩)
    exact ⟨hv.trans hvp, hpu⟩
  have hcard : (t \ s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have hpr := hmiss p hp
    have hqr := hmiss q hq
    have hpq : (p : ℝ) < q + 1 := by linarith
    have hqp : (q : ℝ) < p + 1 := by linarith
    have hpqn : p < q+1 := by exact_mod_cast hpq
    have hqpn : q < p+1 := by exact_mod_cast hqp
    omega
  have hinter : (t ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
  have heq := Finset.card_sdiff_add_card_inter t s
  change t.card ≤ _
  omega

lemma slice_gap {ν : ℤ} {N : ℕ} {F x : ℝ} {h a : ℕ}
    (hf : SliceL ν N F x h a) : 2*y1 ν h a x-1 < y2 ν h a x := by
  have habs := hf.2.2.2.2.2.2.1
  have hd : 0 < (a : ℝ)*h := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ ν.natAbs) habs
  have hν : (ν : ℝ) ≤ ν.natAbs := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact le_abs_self _
  have hy1 : y1 ν h a x * ((a : ℝ)*h) = x+ν := by
    unfold y1; exact div_mul_cancel₀ _ (ne_of_gt hd)
  have hy2 : y2 ν h a x * ((a : ℝ)*h) = 2*x+ν := by
    unfold y2; exact div_mul_cancel₀ _ (ne_of_gt hd)
  apply (mul_lt_mul_iff_left₀ hd).mp
  nlinarith

lemma start_tendsto {F : ℝ} (hF : 0 < F) : Tendsto (startL F) atTop atTop := by
  exact (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hF

lemma wLast_tendsto (N : ℕ) {F : ℝ} (hF : 0 < F) :
    Tendsto (wLastL N F) atTop atTop := by
  exact (start_tendsto hF).atTop_mul_const (by positivity : (0 : ℝ) < 16^N)

lemma start_le_w (N : ℕ) {F x : ℝ} (hs : 0 ≤ startL F x) (i : Fin (N+1)) :
    startL F x ≤ wL N F x i := by
  have hp : (1 : ℝ) ≤ 16^i.val := one_le_pow₀ (by norm_num)
  dsimp [wL]
  nlinarith

lemma eventually_bands_lower (N : ℕ) {F : ℝ} (hF : 0 < F) (hB : Moduli.BandEst) :
    ∀ᶠ x : ℝ in atTop, ∀ i : Fin (N+1), (1/2 : ℝ) ≤ Moduli.Vsum 2 (wL N F x i) := by
  obtain ⟨C, hC, hb⟩ := hB
  have hd : 0 < Real.log 2 - (1/2 : ℝ) := by linarith [Real.log_two_gt_d9]
  filter_upwards [(start_tendsto hF).eventually
    (eventually_ge_atTop (max (Real.log 2) (C/(Real.log 2-1/2))))] with x ht i
  have hs : 0 ≤ startL F x := (le_of_lt ModuliAux.log_two_pos).trans ((le_max_left _ _).trans ht)
  have hwb := start_le_w N hs i
  have hw : Real.log 2 ≤ wL N F x i := (le_max_left _ _).trans (ht.trans hwb)
  have hwd : C/(Real.log 2-1/2) ≤ wL N F x i := (le_max_right _ _).trans (ht.trans hwb)
  have hmul : C ≤ (Real.log 2-1/2) * wL N F x i := by
    have hh := (div_le_iff₀ hd).mp hwd
    nlinarith
  have hwpos : 0 < wL N F x i := ModuliAux.log_two_pos.trans_le hw
  have hdiv : C / wL N F x i ≤ Real.log 2-1/2 := (div_le_iff₀ hwpos).mpr hmul
  have hh := (abs_le.mp (hb 2 (by norm_num) _ hw)).1
  linarith

lemma eventually_cW_bound (B : ℝ) (N : ℕ) {F : ℝ} (hF : 1 ≤ F) (hB : Moduli.BandEst) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop, cW B x ≤ K*wLastL N F x := by
  obtain ⟨C, hC, hb⟩ := hB
  let K0 := Real.exp (C/Real.log 2+3)/Real.log 2
  have hK0 : 0 < K0 := div_pos (Real.exp_pos _) ModuliAux.log_two_pos
  let M := max B 1
  have hM : 1 ≤ M := le_max_right _ _
  refine ⟨K0*(2*M), by positivity, ?_⟩
  filter_upwards [ModuliModelAnalytic1506.eventually_logW B, eventually_ge_atTop (2 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))] with x hx hx2 hLL
  change 1 ≤ Real.log (Real.log x) at hLL
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hWpos : 0 < W B x := by linarith [hx.1]
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogW : Real.log (W B x+1) ≤ 2*M*Real.log (Real.log x) := by
    have hh := Real.log_le_log (by linarith : 0 < W B x+1)
      (by linarith [hx.1] : W B x+1 ≤ 2*W B x)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hWpos)] at hh
    rw [show Real.log (W B x) = M * Real.log (Real.log x) by
      exact Real.log_rpow hL _] at hh
    nlinarith
  have hbase : Real.log (Real.log x) ≤ startL F x := by
    dsimp [startL]
    nlinarith
  have hwl : Real.log (Real.log x) ≤ wLastL N F x :=
    hbase.trans (start_le_w N (by dsimp [startL]; positivity) (Fin.last N))
  have hc : cW B x ≤ K0 * Real.log (W B x+1) :=
    ModuliModelAnalytic1506.cW_upper C hC hb hx.1
  calc
    cW B x ≤ K0 * (2*M*Real.log (Real.log x)) :=
      hc.trans (mul_le_mul_of_nonneg_left hlogW hK0.le)
    _ ≤ K0*(2*M)*wLastL N F x := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hwl
        (mul_nonneg hK0.le (by linarith : 0 ≤ 2*M))

lemma eventually_slice_size (N : ℕ) {F c : ℝ} (hF : 0 < F) (hc : 0 < c) (y0 : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 < wLastL N F x ∧
      ∀ y : ℝ, Real.exp (wLastL N F x) ≤ y →
        y0 ≤ y ∧ wLastL N F x ≤ c*y/4 := by
  filter_upwards [(wLast_tendsto N hF).eventually
    (eventually_ge_atTop (max 1 (max (8/c) (Real.log (max 2 y0)))))] with x hx
  have hw1 : 1 ≤ wLastL N F x := (le_max_left _ _).trans hx
  have hwc : 8/c ≤ wLastL N F x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hwy : Real.log (max 2 y0) ≤ wLastL N F x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  refine ⟨by linarith, fun y hy => ⟨?_, ?_⟩⟩
  · have he := Real.exp_le_exp.mpr hwy
    rw [Real.exp_log (by positivity : (0 : ℝ) < max 2 y0)] at he
    exact (le_max_right _ _).trans (he.trans hy)
  · have hwpos : 0 ≤ wLastL N F x := by linarith
    have hquad := Real.quadratic_le_exp_of_nonneg hwpos
    have hmul := (div_le_iff₀ hc).mp hwc
    have hquadC := mul_le_mul_of_nonneg_left (hquad.trans hy) hc.le
    nlinarith [sq_nonneg (wLastL N F x), mul_nonneg hwpos (by nlinarith : 0 ≤ c*wLastL N F x-8)]

lemma slice_count_lower {ν : ℤ} {N : ℕ} {F x c : ℝ} {h a : ℕ}
    (hf : SliceL ν N F x h a) (hc : 0 < c) (hw : 0 < wLastL N F x)
    (hdy : c*y1 ν h a x / Real.log (y1 ν h a x) ≤ (Moduli.dyadicCount (y1 ν h a x) : ℝ))
    (hlarge : wLastL N F x ≤ c*y1 ν h a x/4) :
    c*(Y0L N F x/(a : ℝ))/(8*wLastL N F x) ≤
      ((lastPrimesL ν N F x h a).card : ℝ) := by
  have hy : 2 ≤ y1 ν h a x := hf.2.1
  have hypos : 0 < y1 ν h a x := by linarith
  have hgap := slice_gap hf
  have hyy : y1 ν h a x ≤ y2 ν h a x := by linarith
  have hlog : 0 < Real.log (y1 ν h a x) := Real.log_pos (by linarith)
  have hlogU : Real.log (y1 ν h a x) ≤ 2*wLastL N F x :=
    (Real.log_le_log hypos hyy).trans hf.2.2.2.1
  have hcard := dyadic_card_le hy hgap _ hf.2.2.2.2.2.2.2
  have hcardR : (Moduli.dyadicCount (y1 ν h a x) : ℝ) ≤ (lastPrimesL ν N F x h a).card + 1 := by exact_mod_cast hcard
  have hcdy := hdy.trans hcardR
  have hmul := (div_le_iff₀ hlog).mp hcdy
  have hprod := mul_le_mul_of_nonneg_left hlogU
    (by positivity : (0 : ℝ) ≤ (lastPrimesL ν N F x h a).card+1)
  have hyT : Y0L N F x/(a : ℝ)/2 ≤ y1 ν h a x := by
    convert hf.2.2.2.2.1 using 1; ring
  apply (div_le_iff₀ (by positivity : 0 < 8*wLastL N F x)).mpr
  nlinarith

lemma error_bound {E K c w q v T Cw : ℝ}
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hc : 0 < c) (hw : 0 < w)
    (hq : w ≤ q) (hv : 0 ≤ v) (hT : 0 ≤ T) (hvT : v ≤ 5*T)
    (hcW : Cw ≤ K*w) (hlarge : 160*E*K/c ≤ w) :
    E*Cw*v/q^3 ≤ c*T/(32*w) := by
  have hqp : 0 < q := hw.trans_le hq
  have hnum : E*Cw*v ≤ E*(K*w)*(5*T) := by
    calc
      _ ≤ E*(K*w)*v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcW hE) hv
      _ ≤ _ := mul_le_mul_of_nonneg_left hvT (by positivity)
  have hden : w^3 ≤ q^3 := by gcongr
  have hfirst : E*Cw*v/q^3 ≤ E*(K*w)*(5*T)/w^3 :=
    (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  apply hfirst.trans
  have hmul := (div_le_iff₀ hc).mp hlarge
  apply (div_le_div_iff₀ (by positivity : 0 < w^3) (by positivity : 0 < 32*w)).mpr
  have hcert := mul_nonneg hT (mul_nonneg (sq_nonneg w)
    (by nlinarith only [hmul] : 0 ≤ c*w-160*E*K))
  exact ModuliLowCertificates1539.error_polynomial c T w E K
    (by simpa only [mul_assoc] using hcert)

lemma slice_lower {ν : ℤ} {N : ℕ} {B F x c E K : ℝ} {h a : ℕ}
    (hf : SliceL ν N F x h a) (hc : 0 < c) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hw : 0 < wLastL N F x)
    (hdy : c*y1 ν h a x / Real.log (y1 ν h a x) ≤ (Moduli.dyadicCount (y1 ν h a x) : ℝ))
    (hlarge : wLastL N F x ≤ c*y1 ν h a x/4)
    (hcW : cW B x ≤ K*wLastL N F x) (hsmall : 160*E*K/c ≤ wLastL N F x)
    (hs : ((lastPrimesL ν N F x h a).card : ℝ)/2 -
      E*cW B x*y2 ν h a x / Real.log (y2 ν h a x)^3 ≤ sliceModelL ν N B F x h a) :
    (c/32)/wLastL N F x * Y0L N F x * ((1 : ℝ)/a) ≤ sliceModelL ν N B F x h a := by
  let T := Y0L N F x/(a : ℝ)
  have hT : 0 ≤ T := (div_pos (Real.exp_pos _) (by exact_mod_cast hf.1)).le
  have hgap := slice_gap hf
  have hypos : 0 < y2 ν h a x := by linarith [hf.2.1]
  have hlog : wLastL N F x ≤ Real.log (y2 ν h a x) :=
    hf.2.2.1.trans (Real.log_le_log (by linarith [hf.2.1]) (by linarith [hf.2.1]))
  have hyv : y2 ν h a x ≤ 5*T := by
    convert hf.2.2.2.2.2.1 using 1; dsimp [T]; ring
  have herr := error_bound hE hK hc hw hlog hypos.le hT hyv hcW hsmall
  have hcount := slice_count_lower hf hc hw hdy hlarge
  have hscale : c*T/(8*wLastL N F x)/2 - c*T/(32*wLastL N F x) =
      (c/32)/wLastL N F x * Y0L N F x * ((1 : ℝ)/a) := by dsimp [T]; ring
  rw [← hscale]
  linarith

lemma mass_lower {ν : ℤ} {N : ℕ} {B F x c : ℝ} {h : ℕ}
    (hc : 0 < c) (hF : 0 < F) (hLL : 0 < Real.log (Real.log x))
    (hb : ∀ i : Fin (N+1), (1/2 : ℝ) ≤ Moduli.Vsum 2 (wL N F x i))
    (hs : ∀ a : PrefixL N F x,
      (c/32)/wLastL N F x * Y0L N F x * ((1 : ℝ)/prefixProdL N F x a) ≤
        sliceModelL ν N B F x h (prefixProdL N F x a)) :
    (c*(1/2 : ℝ)^N/(32*F*16^N))*Y0L N F x/Real.log (Real.log x) ≤
      massL ν N B F x h := by
  have hY : 0 < Y0L N F x := Real.exp_pos _
  have hw : 0 < wLastL N F x := by dsimp [wLastL, wL, startL]; positivity
  have hsum : (c/32)/wLastL N F x*Y0L N F x*
      (∑ a : PrefixL N F x, (1 : ℝ)/prefixProdL N F x a) ≤ massL ν N B F x h := by
    rw [mass_split, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hs a
  have hpref := mul_le_mul_of_nonneg_left (prefix_sum_lower N F x hb)
    (by positivity : 0 ≤ (c/32)/wLastL N F x*Y0L N F x)
  have heq : (c/32)/wLastL N F x*Y0L N F x*(1/2 : ℝ)^N =
      (c*(1/2 : ℝ)^N/(32*F*16^N))*Y0L N F x/Real.log (Real.log x) := by
    dsimp [wLastL, wL, startL]
    have hcert := congrArg (fun t : ℝ => t / Real.log (Real.log x))
      (ModuliLowCertificates1539.coefficient c F (16^N) (Y0L N F x) ((1/2 : ℝ)^N))
    convert hcert using 1; ring
  exact heq ▸ hpref.trans hsum

set_option maxHeartbeats 800000 in
theorem model : ModuliLowPlan.ModelL := by
  intro hS hD hB B
  obtain ⟨F0, hsieve⟩ := hS B
  refine ⟨max F0 1, ?_⟩
  intro N F hF ν hν
  have hF1 : 1 ≤ F := (le_max_right _ _).trans hF
  have hFp : 0 < F := by linarith
  obtain ⟨E, xs, hE, hs⟩ := hsieve N F ((le_max_left _ _).trans hF) ν hν
  obtain ⟨c, hc, y0, hdy⟩ := hD
  obtain ⟨K, hK, hcW⟩ := eventually_cW_bound B N hF1 hB
  let m := c*(1/2 : ℝ)^N/(32*F*16^N)
  have hm : 0 < m := by dsimp [m]; positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      ∀ h ∈ moduliL ν N F x, m*Y0L N F x/Real.log (Real.log x) ≤ massL ν N B F x h := by
    filter_upwards [eventually_ge_atTop xs, eventually_bands_lower N hFp hB, hcW,
      eventually_slice_size N hFp hc y0,
      (wLast_tendsto N hFp).eventually (eventually_ge_atTop (160*E*K/c)),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
        (eventually_ge_atTop (1 : ℝ))] with x hxx hb hw hsz hsmall hLL h hh
    change 1 ≤ Real.log (Real.log x) at hLL
    apply mass_lower hc hFp (by linarith) hb
    intro a
    obtain ⟨hf, hlow⟩ := hs x hxx h hh a
    have hypos : 0 < y1 ν h (prefixProdL N F x a) x := by linarith [hf.2.1]
    have hexp : Real.exp (wLastL N F x) ≤ y1 ν h (prefixProdL N F x a) x := by
      have ht := Real.exp_le_exp.mpr hf.2.2.1
      simpa only [Real.exp_log hypos] using ht
    have hysize := hsz.2 _ hexp
    exact slice_lower hf hc hE hK hsz.1 (hdy _ hysize.1) hysize.2 hw hsmall hlow
  obtain ⟨xm, hxm⟩ := eventually_atTop.1 hev
  exact ⟨m, xm, hm, hxm⟩

end ModuliLowModel1539
