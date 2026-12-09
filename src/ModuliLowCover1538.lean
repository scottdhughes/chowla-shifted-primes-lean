import ModuliLowPlan
import ModuliLowAux1533
import ModuliAuxScale

/-! Draft proof against ModuliLowPlan SHA256 b1cd8b8d3fc0e33d1245f48700c4097d8122de4819eecd40b6ceffe634e989f8.
No statement is frozen and no gate submission is made by this file. -/
namespace ModuliLowCover1538
open Finset Filter ModuliLowPlan

lemma delta_nonneg (N : ℕ) {F : ℝ} (hF : 0 ≤ F) : 0 ≤ deltaL N F := by
  have hpow : (1 : ℝ) ≤ 16 ^ (N+1) := one_le_pow₀ (by norm_num)
  unfold deltaL
  positivity

lemma Y0_eq (N : ℕ) (F : ℝ) {x : ℝ} (hx : 1 < x) :
    Y0L N F x = ModuliLowAux1533.Y (deltaL N F) x := by
  have hs : (∑ i : Fin (N+1), (16 : ℝ)^i.val) = (16^(N+1)-1)/15 := by
    rw [Fin.sum_univ_eq_sum_range]
    have h := geom_sum_mul (16 : ℝ) (N+1)
    norm_num at h
    linarith
  unfold Y0L sigmaL wL startL ModuliLowAux1533.Y
  rw [← Finset.mul_sum, hs]
  rw [Real.rpow_def_of_pos (Real.log_pos hx)]
  congr 1
  unfold deltaL
  ring

lemma phi_eq (N : ℕ) (F : ℝ) {x : ℝ} (hx : 1 < x) :
    phiL N F x = ModuliLowAux1533.scale (deltaL N F) x := by
  unfold phiL ModuliLowAux1533.scale
  rw [Y0_eq N F hx]

/-- Parity repair may halve the original modulus, so use the quarter-scale interval. -/
lemma eventually_log_compare_quarter {delta : ℝ} (hd : 0 ≤ delta) :
    ∀ᶠ x : ℝ in atTop, ∀ h : ℝ,
      ModuliLowAux1533.scale delta x / 4 < h →
      h ≤ ModuliLowAux1533.scale delta x →
      0 < Real.log x ∧ Real.log x / 2 ≤ Real.log h ∧ Real.log h ≤ Real.log x := by
  filter_upwards [ModuliLowAux1533.eventually_logY_le delta (by norm_num : (0 : ℝ)<1/4),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*Real.log 4)),
    eventually_ge_atTop (Real.exp 1)] with x hsmall hlarge hx h hlo hhi
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx
  have hp : 0 < ModuliLowAux1533.scale delta x :=
    div_pos hx0 (ModuliLowAux1533.Y_pos delta hx1)
  have hh0 : 0 < h := by linarith
  have hlog : Real.log (ModuliLowAux1533.scale delta x / 4) < Real.log h :=
    Real.log_lt_log (by positivity) hlo
  rw [Real.log_div hp.ne' (by norm_num),
    ModuliLowAux1533.scale_eq_exp delta hx1, Real.log_exp] at hlog
  exact ⟨Real.log_pos hx1, by linarith,
    Real.log_le_log hh0 (hhi.trans (ModuliLowAux1533.scale_le_self hd hx))⟩

open ModuliLowAux1533 in
lemma eventually_exponents_quarter {delta m : ℝ} (hd : 0 ≤ delta) (hm : 0 < m) :
    ∀ᶠ x : ℝ in atTop, ∀ h : ℝ,
      scale delta x / 4 < h → h ≤ scale delta x →
      8 * Real.log x ^ delta ≤ Real.log h ^ (delta+1) ∧
      Real.log h ^ (delta-2) ≤ m * Real.log x ^ (delta-1) / Real.log (Real.log x) := by
  let c1 : ℝ := (1/2 : ℝ)^(delta+1)
  let c2 : ℝ := max 1 ((1/2 : ℝ)^(delta-2))
  have hc1 : 0 < c1 := Real.rpow_pos_of_pos (by norm_num) _
  filter_upwards [eventually_log_compare_quarter hd,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8/c1)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_mul_log_le (c2/m) (by norm_num : (0 : ℝ)<1))]
      with x hcomp hLlarge hL1 hbudget h hlo hhi
  obtain ⟨hL, hhalf, hupper⟩ := hcomp h hlo hhi
  have hlogL : 0 < Real.log (Real.log x) := Real.log_pos hL1
  have hc : 8 ≤ c1 * Real.log x := by
    simpa only [mul_comm] using (div_le_iff₀ hc1).mp hLlarge
  constructor
  · calc
      8 * Real.log x ^ delta ≤ (c1 * Real.log x) * Real.log x ^ delta :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hL.le _)
      _ = c1 * Real.log x ^ (delta+1) := by rw [Real.rpow_add hL]; simp; ring
      _ = (Real.log x / 2) ^ (delta+1) := by
        rw [show Real.log x / 2 = (1/2 : ℝ) * Real.log x by ring,
          Real.mul_rpow (by norm_num) hL.le]
      _ ≤ Real.log h ^ (delta+1) := Real.rpow_le_rpow (by positivity) hhalf (by linarith)
  · have hb : c2 * Real.log (Real.log x) ≤ m * Real.log x := by
      have hh := mul_le_mul_of_nonneg_left hbudget hm.le
      have he : m * ((c2/m) * Real.log (Real.log x)) = c2 * Real.log (Real.log x) := by
        field_simp
      simpa only [one_mul, he] using hh
    apply (le_div_iff₀ hlogL).mpr
    calc
      Real.log h ^ (delta-2) * Real.log (Real.log x) ≤
          (c2 * Real.log x ^ (delta-2)) * Real.log (Real.log x) :=
        mul_le_mul_of_nonneg_right (rpow_between_half hL hhalf hupper) hlogL.le
      _ = (c2 * Real.log (Real.log x)) * Real.log x ^ (delta-2) := by ring
      _ ≤ (m * Real.log x) * Real.log x ^ (delta-2) :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hL.le _)
      _ = m * Real.log x ^ (delta-1) := by
        rw [show delta-1 = (delta-2)+1 by ring, Real.rpow_add hL, Real.rpow_one]
        ring


lemma repair_mem_moduli {ν : ℤ} {N : ℕ} {F x : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (hc : h.Coprime ν.natAbs)
    (hlo : phiL N F x / 2 < ((ModuliAuxScale.repair ν h : ℕ) : ℝ))
    (hhi : ((ModuliAuxScale.repair ν h : ℕ) : ℝ) ≤ phiL N F x) :
    ModuliAuxScale.repair ν h ∈ moduliL ν N F x := by
  unfold moduliL
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_trans hh (ModuliAuxScale.repair_bounds ν h).1, Nat.le_floor hhi⟩, hlo,
    ModuliAuxScale.repair_coprime hc, ModuliAuxScale.repair_odd hc⟩

lemma primesAt_card_le_cnt {b : ℤ} {Cs x : ℝ} {h : ℕ}
    (hlo : (h : ℝ) ≤ x) (hhi : 2*x ≤ (h : ℝ) * Real.log (h : ℝ)^Cs) :
    (primesAt (-b) x (ModuliAuxScale.repair (-b) h)).card ≤ ModuliLow.cnt b Cs h := by
  apply Finset.card_le_card
  intro p hp
  simp only [primesAt, Finset.mem_filter, Finset.mem_Icc] at hp
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hpx : (p : ℝ) ≤ 2*x := by
    have hx0 : 0 ≤ 2*x := by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      linarith
    exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx0)
  exact ⟨⟨hp.1.1, Nat.le_floor (hpx.trans hhi)⟩, hp.2.1,
    by simpa using ModuliAuxScale.repair_residue hp.2.2.1,
    by exact_mod_cast hlo.trans_lt hp.2.2.2⟩

lemma mass_eq (N : ℕ) (F m : ℝ) {x : ℝ} (hx : 1 < x) :
    m * Y0L N F x / (Real.log x * Real.log (Real.log x)) =
      m * Real.log x ^ (deltaL N F - 1) / Real.log (Real.log x) := by
  rw [Y0_eq N F hx]
  unfold ModuliLowAux1533.Y
  rw [Real.rpow_sub (Real.log_pos hx), Real.rpow_one]
  ring

lemma good_transfer {N : ℕ} {F m x : ℝ} {b : ℤ} {h : ℕ}
    (hd : 0 ≤ deltaL N F) (hx : Real.exp 1 ≤ x)
    (hlo : phiL N F x / 2 < ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ))
    (hhi : ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) ≤ phiL N F x)
    (hpow : 8 * Real.log x ^ deltaL N F ≤ Real.log (h : ℝ) ^ (deltaL N F + 1))
    (hmass : Real.log (h : ℝ) ^ (deltaL N F - 2) ≤
      m * Real.log x ^ (deltaL N F - 1) / Real.log (Real.log x))
    (hgood : m * Y0L N F x / (Real.log x * Real.log (Real.log x)) ≤
      ((primesAt (-b) x (ModuliAuxScale.repair (-b) h)).card : ℝ)) :
    Real.log (h : ℝ) ^ (deltaL N F + 1 - 3) ≤ (ModuliLow.cnt b (deltaL N F + 1) h : ℝ) := by
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hx
  have hY : 0 < Y0L N F x := Real.exp_pos _
  have hr := ModuliAuxScale.repair_bounds (-b) h
  have hrlo : (h : ℝ) ≤ ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) := by exact_mod_cast hr.1
  have hrhi : ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hr.2
  have hhx : (h : ℝ) ≤ x := hrlo.trans (hhi.trans (by
    rw [phi_eq N F hx1]
    exact ModuliLowAux1533.scale_le_self hd hx))
  have hxh : x < 4 * Y0L N F x * (h : ℝ) := by
    have hdiv : x / Y0L N F x < 4*(h : ℝ) := by
      change x / Y0L N F x / 2 < _ at hlo
      linarith
    have hh := (div_lt_iff₀ hY).mp hdiv
    nlinarith
  have hupper : 2*x ≤ (h : ℝ) * Real.log (h : ℝ)^(deltaL N F + 1) := by
    have h8 : 8 * Y0L N F x ≤ Real.log (h : ℝ)^(deltaL N F + 1) := by
      simpa [Y0_eq N F hx1, ModuliLowAux1533.Y] using hpow
    have hm := mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
    nlinarith
  rw [show deltaL N F + 1 - 3 = deltaL N F - 2 by ring]
  have hg' : m * Real.log x ^ (deltaL N F - 1) / Real.log (Real.log x) ≤
      ((primesAt (-b) x (ModuliAuxScale.repair (-b) h)).card : ℝ) := by
    simpa only [mass_eq N F m hx1] using hgood
  exact hmass.trans (hg'.trans (Nat.cast_le.mpr (primesAt_card_le_cnt hhx hupper)))


/-- The covering estimate needs only A >= 0 and F >= 0; the shift may even be zero. -/
theorem cover_nonneg (A : ℝ) (hA : 0 ≤ A) (N : ℕ) (F : ℝ) (hF : 0 ≤ F)
    (b : ℤ) (m C1 x1 : ℝ) (hm : 0 < m)
    (hscale₀ : ∀ x : ℝ, x1 ≤ x → ((lowSet (-b) N F m x).card : ℝ) ≤
      C1 * phiL N F x * Real.log x ^ (-A - 1)) :
    ∃ C H0 : ℝ, ∀ H : ℝ, H0 ≤ H →
      ((ModuliLow.exc b (deltaL N F + 1) H).card : ℝ) ≤ C * H * Real.log H ^ (-A) := by
  classical
  have hd : 0 ≤ deltaL N F := delta_nonneg N hF
  let C : ℝ := max C1 0
  have hC : 0 ≤ C := le_max_right _ _
  obtain ⟨x2, hx2⟩ := eventually_atTop.mp (eventually_exponents_quarter hd hm)
  obtain ⟨x3, hx3⟩ := eventually_atTop.mp (eventually_log_compare_quarter hd)
  let x0 : ℝ := max (max x1 x2) (max x3 (Real.exp 1))
  have hx01 : x1 ≤ x0 := (le_max_left _ _).trans (le_max_left _ _)
  have hx02 : x2 ≤ x0 := (le_max_right _ _).trans (le_max_left _ _)
  have hx03 : x3 ≤ x0 := (le_max_left _ _).trans (le_max_right _ _)
  have hx0e : Real.exp 1 ≤ x0 := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨u1, hu1⟩ := eventually_atTop.mp (ModuliLowAux1533.eventually_cover hd x0)
  let u0 : ℝ := max u1 1
  have hu0 : 1 ≤ u0 := le_max_right _ _
  have he0 : -A - 1 ≤ 0 := by linarith
  obtain ⟨H1, hH1⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨1 + 80 * C * (1 / 2 : ℝ) ^ (-A - 1), max (max (u0 ^ 2) H1) 3, ?_⟩
  intro H hH
  have hHu : u0 ^ 2 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHH1 : H1 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH3 : 3 ≤ H := le_trans (le_trans (le_max_right _ _) le_rfl) hH
  have hH0 : 0 < H := by linarith
  have hlogH : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hH0]
    linarith [Real.exp_one_lt_three]
  have hsq0 : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  have hu0sq : u0 ≤ Real.sqrt H := (Real.le_sqrt (by linarith) hH0.le).mpr hHu
  have hLA : Real.log H ^ A ≤ Real.sqrt H := by
    have h1 := hH1 H hHH1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_nonneg (Real.rpow_nonneg hH0.le _)] at h1
    rwa [Real.sqrt_eq_rpow]
  set E := ModuliLow.exc b (deltaL N F + 1) H with hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := E)
    (fun h : ℕ => (h : ℝ) < Real.sqrt H)
  have hsmall : ((E.filter (fun h : ℕ => (h : ℝ) < Real.sqrt H)).card : ℝ) ≤ Real.sqrt H := by
    have hsub : E.filter (fun h : ℕ => (h : ℝ) < Real.sqrt H) ⊆ Icc 1 ⌊Real.sqrt H⌋₊ := by
      intro h hmem
      rw [Finset.mem_filter] at hmem
      obtain ⟨hE', hlt⟩ := hmem
      rw [hE, ModuliLow.exc, Finset.mem_filter, Finset.mem_Icc] at hE'
      rw [Finset.mem_Icc]
      exact ⟨hE'.1.1, Nat.le_floor hlt.le⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    calc ((E.filter (fun h : ℕ => (h : ℝ) < Real.sqrt H)).card : ℝ)
        ≤ (⌊Real.sqrt H⌋₊ : ℝ) := by exact_mod_cast hc
      _ ≤ Real.sqrt H := Nat.floor_le hsq0.le
  have hsmall' : Real.sqrt H ≤ H * Real.log H ^ (-A) := by
    have hLApos : 0 < Real.log H ^ A := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.rpow_neg (by linarith)]
    calc Real.sqrt H = H / Real.sqrt H := (Real.div_sqrt).symm
      _ ≤ H / Real.log H ^ A := div_le_div_of_nonneg_left hH0.le hLApos hLA
      _ = H * (Real.log H ^ A)⁻¹ := by rw [div_eq_mul_inv]
  set M : ℕ := ⌊4 * Real.log H⌋₊ with hM
  set J : Finset ℕ := (range (M + 1)).filter (fun j => x0 ≤ (2 : ℝ) ^ j ∧
      phiL N F ((2 : ℝ) ^ j) ≤ 4 * H ∧ Real.sqrt H ≤ phiL N F ((2 : ℝ) ^ j)) with hJ
  set Eb := E.filter (fun h : ℕ => ¬ (h : ℝ) < Real.sqrt H) with hEb
  have hmaps : ∀ h ∈ Eb, ModuliAuxScale.repair (-b) h ∈
      J.biUnion (fun j => lowSet (-b) N F m ((2 : ℝ) ^ j)) := by
    intro h hmem
    rw [hEb, Finset.mem_filter] at hmem
    obtain ⟨hE', hge⟩ := hmem
    rw [not_lt] at hge
    rw [hE, ModuliLow.exc, Finset.mem_filter, Finset.mem_Icc] at hE'
    obtain ⟨⟨h1, hhH⟩, hcop, hbad⟩ := hE'
    have hcop' : h.Coprime (-b).natAbs := by rwa [Int.natAbs_neg]
    have hrb := ModuliAuxScale.repair_bounds (-b) h
    have hmh : (h : ℝ) ≤ ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) := by exact_mod_cast hrb.1
    have hm2h : ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) ≤ 2 * h := by exact_mod_cast hrb.2
    have hhHr : (h : ℝ) ≤ H := le_trans (by exact_mod_cast hhH) (Nat.floor_le hH0.le)
    have hmu0 : u0 ≤ ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) :=
      le_trans hu0sq (le_trans hge hmh)
    obtain ⟨j, hxj, hlo, hhi⟩ := hu1 _ ((le_max_left _ _).trans hmu0)
    have hxje : Real.exp 1 ≤ (2 : ℝ)^j := hx0e.trans hxj
    have hxj1 : 1 < (2 : ℝ)^j := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hxje
    have hquarter : ModuliLowAux1533.scale (deltaL N F) ((2 : ℝ)^j) / 4 < (h : ℝ) := by
      linarith
    have hupper : (h : ℝ) ≤ ModuliLowAux1533.scale (deltaL N F) ((2 : ℝ)^j) := hmh.trans hhi
    have hcomp := hx3 _ (hx03.trans hxj) _ hquarter hupper
    obtain ⟨hp1, hp2⟩ := hx2 _ (hx02.trans hxj) _ hquarter hupper
    rw [← phi_eq N F hxj1] at hlo hhi
    rw [Finset.mem_biUnion]
    refine ⟨j, ?_, ?_⟩
    · rw [hJ, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hxj, by linarith, le_trans hge (le_trans hmh hhi)⟩
      have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
      have hlogh : Real.log (h : ℝ) ≤ Real.log H := Real.log_le_log hh0 hhHr
      have hjlog : (j : ℝ) * Real.log 2 ≤ 2 * Real.log H := by
        rw [Real.log_pow] at hcomp
        linarith [hcomp.2.1]
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hjle : (j : ℝ) ≤ 4 * Real.log H := by nlinarith [Nat.cast_nonneg j (α := ℝ)]
      have := Nat.le_floor hjle
      omega
    · unfold lowSet
      rw [Finset.mem_filter]
      refine ⟨repair_mem_moduli h1 hcop' hlo hhi, ?_⟩
      by_contra hn
      have hg := good_transfer hd hxje hlo hhi hp1 hp2 (le_of_not_gt hn)
      exact (not_le_of_gt hbad) hg
  have hEb_card : (Eb.card : ℝ) ≤
      2 * ∑ j ∈ J, ((lowSet (-b) N F m ((2 : ℝ) ^ j)).card : ℝ) := by
    have h1 := Finset.card_le_mul_card_image_of_maps_to (f := ModuliAuxScale.repair (-b))
      hmaps 2 (fun m _ => ModuliAuxScale.repair_fiber_card (-b) Eb m)
    have h2 := Finset.card_biUnion_le (s := J) (t := fun j => lowSet (-b) N F m ((2 : ℝ) ^ j))
    have h3 : Eb.card ≤ 2 * ∑ j ∈ J, (lowSet (-b) N F m ((2 : ℝ) ^ j)).card :=
      le_trans h1 (Nat.mul_le_mul_left 2 h2)
    exact_mod_cast h3
  set B0 : ℝ := C * (4 * H) * ((1 / 2 : ℝ) * Real.log H) ^ (-A - 1) with hB0
  have hterm : ∀ j ∈ J, ((lowSet (-b) N F m ((2 : ℝ) ^ j)).card : ℝ) ≤ B0 := by
    intro j hj
    rw [hJ, Finset.mem_filter] at hj
    obtain ⟨-, hxj, hphi4, hsqphi⟩ := hj
    have hxje : Real.exp 1 ≤ (2 : ℝ)^j := hx0e.trans hxj
    have hxj1 : 1 < (2 : ℝ)^j := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hxje
    have hphix : phiL N F ((2 : ℝ)^j) ≤ (2 : ℝ)^j := by
      rw [phi_eq N F hxj1]
      exact ModuliLowAux1533.scale_le_self hd hxje
    have hphi0 : 0 ≤ phiL N F ((2 : ℝ)^j) := by unfold phiL Y0L; positivity
    have h1 : ((lowSet (-b) N F m ((2 : ℝ)^j)).card : ℝ) ≤
        C * phiL N F ((2 : ℝ)^j) * Real.log ((2 : ℝ)^j)^(-A-1) := by
      calc _ ≤ C1 * phiL N F ((2 : ℝ)^j) * Real.log ((2 : ℝ)^j)^(-A-1) :=
          hscale₀ _ (hx01.trans hxj)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C1 0) hphi0)
          (Real.rpow_nonneg (Real.log_pos hxj1).le _)
    have hlogj : (1 / 2 : ℝ) * Real.log H ≤ Real.log ((2 : ℝ) ^ j) := by
      have := Real.log_le_log hsq0 (le_trans hsqphi hphix)
      rw [Real.log_sqrt hH0.le] at this
      linarith
    have hpos : 0 < (1 / 2 : ℝ) * Real.log H := by linarith
    have hrp : Real.log ((2 : ℝ) ^ j) ^ (-A - 1) ≤
        ((1 / 2 : ℝ) * Real.log H) ^ (-A - 1) :=
      Real.rpow_le_rpow_of_nonpos hpos hlogj he0
    have hrp0 : 0 ≤ Real.log ((2 : ℝ) ^ j) ^ (-A - 1) :=
      Real.rpow_nonneg (by linarith) _
    calc ((lowSet (-b) N F m ((2 : ℝ) ^ j)).card : ℝ)
        ≤ C * phiL N F ((2 : ℝ) ^ j) * Real.log ((2 : ℝ) ^ j) ^ (-A - 1) := h1
      _ ≤ C * (4 * H) * Real.log ((2 : ℝ) ^ j) ^ (-A - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi4 hC) hrp0
      _ ≤ C * (4 * H) * ((1 / 2 : ℝ) * Real.log H) ^ (-A - 1) :=
          mul_le_mul_of_nonneg_left hrp (mul_nonneg hC (by linarith))
  have hsum : ∑ j ∈ J, ((lowSet (-b) N F m ((2 : ℝ) ^ j)).card : ℝ) ≤ J.card * B0 := by
    have := Finset.sum_le_card_nsmul J _ B0 hterm
    simpa [nsmul_eq_mul] using this
  have hJcard : (J.card : ℝ) ≤ 10 * Real.log H := by
    have h1 : J.card ≤ M + 1 := by
      calc J.card ≤ (range (M + 1)).card := Finset.card_filter_le _ _
        _ = M + 1 := Finset.card_range _
    have h2 : (M : ℝ) ≤ 4 * Real.log H := Nat.floor_le (by linarith)
    have h3 : (J.card : ℝ) ≤ M + 1 := by exact_mod_cast h1
    linarith
  have hB0pos : 0 ≤ B0 :=
    mul_nonneg (mul_nonneg hC (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have hbig : (Eb.card : ℝ) ≤
      80 * C * (1 / 2 : ℝ) ^ (-A - 1) * H * Real.log H ^ (-A) := by
    have hmulr : ((1 / 2 : ℝ) * Real.log H) ^ (-A - 1) =
        (1 / 2 : ℝ) ^ (-A - 1) * Real.log H ^ (-A - 1) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have hadd : Real.log H ^ (-A - 1 + 1) = Real.log H ^ (-A - 1) * Real.log H :=
      Real.rpow_add_one (by linarith) _
    calc (Eb.card : ℝ) ≤ 2 * (J.card * B0) := le_trans hEb_card (by linarith [hsum])
      _ ≤ 2 * ((10 * Real.log H) * B0) := by
          have := mul_le_mul_of_nonneg_right hJcard hB0pos
          linarith
      _ = 80 * C * (1 / 2 : ℝ) ^ (-A - 1) * H *
            (Real.log H ^ (-A - 1) * Real.log H) := by
          rw [hB0, hmulr]; ring
      _ = 80 * C * (1 / 2 : ℝ) ^ (-A - 1) * H * Real.log H ^ (-A - 1 + 1) := by rw [hadd]
      _ = 80 * C * (1 / 2 : ℝ) ^ (-A - 1) * H * Real.log H ^ (-A) := by congr 2; ring
  have htot : (E.card : ℝ) =
      ((E.filter (fun h : ℕ => (h : ℝ) < Real.sqrt H)).card : ℝ) + (Eb.card : ℝ) := by
    rw [hEb]; exact_mod_cast hsplit.symm
  rw [htot]
  calc ((E.filter (fun h : ℕ => (h : ℝ) < Real.sqrt H)).card : ℝ) + (Eb.card : ℝ)
      ≤ H * Real.log H ^ (-A) +
          80 * C * (1 / 2 : ℝ) ^ (-A - 1) * H * Real.log H ^ (-A) := by linarith
    _ = (1 + 80 * C * (1 / 2 : ℝ) ^ (-A - 1)) * H * Real.log H ^ (-A) := by ring

/-- Intermediate (iv), with exactly the audited draft's quantifiers. -/
theorem cover : ModuliLowPlan.CoverL := by
  intro A hA N F hF b _ m C1 x1 hm hscale
  exact cover_nonneg A hA.le N F (by linarith) b m C1 x1 hm hscale

end ModuliLowCover1538
