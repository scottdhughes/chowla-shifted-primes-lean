import ModuliPlan
import ModuliAuxScale

/-!
Proof of `ModuliPlan.Covering`, intermediate (v), node n26.

* `CoverBody` is `ModuliAuxScale.coverBody_local` (n29), imported unchanged.
* `ScaleBody → Moduli.ModuliBody` is proved here (`scale_to_moduli`):
 fix `b ≠ 0`, `A, κ > 0`, put `ν = -b`, take `N, C, xs` from `ScaleBody` and `u0` from
 `CoverBody` at the cutoff `xs`. For `H ≥ max (max (u0^2) H1) 3`, the exceptional `h < √H`
 number at most `√H ≤ H (log H)^(-A)`; every exceptional `h ≥ √H` has its parity repair
 `m = repair (-b) h ∈ {h, 2h}` in `scaleExc (-b) N κ (2^j)` for the `j` that `CoverBody`
 chooses for `u = m` (a scale prime for `m` would make `h` Good); those `j` satisfy
 `j ≤ 3 + 6 log H`, `phi (2^j) ≤ 4H` and `log 2^j ≥ (log H)/2`, and each `m` has at most two
 preimages. Total: `√H + 80 C (1/2)^(k-A-2) H (log H)^(k-A-1) ≤ (1 + 80 C (1/2)^(k-A-2)) H (log H)^(-A)`.
Fresh namespace; nothing frozen is restated.
-/

namespace CoveringF1510

open Finset Filter ModuliPlan

/-- A scale prime for the repaired modulus `repair (-b) h` is a `Good` prime for `h`. -/
lemma good_of_scaleGood {b : ℤ} {κ : ℝ} (hκ : 0 < κ) {N : ℕ} {h : ℕ} (hh : 1 ≤ h) {x : ℝ}
    (hu : 4 ≤ ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ))
    (hY : 8 * Y0 N κ x ≤
      Real.exp (Real.log (((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) / 2) ^ κ))
    (hg : ScaleGood (-b) N κ x (ModuliAuxScale.repair (-b) h)) : Moduli.Good b κ h := by
  obtain ⟨p, hp, hmod, -, -, hlt, hle⟩ := hg
  have hb := ModuliAuxScale.repair_bounds (-b) h
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · simpa using ModuliAuxScale.repair_residue hmod
  · exact lt_of_le_of_lt (by exact_mod_cast hb.1) hlt
  · set m : ℝ := ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) with hm
    have hm2 : m ≤ 2 * (h : ℝ) := by rw [hm]; exact_mod_cast hb.2
    have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
    have hlog0 : 0 ≤ Real.log (m / 2) := Real.log_nonneg (by linarith)
    have hlogle : Real.log (m / 2) ≤ Real.log h := Real.log_le_log (by linarith) (by linarith)
    have hexp : Real.exp (Real.log (m / 2) ^ κ) ≤ Real.exp (Real.log h ^ κ) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow hlog0 hlogle hκ.le)
    have hY0 := ModuliAuxScale.Y0_pos N κ x
    calc (p : ℝ) ≤ 4 * Y0 N κ x * m := hle
      _ ≤ 4 * Y0 N κ x * (2 * h) := by gcongr
      _ = (8 * Y0 N κ x) * h := by ring
      _ ≤ Real.exp (Real.log (m / 2) ^ κ) * h := by gcongr
      _ ≤ Real.exp (Real.log h ^ κ) * h := by gcongr
      _ = h * Real.exp (Real.log h ^ κ) := by ring

/-- The repaired modulus lies in the scale when it lies in `(phi/2, phi]`. -/
lemma repair_mem_moduli {ν : ℤ} {N : ℕ} {κ x : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (hc : h.Coprime ν.natAbs)
    (hlo : phi N κ x / 2 < ((ModuliAuxScale.repair ν h : ℕ) : ℝ))
    (hhi : ((ModuliAuxScale.repair ν h : ℕ) : ℝ) ≤ phi N κ x) :
    ModuliAuxScale.repair ν h ∈ moduli ν N κ x := by
  unfold moduli
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_trans hh (ModuliAuxScale.repair_bounds ν h).1, Nat.le_floor hhi⟩, hlo,
    ModuliAuxScale.repair_coprime hc, ModuliAuxScale.repair_odd hc⟩

/-- The counting half of (v): the exact one-scale count gives the target body. -/
theorem scale_to_moduli (hS : ScaleBody) : Moduli.ModuliBody := by
  classical
  intro b hb A κ hA hκ
  have hν0 : (-b) ≠ 0 := neg_ne_zero.mpr hb
  obtain ⟨N, C, xs, hC, -, hscale⟩ := hS (-b) hν0 A κ hA hκ
  obtain ⟨u0, hu0, hcov⟩ := ModuliAuxScale.coverBody_local N κ hκ xs
  choose! jF hjF using hcov
  have hk := ModuliAuxScale.k_le_tenth κ
  have he0 : k κ - A - 2 ≤ 0 := by linarith
  have hsave : k κ - A - 2 + 1 ≤ -A := by linarith
  obtain ⟨H1, hH1⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨1 + 80 * C * (1 / 2 : ℝ) ^ (k κ - A - 2), max (max (u0 ^ 2) H1) 3, ?_⟩
  intro H hH
  have hHu : u0 ^ 2 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHH1 : H1 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH3 : 3 ≤ H := le_trans (le_max_right _ _) hH
  have hH0 : 0 < H := by linarith
  have hlogH : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hH0]
    linarith [Real.exp_one_lt_three]
  have hsq0 : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  have hu0sq : u0 ≤ Real.sqrt H := (Real.le_sqrt (by linarith) hH0.le).mpr hHu
  -- (log H)^A ≤ √H
  have hLA : Real.log H ^ A ≤ Real.sqrt H := by
    have h1 := hH1 H hHH1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_nonneg (Real.rpow_nonneg hH0.le _)] at h1
    rwa [Real.sqrt_eq_rpow]
  set E := Moduli.exc b κ H with hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := E)
    (fun h : ℕ => (h : ℝ) < Real.sqrt H)
  -- the small moduli
  have hsmall : ((E.filter (fun h : ℕ => (h : ℝ) < Real.sqrt H)).card : ℝ) ≤ Real.sqrt H := by
    have hsub : E.filter (fun h : ℕ => (h : ℝ) < Real.sqrt H) ⊆ Icc 1 ⌊Real.sqrt H⌋₊ := by
      intro h hmem
      rw [Finset.mem_filter] at hmem
      obtain ⟨hE', hlt⟩ := hmem
      rw [hE, Moduli.exc, Finset.mem_filter, Finset.mem_Icc] at hE'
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
  -- the scales that occur
  set M : ℕ := ⌊3 + 6 * Real.log H⌋₊ with hM
  set J : Finset ℕ := (range (M + 1)).filter (fun j => xs ≤ (2 : ℝ) ^ j ∧
      phi N κ ((2 : ℝ) ^ j) ≤ 4 * H ∧ Real.sqrt H ≤ phi N κ ((2 : ℝ) ^ j)) with hJ
  set Eb := E.filter (fun h : ℕ => ¬ (h : ℝ) < Real.sqrt H) with hEb
  have hmaps : ∀ h ∈ Eb, ModuliAuxScale.repair (-b) h ∈
      J.biUnion (fun j => scaleExc (-b) N κ ((2 : ℝ) ^ j)) := by
    intro h hmem
    rw [hEb, Finset.mem_filter] at hmem
    obtain ⟨hE', hge⟩ := hmem
    rw [not_lt] at hge
    rw [hE, Moduli.exc, Finset.mem_filter, Finset.mem_Icc] at hE'
    obtain ⟨⟨h1, hhH⟩, hcop, hng⟩ := hE'
    have hcop' : h.Coprime (-b).natAbs := by rwa [Int.natAbs_neg]
    have hrb := ModuliAuxScale.repair_bounds (-b) h
    have hmh : (h : ℝ) ≤ ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) := by exact_mod_cast hrb.1
    have hm2h : ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) ≤ 2 * h := by exact_mod_cast hrb.2
    have hhHr : (h : ℝ) ≤ H := le_trans (by exact_mod_cast hhH) (Nat.floor_le hH0.le)
    have hmu0 : u0 ≤ ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) :=
      le_trans hu0sq (le_trans hge hmh)
    obtain ⟨hxsj, hlo, hhi, hcube, hY⟩ := hjF _ hmu0
    rw [Finset.mem_biUnion]
    refine ⟨jF ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ), ?_, ?_⟩
    · rw [hJ, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hxsj, by linarith, le_trans hge (le_trans hmh hhi)⟩
      have h8 : (2 : ℝ) ^ (jF ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ)) ≤ 8 * H ^ 3 := by
        calc (2 : ℝ) ^ (jF ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ))
            ≤ ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) ^ 3 := hcube
          _ ≤ (2 * H) ^ 3 := by gcongr; linarith
          _ = 8 * H ^ 3 := by ring
      have hlog := Real.log_le_log (by positivity) h8
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      simp only [Real.log_pow] at hlog
      have hl8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      rw [hl8] at hlog
      push_cast at hlog
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hjle : ((jF ((ModuliAuxScale.repair (-b) h : ℕ) : ℝ) : ℕ) : ℝ) ≤
          3 + 6 * Real.log H := by nlinarith
      have := Nat.le_floor hjle
      omega
    · unfold scaleExc
      rw [Finset.mem_filter]
      refine ⟨repair_mem_moduli h1 hcop' hlo hhi, ?_⟩
      intro hg
      exact hng (good_of_scaleGood hκ h1 (le_trans hu0 hmu0) hY hg)
  have hEb_card : (Eb.card : ℝ) ≤
      2 * ∑ j ∈ J, ((scaleExc (-b) N κ ((2 : ℝ) ^ j)).card : ℝ) := by
    have h1 := Finset.card_le_mul_card_image_of_maps_to (f := ModuliAuxScale.repair (-b))
      hmaps 2 (fun m _ => ModuliAuxScale.repair_fiber_card (-b) Eb m)
    have h2 := Finset.card_biUnion_le (s := J) (t := fun j => scaleExc (-b) N κ ((2 : ℝ) ^ j))
    have h3 : Eb.card ≤ 2 * ∑ j ∈ J, (scaleExc (-b) N κ ((2 : ℝ) ^ j)).card :=
      le_trans h1 (Nat.mul_le_mul_left 2 h2)
    exact_mod_cast h3
  -- one bound for every scale that occurs
  set B0 : ℝ := C * (4 * H) * ((1 / 2 : ℝ) * Real.log H) ^ (k κ - A - 2) with hB0
  have hterm : ∀ j ∈ J, ((scaleExc (-b) N κ ((2 : ℝ) ^ j)).card : ℝ) ≤ B0 := by
    intro j hj
    rw [hJ, Finset.mem_filter] at hj
    obtain ⟨-, hxsj, hphi4, hsqphi⟩ := hj
    have h1 := hscale ((2 : ℝ) ^ j) hxsj
    have hx1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hphix := ModuliAuxScale.phi_le_self N κ hx1
    have hlogj : (1 / 2 : ℝ) * Real.log H ≤ Real.log ((2 : ℝ) ^ j) := by
      have := Real.log_le_log hsq0 (le_trans hsqphi hphix)
      rw [Real.log_sqrt hH0.le] at this
      linarith
    have hpos : 0 < (1 / 2 : ℝ) * Real.log H := by linarith
    have hrp : Real.log ((2 : ℝ) ^ j) ^ (k κ - A - 2) ≤
        ((1 / 2 : ℝ) * Real.log H) ^ (k κ - A - 2) :=
      Real.rpow_le_rpow_of_nonpos hpos hlogj he0
    have hrp0 : 0 ≤ Real.log ((2 : ℝ) ^ j) ^ (k κ - A - 2) :=
      Real.rpow_nonneg (by linarith) _
    calc ((scaleExc (-b) N κ ((2 : ℝ) ^ j)).card : ℝ)
        ≤ C * phi N κ ((2 : ℝ) ^ j) * Real.log ((2 : ℝ) ^ j) ^ (k κ - A - 2) := h1
      _ ≤ C * (4 * H) * Real.log ((2 : ℝ) ^ j) ^ (k κ - A - 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi4 hC.le) hrp0
      _ ≤ C * (4 * H) * ((1 / 2 : ℝ) * Real.log H) ^ (k κ - A - 2) :=
          mul_le_mul_of_nonneg_left hrp (mul_nonneg hC.le (by linarith))
  have hsum : ∑ j ∈ J, ((scaleExc (-b) N κ ((2 : ℝ) ^ j)).card : ℝ) ≤ J.card * B0 := by
    have := Finset.sum_le_card_nsmul J _ B0 hterm
    simpa [nsmul_eq_mul] using this
  have hJcard : (J.card : ℝ) ≤ 10 * Real.log H := by
    have h1 : J.card ≤ M + 1 := by
      calc J.card ≤ (range (M + 1)).card := Finset.card_filter_le _ _
        _ = M + 1 := Finset.card_range _
    have h2 : (M : ℝ) ≤ 3 + 6 * Real.log H := Nat.floor_le (by linarith)
    have h3 : (J.card : ℝ) ≤ M + 1 := by exact_mod_cast h1
    linarith
  have hB0pos : 0 ≤ B0 :=
    mul_nonneg (mul_nonneg hC.le (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have hbig : (Eb.card : ℝ) ≤
      80 * C * (1 / 2 : ℝ) ^ (k κ - A - 2) * H * Real.log H ^ (-A) := by
    have hmulr : ((1 / 2 : ℝ) * Real.log H) ^ (k κ - A - 2) =
        (1 / 2 : ℝ) ^ (k κ - A - 2) * Real.log H ^ (k κ - A - 2) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have hadd : Real.log H ^ (k κ - A - 2 + 1) = Real.log H ^ (k κ - A - 2) * Real.log H :=
      Real.rpow_add_one (by linarith) _
    have hexp : Real.log H ^ (k κ - A - 2 + 1) ≤ Real.log H ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hlogH hsave
    have hc0 : 0 ≤ 80 * C * (1 / 2 : ℝ) ^ (k κ - A - 2) * H :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
        (Real.rpow_nonneg (by norm_num) _)) hH0.le
    calc (Eb.card : ℝ) ≤ 2 * (J.card * B0) := le_trans hEb_card (by linarith [hsum])
      _ ≤ 2 * ((10 * Real.log H) * B0) := by
          have := mul_le_mul_of_nonneg_right hJcard hB0pos
          linarith
      _ = 80 * C * (1 / 2 : ℝ) ^ (k κ - A - 2) * H *
            (Real.log H ^ (k κ - A - 2) * Real.log H) := by
          rw [hB0, hmulr]; ring
      _ = 80 * C * (1 / 2 : ℝ) ^ (k κ - A - 2) * H * Real.log H ^ (k κ - A - 2 + 1) := by
          rw [hadd]
      _ ≤ 80 * C * (1 / 2 : ℝ) ^ (k κ - A - 2) * H * Real.log H ^ (-A) :=
          mul_le_mul_of_nonneg_left hexp hc0
  have htot : (E.card : ℝ) =
      ((E.filter (fun h : ℕ => (h : ℝ) < Real.sqrt H)).card : ℝ) + (Eb.card : ℝ) := by
    rw [hEb]; exact_mod_cast hsplit.symm
  rw [htot]
  calc ((E.filter (fun h : ℕ => (h : ℝ) < Real.sqrt H)).card : ℝ) + (Eb.card : ℝ)
      ≤ H * Real.log H ^ (-A) +
          80 * C * (1 / 2 : ℝ) ^ (k κ - A - 2) * H * Real.log H ^ (-A) := by linarith
    _ = (1 + 80 * C * (1 / 2 : ℝ) ^ (k κ - A - 2)) * H * Real.log H ^ (-A) := by ring

/-- Intermediate (v), node n26. -/
theorem covering : ModuliPlan.Covering :=
  ⟨ModuliAuxScale.coverBody_local, scale_to_moduli⟩

end CoveringF1510
