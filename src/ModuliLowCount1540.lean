import ModuliLowPlan
import ModuliAuxClassical

/-! proof module, unit. DRAFT Lean proof of intermediate (iii) `ModuliLowPlan.CountL` against the
DRAFT plan n14 (`ModuliLowPlan.lean`, sha256 b1cd8b8d3fc0e33d1245f48700c4097d8122de4819eecd40b6ceffe634e989f8),
used unchanged under its own module name. Fresh namespace `ModuliLowCount1540`.

Imports: `ModuliLowPlan` (closure: `ModuliLowDefs`, `FundLemmaDefs`, `ModuliDefs`, `BVDefs`, `ModuliPlan`) and the
unchanged pack file `ModuliAuxClassical` of moduli_pack (only `ModuliAux.properPrimePowers` and `ModuliAux.L3_real`).

Route, step (9): `B` from `LowIn` at `A + 2`; `c = 2`, `θ = 1/4`, `κ = 1/10`; `K0 = N + 1` and `C♭0` from `LowIn`;
`F0` from `ModelBodyL` at `B`; `F = max (max C♭0 F0) 1`, chosen BEFORE `ν`; then `C1, x0` from `LowIn` at
`C♭ = F` and `ν`, and `m0, x2` from `ModelBodyL` at `N, F, ν`. The admissibility of the start `F log L` and of the
bands `F log L · 16^i` is checked below for `x` large (`ev_params`). The exceptional moduli of the height `x` lie in
`E1 ∪ E2`: `E1` = large `‖S_h(Λ - Λ_W)‖` (counted by `LowIn`), `E2` = some value `a h - ν ∈ (x, 2x]` is a proper prime
power (counted by the injection `(a, p^j) ↦ h`). For every other `h`, `S_h(Λ)` is a sum of `log p ≤ 2 log x` over
PRIMES `p = a h - ν`, distinct for distinct `a`, so `h` has at least `(m0/4) Y0 / (L log L)` primes `p ≡ -ν (mod h)`
in `(x, 2x]`. -/

namespace ModuliLowCount1540

open Finset Filter ModuliLowPlan

/-! ## 1. Growth comparisons -/

lemma ev_mul_log_le_rpow {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * Real.log t ≤ t ^ a := by
  have h := ((isLittleO_log_rpow_atTop ha).const_mul_left C).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg ht0 a)] using
    le_trans (le_abs_self (C * Real.log t)) ht

lemma ev_log {P : ℝ → Prop} (hP : ∀ᶠ t : ℝ in atTop, P t) :
    ∀ᶠ x : ℝ in atTop, P (Real.log x) :=
  Real.tendsto_log_atTop.eventually hP

/-! ## 2. Bands, tuples and the parameters of the start `F log L` -/

/-- The tuple type of `Sh (N+1) 2 (wL N F x)`. -/
abbrev Tup (N : ℕ) (F x : ℝ) : Type := (i : Fin (N+1)) → {p : ℕ // p ∈ Moduli.band 2 (wL N F x i)}

lemma band_bounds {c w0 : ℝ} {p : ℕ} (hp : p ∈ Moduli.band c w0) :
    Real.exp w0 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w0) := by
  obtain ⟨hr, -, hlt⟩ := Finset.mem_filter.mp hp
  refine ⟨hlt, ?_⟩
  have h1 : p ≤ ⌊Real.exp (c * w0)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.exp_pos _).le)

lemma w_sep {N : ℕ} {F x : ℝ} (hw : 0 ≤ startL F x) {i j : Fin (N+1)} (hij : i < j) :
    2 * wL N F x i ≤ wL N F x j := by
  unfold wL
  have hlt : i.val + 1 ≤ j.val := hij
  have h1 : (16 : ℝ) ^ (i.val + 1) ≤ 16 ^ j.val := pow_le_pow_right₀ (by norm_num) hlt
  rw [pow_succ] at h1
  have h16 : (0 : ℝ) < 16 ^ i.val := pow_pos (by norm_num) _
  nlinarith [mul_nonneg hw (sub_nonneg.mpr h1), mul_nonneg hw h16.le]

lemma bands_disjoint {N : ℕ} {F x : ℝ} (hw : 0 ≤ startL F x) (i j : Fin (N+1)) (hij : i ≠ j) :
    Disjoint (Moduli.band 2 (wL N F x i)) (Moduli.band 2 (wL N F x j)) := by
  have key : ∀ i j : Fin (N+1), i < j →
      Disjoint (Moduli.band 2 (wL N F x i)) (Moduli.band 2 (wL N F x j)) := by
    intro i j hlt
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := (band_bounds hpi).2
    have h2 := (band_bounds hpj).1
    have h3 : Real.exp (2 * wL N F x i) ≤ Real.exp (wL N F x j) := Real.exp_le_exp.mpr (w_sep hw hlt)
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

lemma prod_injective {N : ℕ} {F x : ℝ} (hw : 0 ≤ startL F x) :
    Function.Injective (fun a : Tup N F x => ∏ i, (a i).1) := by
  classical
  intro a a' heq
  simp only at heq
  funext i
  apply Subtype.ext
  have hpi : (a i).1.Prime := (Finset.mem_filter.mp (a i).2).2.1
  have hd : (a i).1 ∣ ∏ j, (a' j).1 := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun j => (a j).1) (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := (hpi.prime.dvd_finsetProd_iff (fun j => (a' j).1)).mp hd
  have hpj' : (a' j).1.Prime := (Finset.mem_filter.mp (a' j).2).2.1
  have hpj : (a i).1 = (a' j).1 := (Nat.prime_dvd_prime_iff_eq hpi hpj').mp hj
  have hij : i = j := by
    by_contra hne
    exact (Finset.disjoint_left.mp (bands_disjoint hw i j hne)) (a i).2 (hpj.symm ▸ (a' j).2)
  subst hij
  exact hpj

lemma one_le_Y0L {N : ℕ} {F x : ℝ} (hw : 0 ≤ startL F x) : 1 ≤ Y0L N F x := by
  unfold Y0L
  apply Real.one_le_exp
  apply mul_nonneg (by norm_num)
  unfold sigmaL wL
  exact Finset.sum_nonneg fun i _ => mul_nonneg hw (by positivity)

/-- For `x` large the data `w1 = F log L`, `w = wL N F x`, `wc = W B x` are admissible in `LowIn` at
`c = 2`, `θ = 1/4`, `κ = 1/10`, and `log log x > 0`, `x ≥ 2`, `F log L ≥ 0`. -/
lemma ev_params (N : ℕ) (F B : ℝ) (hF : 0 < F) :
    ∀ᶠ x : ℝ in atTop,
      F * Real.log (Real.log x) ≤ Real.log x ^ (1 / 10 : ℝ) ∧
      (∀ i : Fin (N+1), 2 * wL N F x i ≤ Real.log x ^ (1 / 4 : ℝ)) ∧
      Real.log x ^ B ≤ ModuliPlan.W B x ∧
      ModuliPlan.W B x ≤ Real.exp (Real.log x ^ (1 - 1 / 10 : ℝ)) ∧
      0 < Real.log (Real.log x) ∧ 2 ≤ x ∧ 0 ≤ startL F x := by
  filter_upwards [ev_log (ev_mul_log_le_rpow (by norm_num : (0 : ℝ) < 1 / 10) F),
    ev_log (ev_mul_log_le_rpow (by norm_num : (0 : ℝ) < 1 / 4) (2 * F * 16 ^ N)),
    ev_log (ev_mul_log_le_rpow (by norm_num : (0 : ℝ) < 1 - 1 / 10) (max B 1)),
    ev_log (eventually_gt_atTop (1 : ℝ)), eventually_ge_atTop (2 : ℝ)] with x h1 h2 h3 hL hx2
  have hLpos : 0 < Real.log x := by linarith
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hL
  have hw : 0 ≤ startL F x := mul_nonneg hF.le hLL.le
  refine ⟨h1, ?_, ?_, ?_, hLL, hx2, hw⟩
  · intro i
    have hi : (16 : ℝ) ^ i.val ≤ 16 ^ N := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)
    have hw' : 0 ≤ F * Real.log (Real.log x) := hw
    unfold wL startL
    calc 2 * (F * Real.log (Real.log x) * 16 ^ i.val)
        ≤ 2 * (F * Real.log (Real.log x) * 16 ^ N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hw') (by norm_num)
      _ = 2 * F * 16 ^ N * Real.log (Real.log x) := by ring
      _ ≤ _ := h2
  · exact Real.rpow_le_rpow_of_exponent_le hL.le (le_max_left _ _)
  · unfold ModuliPlan.W
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.mpr
    linarith [h3]

/-! ## 3. `S_h` of a real function, and linearity -/

lemma Sh_sub' (K : ℕ) (c : ℝ) (w : Fin K → ℝ) (G₁ G₂ : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ) :
    Moduli.Sh K c w (fun n => G₁ n - G₂ n) ν x h =
      Moduli.Sh K c w G₁ ν x h - Moduli.Sh K c w G₂ ν x h := by
  classical
  unfold Moduli.Sh
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

open Classical in
/-- The real sum behind `S_h` of a real function. -/
noncomputable def realSh (K : ℕ) (c : ℝ) (w : Fin K → ℝ) (G : ℕ → ℝ) (ν : ℤ) (x : ℝ) (h : ℕ) : ℝ :=
  ∑ a : (i : Fin K) → {p : ℕ // p ∈ Moduli.band c (w i)},
    if x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
        (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
      G (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat)
    else 0

lemma Sh_re (K : ℕ) (c : ℝ) (w : Fin K → ℝ) (G : ℕ → ℝ) (ν : ℤ) (x : ℝ) (h : ℕ) :
    (Moduli.Sh K c w (fun n => (G n : ℂ)) ν x h).re = realSh K c w G ν x h := by
  classical
  unfold Moduli.Sh realSh
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

/-! ## 4. One modulus: from the Λ-mass to many primes -/

/-- If `Re S_h(Λ_W) ≥ m0 Y0 / log L`, `‖S_h(Λ - Λ_W)‖ < (m0/2) Y0 / log L` and no value `a h - ν ∈ (x, 2x]` is a
proper prime power, then `h` has at least `(m0/4) Y0 / (L log L)` primes `p ≡ -ν (mod h)` in `(x, 2x]`. -/
theorem primes_of_mass {ν : ℤ} {N : ℕ} {B F x m0 : ℝ} {h : ℕ}
    (hx2 : 2 ≤ x) (hLL : 0 < Real.log (Real.log x)) (hw : 0 ≤ startL F x) (hh1 : 1 ≤ h)
    (hmass : m0 * Y0L N F x / Real.log (Real.log x) ≤ massL ν N B F x h)
    (hE1 : ‖Moduli.Sh (N+1) 2 (wL N F x)
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ)) ν x h‖ <
        m0 / 2 * Y0L N F x / Real.log (Real.log x))
    (hE2 : ∀ a : Tup N F x,
      (x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
        (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x) →
      IsPrimePow (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) →
      Nat.Prime (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat)) :
    m0 / 4 * Y0L N F x / (Real.log x * Real.log (Real.log x)) ≤ ((primesAt ν x h).card : ℝ) := by
  classical
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  -- (a) Re S_h(Λ) > (m0/2) Y0 / log L
  have hsplit : Moduli.Sh (N+1) 2 (wL N F x)
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ)) ν x h =
      Moduli.Sh (N+1) 2 (wL N F x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ν x h -
      Moduli.Sh (N+1) 2 (wL N F x) (fun n => ((Moduli.Lw (ModuliPlan.W B x) n : ℝ) : ℂ)) ν x h := by
    rw [← Sh_sub']
    congr 1
    funext n
    push_cast
    ring
  have hre1 := Complex.re_le_norm (-(Moduli.Sh (N+1) 2 (wL N F x)
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ)) ν x h))
  rw [Complex.neg_re, norm_neg] at hre1
  have hre2 : (Moduli.Sh (N+1) 2 (wL N F x)
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ)) ν x h).re =
      realSh (N+1) 2 (wL N F x) (fun n => ArithmeticFunction.vonMangoldt n) ν x h - massL ν N B F x h := by
    rw [hsplit, Complex.sub_re, Sh_re]
    rfl
  have hM2 : m0 / 2 * Y0L N F x / Real.log (Real.log x) =
      (m0 * Y0L N F x / Real.log (Real.log x)) / 2 := by ring
  have hlowS : (m0 * Y0L N F x / Real.log (Real.log x)) / 2 <
      realSh (N+1) 2 (wL N F x) (fun n => ArithmeticFunction.vonMangoldt n) ν x h := by
    rw [hM2] at hE1
    linarith
  -- (b) Re S_h(Λ) ≤ log(2x) · #{a : a h - ν ∈ (x, 2x] prime}
  set T : Finset (Tup N F x) := (univ : Finset (Tup N F x)).filter (fun a =>
    (x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
      (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x) ∧
    Nat.Prime (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat)) with hT
  have hcastv : ∀ v : ℤ, x < (v : ℝ) → ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by
    intro v hv
    have hvpos : 0 ≤ v := by
      have : (0 : ℝ) < (v : ℝ) := by linarith
      exact_mod_cast this.le
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hvpos]
  have hb : realSh (N+1) 2 (wL N F x) (fun n => ArithmeticFunction.vonMangoldt n) ν x h ≤
      (T.card : ℝ) * Real.log (2 * x) := by
    rw [hT, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    unfold realSh
    apply Finset.sum_le_sum
    intro a _
    split_ifs with h1 h2 h2
    · rw [Nat.cast_one, one_mul]
      have hc := hcastv _ h1.1
      have hpos : (0 : ℝ) < ((((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat : ℕ) : ℝ) := by
        rw [hc]; linarith [h1.1]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log hpos (by rw [hc]; exact h1.2))
    · rw [Nat.cast_zero, zero_mul]
      have hnp : ¬ Nat.Prime (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) := fun hp => h2 ⟨h1, hp⟩
      have hz : ArithmeticFunction.vonMangoldt (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) = 0 := by
        by_contra hne
        exact hnp (hE2 a h1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne))
      exact hz.le
    · exact absurd h2.1 h1
    · simp
  -- (c) #{a : prime value} ≤ #primesAt, by a ↦ a h - ν
  have hc : T.card ≤ (primesAt ν x h).card := by
    apply Finset.card_le_card_of_injOn (fun a : Tup N F x => (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat))
    · intro a ha
      have ha' : a ∈ T := ha
      rw [hT, Finset.mem_filter] at ha'
      obtain ⟨-, ⟨hlo, hhi⟩, hp⟩ := ha'
      have hc := hcastv _ hlo
      have hvpos : 0 ≤ ((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν) := by
        have : (0 : ℝ) < ((((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν) : ℤ) : ℝ) := by linarith
        exact_mod_cast this.le
      show (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) ∈ primesAt ν x h
      unfold primesAt
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hp.one_lt.le, Nat.le_floor (by rw [hc]; exact hhi)⟩, hp, ?_, by rw [hc]; exact hlo⟩
      rw [Int.toNat_of_nonneg hvpos]
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd]
      exact ⟨((∏ i, (a i).1 : ℕ) : ℤ), by push_cast; ring⟩
    · intro a ha a' ha' heq
      have ha1 : a ∈ T := ha
      have ha1' : a' ∈ T := ha'
      rw [hT, Finset.mem_filter] at ha1 ha1'
      have hv1 : 0 ≤ ((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν) := by
        have : (0 : ℝ) < ((((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν) : ℤ) : ℝ) := by linarith [ha1.2.1.1]
        exact_mod_cast this.le
      have hv2 : 0 ≤ ((((∏ i, (a' i).1) * h : ℕ) : ℤ) - ν) := by
        have : (0 : ℝ) < ((((((∏ i, (a' i).1) * h : ℕ) : ℤ) - ν) : ℤ) : ℝ) := by linarith [ha1'.2.1.1]
        exact_mod_cast this.le
      have heq' : ((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν) = ((((∏ i, (a' i).1) * h : ℕ) : ℤ) - ν) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) heq
        simp only [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2] at this
        exact this
      have hnat : (∏ i, (a i).1) * h = (∏ i, (a' i).1) * h := by
        have : (((∏ i, (a i).1) * h : ℕ) : ℤ) = (((∏ i, (a' i).1) * h : ℕ) : ℤ) := by linarith
        exact_mod_cast this
      exact prod_injective hw (Nat.eq_of_mul_eq_mul_right hh1 hnat)
  -- (d) combine, with log(2x) ≤ 2 log x
  have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    linarith
  have hcR : (T.card : ℝ) ≤ ((primesAt ν x h).card : ℝ) := by exact_mod_cast hc
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hlog2x0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hfin : (m0 * Y0L N F x / Real.log (Real.log x)) / 2 ≤
      ((primesAt ν x h).card : ℝ) * (2 * Real.log x) := by
    have e1 : (T.card : ℝ) * Real.log (2 * x) ≤ (T.card : ℝ) * (2 * Real.log x) :=
      mul_le_mul_of_nonneg_left hlog2x hT0
    have e2 : (T.card : ℝ) * (2 * Real.log x) ≤ ((primesAt ν x h).card : ℝ) * (2 * Real.log x) :=
      mul_le_mul_of_nonneg_right hcR (by linarith)
    linarith
  have hgoal : m0 / 4 * Y0L N F x / (Real.log x * Real.log (Real.log x)) =
      (m0 * Y0L N F x / Real.log (Real.log x)) / 2 / (2 * Real.log x) := by
    field_simp
    ring
  rw [hgoal, div_le_iff₀ (by linarith)]
  exact hfin

/-! ## 5. The two exceptional sets and their counts -/

open Classical in
/-- Moduli of the height `x` with a large error `‖S_h(Λ - Λ_W)‖ ≥ (m0/2) Y0 / log L`. -/
noncomputable def E1 (ν : ℤ) (N : ℕ) (B F m0 x : ℝ) : Finset ℕ :=
  (moduliL ν N F x).filter fun h => m0 / 2 * Y0L N F x / Real.log (Real.log x) ≤
    ‖Moduli.Sh (N+1) 2 (wL N F x)
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ)) ν x h‖

open Classical in
/-- Moduli of the height `x` with a value `a h - ν ∈ (x, 2x]` that is a proper prime power. -/
noncomputable def E2 (ν : ℤ) (N : ℕ) (F x : ℝ) : Finset ℕ :=
  (moduliL ν N F x).filter fun h => ∃ a : Tup N F x,
    (x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
      (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x) ∧
    IsPrimePow (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) ∧
    ¬ Nat.Prime (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat)

theorem lowSet_subset {ν : ℤ} {N : ℕ} {B F x m0 : ℝ}
    (hx2 : 2 ≤ x) (hLL : 0 < Real.log (Real.log x)) (hw : 0 ≤ startL F x)
    (hmass : ∀ h ∈ moduliL ν N F x, m0 * Y0L N F x / Real.log (Real.log x) ≤ massL ν N B F x h) :
    lowSet ν N F (m0 / 4) x ⊆ E1 ν N B F m0 x ∪ E2 ν N F x := by
  classical
  intro h hh
  have hh' : h ∈ lowSet ν N F (m0 / 4) x := hh
  unfold lowSet at hh'
  rw [Finset.mem_filter] at hh'
  obtain ⟨hmod, hlt⟩ := hh'
  by_contra hcon
  rw [Finset.mem_union, not_or] at hcon
  obtain ⟨hn1, hn2⟩ := hcon
  have hE1 : ‖Moduli.Sh (N+1) 2 (wL N F x)
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ)) ν x h‖ <
        m0 / 2 * Y0L N F x / Real.log (Real.log x) := by
    by_contra hge
    exact hn1 (by unfold E1; exact Finset.mem_filter.mpr ⟨hmod, not_lt.mp hge⟩)
  have hE2 : ∀ a : Tup N F x,
      (x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
        (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x) →
      IsPrimePow (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) →
      Nat.Prime (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat) := by
    intro a hin hpp
    by_contra hnp
    exact hn2 (by unfold E2; exact Finset.mem_filter.mpr ⟨hmod, a, hin, hpp, hnp⟩)
  have hh1 : 1 ≤ h := by
    unfold moduliL at hmod
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmod).1).1
  have := primes_of_mass hx2 hLL hw hh1 (hmass h hmod) hE1 hE2
  linarith

theorem moduliL_subset_Icc (ν : ℤ) (N : ℕ) (F : ℝ) {x : ℝ} (hx : 0 ≤ x) (hY : 1 ≤ Y0L N F x) :
    moduliL ν N F x ⊆ Icc 1 (⌊2 * x⌋₊ + ν.natAbs) := by
  intro h hh
  unfold moduliL at hh
  obtain ⟨hIcc, -⟩ := Finset.mem_filter.mp hh
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
  refine Finset.mem_Icc.mpr ⟨h1, ?_⟩
  have hphi : phiL N F x ≤ 2 * x := by
    unfold phiL
    have := div_le_self hx hY
    linarith
  have : ⌊phiL N F x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_le_floor hphi
  omega

theorem card_E1_le {ν : ℤ} {N : ℕ} {B F x A C1 m0 : ℝ} (hx : 1 < x)
    (hLL : 0 < Real.log (Real.log x)) (hw : 0 ≤ startL F x) (hm0 : 0 < m0)
    (hsum : ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
        ‖Moduli.Sh (N+1) 2 (wL N F x)
          (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ))
            ν x h‖ ≤ C1 * x * Real.log x ^ (-(A + 2))) :
    ((E1 ν N B F m0 x).card : ℝ) ≤ 2 * max C1 0 / m0 * phiL N F x * Real.log x ^ (-A - 1) := by
  classical
  have hL : 0 < Real.log x := Real.log_pos hx
  have hY : 1 ≤ Y0L N F x := one_le_Y0L hw
  have hYpos : 0 < Y0L N F x := by linarith
  set u := m0 / 2 * Y0L N F x / Real.log (Real.log x) with hu
  have hupos : 0 < u := by positivity
  have h1 : ((E1 ν N B F m0 x).card : ℝ) * u ≤ ∑ h ∈ E1 ν N B F m0 x,
      ‖Moduli.Sh (N+1) 2 (wL N F x)
        (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ))
          ν x h‖ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro h hh
    unfold E1 at hh
    exact (Finset.mem_filter.mp hh).2
  have h2 : ∑ h ∈ E1 ν N B F m0 x,
      ‖Moduli.Sh (N+1) 2 (wL N F x)
        (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ))
          ν x h‖ ≤
      ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
      ‖Moduli.Sh (N+1) 2 (wL N F x)
        (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw (ModuliPlan.W B x) n : ℝ)) : ℂ))
          ν x h‖ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    unfold E1
    exact (Finset.filter_subset _ _).trans (moduliL_subset_Icc ν N F (by linarith) hY)
  have hC' : C1 * x * Real.log x ^ (-(A + 2)) ≤ max C1 0 * x * Real.log x ^ (-(A + 2)) := by
    have : 0 ≤ x * Real.log x ^ (-(A + 2)) := mul_nonneg (by linarith) (Real.rpow_nonneg hL.le _)
    have hm := le_max_left C1 0
    calc C1 * x * Real.log x ^ (-(A + 2)) = C1 * (x * Real.log x ^ (-(A + 2))) := by ring
      _ ≤ max C1 0 * (x * Real.log x ^ (-(A + 2))) := mul_le_mul_of_nonneg_right hm this
      _ = max C1 0 * x * Real.log x ^ (-(A + 2)) := by ring
  have h3 : max C1 0 * x * Real.log x ^ (-(A + 2)) ≤
      u * (2 * max C1 0 / m0 * phiL N F x * Real.log x ^ (-A - 1)) := by
    have hr : Real.log x ^ (-A - 1) = Real.log x ^ (-(A + 2)) * Real.log x := by
      rw [show -A - 1 = -(A + 2) + 1 by ring, Real.rpow_add_one hL.ne']
    have hLLle : Real.log (Real.log x) ≤ Real.log x := by
      have := Real.log_le_sub_one_of_pos hL
      linarith
    have hm0' := hm0.ne'
    have hY' := hYpos.ne'
    have hLL' := hLL.ne'
    have heq : u * (2 * max C1 0 / m0 * phiL N F x * Real.log x ^ (-A - 1)) =
        max C1 0 * x * Real.log x ^ (-(A + 2)) * (Real.log x / Real.log (Real.log x)) := by
      rw [hu, hr, phiL]
      field_simp
    rw [heq]
    have hge1 : 1 ≤ Real.log x / Real.log (Real.log x) := by
      rw [le_div_iff₀ hLL]
      linarith
    have hnn : 0 ≤ max C1 0 * x * Real.log x ^ (-(A + 2)) :=
      mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (Real.rpow_nonneg hL.le _)
    calc max C1 0 * x * Real.log x ^ (-(A + 2))
        = max C1 0 * x * Real.log x ^ (-(A + 2)) * 1 := by ring
      _ ≤ max C1 0 * x * Real.log x ^ (-(A + 2)) * (Real.log x / Real.log (Real.log x)) :=
          mul_le_mul_of_nonneg_left hge1 hnn
  have h4 := h1.trans (h2.trans (hsum.trans (hC'.trans h3)))
  rw [mul_comm] at h4
  exact le_of_mul_le_mul_left h4 hupos

theorem prod_le_exp_two_sigma (N : ℕ) (F x : ℝ) (a : Tup N F x) :
    1 ≤ ∏ i, (a i).1 ∧ ((∏ i, (a i).1 : ℕ) : ℝ) ≤ Real.exp (2 * sigmaL N F x) := by
  constructor
  · apply Nat.one_le_iff_ne_zero.mpr
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact ((Finset.mem_filter.mp (a i).2).2.1).ne_zero
  · rw [Nat.cast_prod, sigmaL, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
    intro i _
    exact (band_bounds (a i).2).2

/-- The injection `(a, p^j) ↦ h`: `h` is `(p^j + ν) / ∏ a_i`. -/
theorem card_E2_le (ν : ℤ) (N : ℕ) (F : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ((E2 ν N F x).card : ℝ) ≤
      Real.exp (2 * sigmaL N F x) * (Real.sqrt (2 * x) * Real.log (2 * x) / Real.log 2) := by
  classical
  set M : ℕ := ⌊2 * x⌋₊ with hM
  set T : ℕ := ⌊Real.exp (2 * sigmaL N F x)⌋₊ with hT
  have hsub : E2 ν N F x ⊆ ((Icc 1 T) ×ˢ (ModuliAux.properPrimePowers M)).image
      (fun q : ℕ × ℕ => (((q.2 : ℤ) + ν).toNat) / q.1) := by
    intro h hh
    unfold E2 at hh
    obtain ⟨-, a, ⟨hlo, hhi⟩, hpp, hnp⟩ := Finset.mem_filter.mp hh
    set P : ℕ := ∏ i, (a i).1 with hP
    obtain ⟨hP1, hPe⟩ := prod_le_exp_two_sigma N F x a
    set v : ℤ := ((P * h : ℕ) : ℤ) - ν with hv
    have hvpos : 0 < v := by
      have : (0 : ℝ) < (v : ℝ) := by linarith
      exact_mod_cast this
    have hvn : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hvpos.le
    refine Finset.mem_image.mpr ⟨(P, v.toNat), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hP1, Nat.le_floor hPe⟩
    · simp only [ModuliAux.properPrimePowers, Finset.mem_filter, Finset.mem_Icc]
      obtain ⟨p, j, hp, hj, hpj⟩ := (isPrimePow_nat_iff _).mp hpp
      refine ⟨⟨hpp.one_lt.le, Nat.le_floor ?_⟩, p, j, hp, ?_, hpj.symm⟩
      · have : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by rw [← Int.cast_natCast, hvn]
        rw [this]; exact hhi
      · rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · exfalso
          have : j = 1 := by omega
          rw [this, pow_one] at hpj
          exact hnp (hpj ▸ hp)
        · exact hj2
    · show ((((v.toNat : ℕ) : ℤ) + ν).toNat) / P = h
      rw [hvn, hv, sub_add_cancel, Int.toNat_natCast]
      exact Nat.mul_div_cancel_left h (by omega)
  have hcard : (E2 ν N F x).card ≤ T * (ModuliAux.properPrimePowers M).card := by
    calc (E2 ν N F x).card
        ≤ (((Icc 1 T) ×ˢ (ModuliAux.properPrimePowers M)).image
            (fun q : ℕ × ℕ => (((q.2 : ℤ) + ν).toNat) / q.1)).card := Finset.card_le_card hsub
      _ ≤ ((Icc 1 T) ×ˢ (ModuliAux.properPrimePowers M)).card := Finset.card_image_le
      _ = T * (ModuliAux.properPrimePowers M).card := by
          rw [Finset.card_product, Nat.card_Icc]; congr 1
  have hM2 : 2 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMle : (M : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hTle : (T : ℝ) ≤ Real.exp (2 * sigmaL N F x) := Nat.floor_le (Real.exp_pos _).le
  have hppp := ModuliAux.L3_real M hM2
  have hsq : Real.sqrt (M : ℝ) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hMle
  have hlg : Real.log (M : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hMpos hMle
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hPPPle : ((ModuliAux.properPrimePowers M).card : ℝ) ≤
      Real.sqrt (2 * x) * Real.log (2 * x) / Real.log 2 := by
    refine hppp.trans ?_
    apply div_le_div_of_nonneg_right _ hl2.le
    exact mul_le_mul hsq hlg hlogM (Real.sqrt_nonneg _)
  calc ((E2 ν N F x).card : ℝ) ≤ (T : ℝ) * ((ModuliAux.properPrimePowers M).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ Real.exp (2 * sigmaL N F x) * (Real.sqrt (2 * x) * Real.log (2 * x) / Real.log 2) :=
        mul_le_mul hTle hPPPle (Nat.cast_nonneg _) (Real.exp_pos _).le

/-- `e^{2Σ} √(2x) log(2x) / log 2 ≤ φ(x) L^{-A-1}` for `x` large (`e^{2Σ}` and `Y0` are fixed powers of `L`). -/
theorem E2_small (N : ℕ) (F A : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (2 * sigmaL N F x) * (Real.sqrt (2 * x) * Real.log (2 * x) / Real.log 2) ≤
        phiL N F x * Real.log x ^ (-A - 1) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i : Fin (N+1), (16 : ℝ) ^ i.val := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 2 * Real.sqrt 2 / Real.log 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 7 / 2 * (F * S) + A + 2 := ⟨_, rfl⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  have hev : ∀ᶠ t : ℝ in atTop, Real.log c0 + K * Real.log t ≤ t / 2 := by
    filter_upwards [ev_mul_log_le_rpow one_pos (4 * K),
      eventually_ge_atTop (4 * Real.log c0)] with t h1 h2
    rw [Real.rpow_one] at h1
    have e : 4 * K * Real.log t = 4 * (K * Real.log t) := by ring
    linarith
  filter_upwards [ev_log hev, ev_log (eventually_ge_atTop (1 : ℝ)), eventually_gt_atTop (0 : ℝ)]
    with x hx hL1 hx0
  obtain ⟨t, rfl⟩ : ∃ t, x = Real.exp t := ⟨Real.log x, (Real.exp_log hx0).symm⟩
  rw [Real.log_exp] at hx hL1 ⊢
  have htpos : 0 < t := by linarith
  have hsig : sigmaL N F (Real.exp t) = F * S * Real.log t := by
    unfold sigmaL wL startL
    rw [Real.log_exp, hS, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hphi : phiL N F (Real.exp t) = Real.exp (t - 3 / 2 * (F * S * Real.log t)) := by
    rw [phiL, Y0L, hsig, Real.exp_sub]
  have hsqrt : Real.sqrt (2 * Real.exp t) = Real.sqrt 2 * Real.exp (t / 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.exp_half]
  have hlog2x : Real.log (2 * Real.exp t) ≤ 2 * t := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    linarith
  have htA : t ^ (-A - 1) = Real.exp (Real.log t * (-A - 1)) := Real.rpow_def_of_pos htpos _
  have ht : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
  have hc : c0 = Real.exp (Real.log c0) := (Real.exp_log hc0pos).symm
  have hexp : Real.log c0 + Real.log t + (2 * (F * S * Real.log t) + t / 2) ≤
      t - 3 / 2 * (F * S * Real.log t) + Real.log t * (-A - 1) := by
    have e1 : K * Real.log t = 7 / 2 * (F * S * Real.log t) + A * Real.log t + 2 * Real.log t := by
      rw [hK]; ring
    have e2 : Real.log t * (-A - 1) = -(A * Real.log t) - Real.log t := by ring
    linarith
  rw [hsig, hphi, hsqrt, htA]
  calc Real.exp (2 * (F * S * Real.log t)) *
        (Real.sqrt 2 * Real.exp (t / 2) * Real.log (2 * Real.exp t) / Real.log 2)
      ≤ Real.exp (2 * (F * S * Real.log t)) * (Real.sqrt 2 * Real.exp (t / 2) * (2 * t) / Real.log 2) := by
        gcongr
    _ = c0 * t * Real.exp (2 * (F * S * Real.log t) + t / 2) := by
        rw [hc0, Real.exp_add]; field_simp
    _ = Real.exp (Real.log c0 + Real.log t + (2 * (F * S * Real.log t) + t / 2)) := by
        rw [Real.exp_add (Real.log c0 + Real.log t), Real.exp_add (Real.log c0), ← hc, ← ht]
    _ ≤ Real.exp (t - 3 / 2 * (F * S * Real.log t) + Real.log t * (-A - 1)) :=
        Real.exp_le_exp.mpr hexp
    _ = Real.exp (t - 3 / 2 * (F * S * Real.log t)) * Real.exp (Real.log t * (-A - 1)) := by
        rw [Real.exp_add]

/-! ## 6. Assembly: `CountL` -/

theorem count : ModuliLowPlan.CountL := by
  intro hlow hmod A hA
  obtain ⟨B, hB⟩ := hlow (A + 2) (by linarith)
  obtain ⟨K0, hK0, Cflat0, hK⟩ :=
    hB 2 (1 / 10) (1 / 4) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨F0, hF0⟩ := hmod B
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, K0 = N + 1 := ⟨K0 - 1, by omega⟩
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = max (max Cflat0 F0) 1 := ⟨_, rfl⟩
  have hF1 : 1 ≤ F := by rw [hFdef]; exact le_max_right _ _
  have hCF : Cflat0 ≤ F := by rw [hFdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hF0F : F0 ≤ F := by rw [hFdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨N, F, hF1, ?_⟩
  intro ν hν
  obtain ⟨C1, x0, hC1⟩ := hK F hCF ν hν
  obtain ⟨m0, x2, hm0, hmass⟩ := hF0 N F hF0F ν hν
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 * max C1 0 / m0 + 1 := ⟨_, rfl⟩
  have hev : ∀ᶠ x : ℝ in atTop,
      ((lowSet ν N F (m0 / 4) x).card : ℝ) ≤ C * phiL N F x * Real.log x ^ (-A - 1) := by
    filter_upwards [eventually_ge_atTop x0, eventually_ge_atTop x2,
      ev_params N F B (by linarith), E2_small N F A] with x hx0 hx2 hpar hE2s
    obtain ⟨hP1, hP2, hP3, hP4, hLL, hx2', hw⟩ := hpar
    have hsum := hC1 x hx0 (startL F x) (wL N F x) (ModuliPlan.W B x) le_rfl hP1
      ⟨fun i => i.val, fun _ _ hij => hij, fun i => by unfold wL; norm_num⟩ hP2 hP3 hP4
    have hE1 := card_E1_le (by linarith) hLL hw hm0 hsum
    have hE2 := (card_E2_le ν N F (by linarith : (1 : ℝ) ≤ x)).trans hE2s
    have hsub := Finset.card_le_card (lowSet_subset hx2' hLL hw (hmass x hx2))
    have hun := Finset.card_union_le (E1 ν N B F m0 x) (E2 ν N F x)
    calc ((lowSet ν N F (m0 / 4) x).card : ℝ) ≤ (E1 ν N B F m0 x).card + (E2 ν N F x).card := by
          exact_mod_cast hsub.trans hun
      _ ≤ 2 * max C1 0 / m0 * phiL N F x * Real.log x ^ (-A - 1) +
            phiL N F x * Real.log x ^ (-A - 1) := add_le_add hE1 hE2
      _ = C * phiL N F x * Real.log x ^ (-A - 1) := by rw [hCdef]; ring
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
  exact ⟨m0 / 4, C, a, by positivity, ha⟩

end ModuliLowCount1540
