import ModuliLowDefs

/-! Unfrozen plan-free helpers. No stage plan is imported. -/
namespace ModuliLowAux1533
open Finset Filter Asymptotics

/-- The modulus-one count uses the usual inclusive prime-counting convention. -/
theorem piAP_one (y : ℝ) : BV.piAP 1 1 y = (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
  unfold BV.piAP
  congr 1
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mod_one, and_true,
    Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩

/-- Prime membership makes the natural floor valid even at negative real heights. -/
lemma prime_le_floor {p : ℕ} (hp : p.Prime) (y : ℝ) :
    p ≤ ⌊y⌋₊ ↔ (p : ℝ) ≤ y := by
  by_cases hy : 0 ≤ y
  · exact Nat.le_floor_iff hy
  · have hy' : y < 0 := lt_of_not_ge hy
    have hf : ⌊y⌋₊ = 0 := Nat.floor_of_nonpos hy'.le
    rw [hf]
    constructor
    · intro h; exact (Nat.not_prime_zero (Nat.le_zero.mp h ▸ hp)).elim
    · intro h
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      linarith

noncomputable def apInterval (q r : ℕ) (P P' : ℝ) : Finset ℕ :=
  (Icc 1 ⌊P'⌋₊).filter fun p => p.Prime ∧ p % q = r % q ∧ P < (p : ℝ)

theorem mem_apInterval (q r p : ℕ) (P P' : ℝ) :
    p ∈ apInterval q r P P' ↔
      p.Prime ∧ P < (p : ℝ) ∧ (p : ℝ) ≤ P' ∧ p % q = r % q := by
  simp only [apInterval, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, hp'⟩, hp, hr, hlo⟩
    exact ⟨hp, hlo, (prime_le_floor hp P').mp hp', hr⟩
  · rintro ⟨hp, hlo, hhi, hr⟩
    exact ⟨⟨hp.one_le, (prime_le_floor hp P').mpr hhi⟩, hp, hr, hlo⟩

/-- Real subtraction, strict lower endpoint, inclusive upper endpoint; all real heights. -/
theorem piAP_sub (q r : ℕ) {P P' : ℝ} (hPP : P ≤ P') :
    BV.piAP q r P' - BV.piAP q r P = ((apInterval q r P P').card : ℝ) := by
  classical
  let S := (Icc 1 ⌊P⌋₊).filter fun p : ℕ => p.Prime ∧ p % q = r % q
  let T := (Icc 1 ⌊P'⌋₊).filter fun p : ℕ => p.Prime ∧ p % q = r % q
  have hST : S ⊆ T := by
    intro p hp
    simp only [S, T, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hPP)⟩, hp.2⟩
  have heq : apInterval q r P P' = T \ S := by
    ext p
    simp only [apInterval, T, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hp, hr, hlo⟩
      exact ⟨⟨⟨hp1, hp2⟩, hp, hr⟩, fun h =>
        (not_le_of_gt hlo) ((prime_le_floor hp P).mp h.1.2)⟩
    · rintro ⟨⟨⟨hp1, hp2⟩, hp, hr⟩, hn⟩
      refine ⟨⟨hp1, hp2⟩, hp, hr, ?_⟩
      exact lt_of_not_ge fun h => hn ⟨⟨hp1, (prime_le_floor hp P).mpr h⟩, hp, hr⟩
  have hc := Finset.card_sdiff_add_card_eq_card hST
  have hc' : ((T \ S).card : ℝ) + (S.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hc
  change (T.card : ℝ) - (S.card : ℝ) = _
  rw [heq]
  linarith

/-- Complete the selected classes with 1, including at modulus zero. -/
def selectedClass (S : Finset ℕ) (r : ℕ → ℕ) (q : ℕ) : ℕ :=
  if q ∈ S then r q else 1

theorem selectedClass_coprime (S : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ q ∈ S, Nat.Coprime (r q) q) :
    ∀ q, Nat.Coprime (selectedClass S r q) q := by
  intro q
  by_cases hq : q ∈ S
  · simpa [selectedClass, hq] using hr q hq
  · simp [selectedClass, hq]

/-- Restrict the two BV inequalities to arbitrary selected moduli and subtract heights. -/
theorem two_heights_of_bound {B K x P : ℝ} (hx : 2 ≤ x) (hP : 0 ≤ P) (hPx : P ≤ x)
    (hBV : ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∀ y : ℕ → ℝ, (∀ q, 0 ≤ y q ∧ y q ≤ x) →
      ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
        |BV.piAP q (a q) (y q) - BV.piAP 1 1 (y q) / (q.totient : ℝ)| ≤
          K * x / Real.log x ^ (3 : ℝ))
    (S : Finset ℕ) (r : ℕ → ℕ)
    (hS : S ⊆ Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊)
    (hr : ∀ q ∈ S, Nat.Coprime (r q) q) :
    ∑ q ∈ S, |(BV.piAP q (r q) x - BV.piAP q (r q) P) -
      (BV.piAP 1 1 x - BV.piAP 1 1 P) / (q.totient : ℝ)| ≤
        2 * K * x / Real.log x ^ (3 : ℝ) := by
  let a := selectedClass S r
  have ha := selectedClass_coprime S r hr
  have hu := hBV a ha (fun _ => x) (fun _ => ⟨by linarith, le_rfl⟩)
  have hl := hBV a ha (fun _ => P) (fun _ => ⟨hP, hPx⟩)
  have hur : (∑ q ∈ S, |BV.piAP q (r q) x - BV.piAP 1 1 x / (q.totient : ℝ)|) ≤
      K * x / Real.log x ^ (3 : ℝ) := by
    calc
      _ = ∑ q ∈ S, |BV.piAP q (a q) x - BV.piAP 1 1 x / (q.totient : ℝ)| := by
        apply Finset.sum_congr rfl
        intro q hq; simp [a, selectedClass, hq]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := hu
  have hlr : (∑ q ∈ S, |BV.piAP q (r q) P - BV.piAP 1 1 P / (q.totient : ℝ)|) ≤
      K * x / Real.log x ^ (3 : ℝ) := by
    calc
      _ = ∑ q ∈ S, |BV.piAP q (a q) P - BV.piAP 1 1 P / (q.totient : ℝ)| := by
        apply Finset.sum_congr rfl
        intro q hq; simp [a, selectedClass, hq]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := hl
  calc
    _ ≤ ∑ q ∈ S, (|BV.piAP q (r q) x - BV.piAP 1 1 x / (q.totient : ℝ)| +
        |BV.piAP q (r q) P - BV.piAP 1 1 P / (q.totient : ℝ)|) := by
      apply Finset.sum_le_sum
      intro q _
      have he : (BV.piAP q (r q) x - BV.piAP q (r q) P) -
          (BV.piAP 1 1 x - BV.piAP 1 1 P) / (q.totient : ℝ) =
          (BV.piAP q (r q) x - BV.piAP 1 1 x / (q.totient : ℝ)) -
          (BV.piAP q (r q) P - BV.piAP 1 1 P / (q.totient : ℝ)) := by ring
      rw [he]; exact abs_sub _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ K*x / Real.log x ^ (3 : ℝ) + K*x / Real.log x ^ (3 : ℝ) := add_le_add hur hlr
    _ = _ := by ring

/-- The level condition implies the exact natural-floor inclusion required above. -/
theorem level_subset {B x D : ℝ} (S : Finset ℕ)
    (hD : D ≤ Real.sqrt x / Real.log x ^ B)
    (hS : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) < D) :
    S ⊆ Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊ := by
  intro q hq
  exact Finset.mem_Icc.mpr ⟨(hS q hq).1, Nat.le_floor ((hS q hq).2.le.trans hD)⟩

theorem BVIn_two_heights (hBV : BV.BVIn) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      ∀ P : ℝ, 0 ≤ P → P ≤ x → ∀ S : Finset ℕ, ∀ r : ℕ → ℕ,
      S ⊆ Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊ →
      (∀ q ∈ S, Nat.Coprime (r q) q) →
      ∑ q ∈ S, |(BV.piAP q (r q) x - BV.piAP q (r q) P) -
        (BV.piAP 1 1 x - BV.piAP 1 1 P) / (q.totient : ℝ)| ≤
          2*K*x / Real.log x ^ (3 : ℝ) := by
  obtain ⟨B, hB, K, hK⟩ := hBV 3 (by norm_num)
  exact ⟨B, hB, K, fun x hx P hP hPx S r hS hr =>
    two_heights_of_bound hx hP hPx (hK x hx) S r hS hr⟩

/-- The logarithmic scale; delta is fixed before any modulus. -/
noncomputable def Y (delta x : ℝ) : ℝ := Real.log x ^ delta
noncomputable def scale (delta x : ℝ) : ℝ := x / Y delta x

lemma Y_pos (delta : ℝ) {x : ℝ} (hx : 1 < x) : 0 < Y delta x :=
  Real.rpow_pos_of_pos (Real.log_pos hx) _

lemma log_Y (delta : ℝ) {x : ℝ} (hx : 1 < x) :
    Real.log (Y delta x) = delta * Real.log (Real.log x) := by
  exact Real.log_rpow (Real.log_pos hx) delta

lemma scale_eq_exp (delta : ℝ) {x : ℝ} (hx : 1 < x) :
    scale delta x = Real.exp (Real.log x - delta * Real.log (Real.log x)) := by
  rw [← log_Y delta hx, Real.exp_sub, Real.exp_log (lt_trans zero_lt_one hx),
    Real.exp_log (Y_pos delta hx)]
  rfl

lemma eventually_mul_log_le (C : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ u : ℝ in atTop, C * Real.log u ≤ eps * u := by
  filter_upwards [((Real.isLittleO_log_id_atTop).const_mul_left C).bound heps,
    eventually_ge_atTop (0 : ℝ)] with u hu hu0
  have hu' : |C * Real.log u| ≤ eps * u := by
    simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg hu0] using hu
  exact (le_abs_self _).trans hu' 

lemma eventually_logY_le (delta : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ x : ℝ in atTop, delta * Real.log (Real.log x) ≤ eps * Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_mul_log_le delta heps)

theorem scale_tendsto (delta : ℝ) : Tendsto (scale delta) atTop atTop := by
  have h : Tendsto (fun x => Real.log x - delta * Real.log (Real.log x)) atTop atTop := by
    apply tendsto_atTop_mono' _ _
      (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2))
    filter_upwards [eventually_logY_le delta (by norm_num : (0 : ℝ) < 1/2)] with x hx
    linarith
  apply (Real.tendsto_exp_atTop.comp h).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (scale_eq_exp delta hx).symm

lemma Y_mono {delta x y : ℝ} (hd : 0 ≤ delta) (hx : 1 < x) (hxy : x ≤ y) :
    Y delta x ≤ Y delta y :=
  Real.rpow_le_rpow (Real.log_pos hx).le
    (Real.log_le_log (lt_trans zero_lt_one hx) hxy) hd

theorem scale_doubling {delta x : ℝ} (hd : 0 ≤ delta) (hx : 1 < x) :
    scale delta (2*x) ≤ 2 * scale delta x := by
  unfold scale
  calc
    2*x / Y delta (2*x) ≤ 2*x / Y delta x :=
      div_le_div_of_nonneg_left (by linarith) (Y_pos delta hx)
        (Y_mono hd hx (by linarith))
    _ = 2 * (x / Y delta x) := by ring

lemma scale_le_self {delta x : ℝ} (hd : 0 ≤ delta) (hx : Real.exp 1 ≤ x) :
    scale delta x ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
  have hY : 1 ≤ Y delta x := Real.one_le_rpow hL hd
  exact div_le_self hx0.le hY

/-- Least-crossing argument; monotonicity of the sequence is unnecessary. -/
lemma dyadic_cover {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hd : ∀ j, f (j+1) ≤ 2*f j) {t : ℝ} (ht : f 0 < t) :
    ∃ j : ℕ, f j / 2 < t ∧ t ≤ f j := by
  classical
  have hex : ∃ j, t ≤ f j := (hf.eventually (eventually_ge_atTop t)).exists
  let j := Nat.find hex
  have hj : t ≤ f j := Nat.find_spec hex
  have hjpos : 0 < j := by
    by_contra h
    have he : j = 0 := by omega
    rw [he] at hj
    linarith
  have hm : ¬ t ≤ f (j-1) := Nat.find_min hex (by omega)
  have hh := hd (j-1)
  have he : j-1+1 = j := by omega
  rw [he] at hh
  exact ⟨j, by linarith [lt_of_not_ge hm], hj⟩

/-- Every large real number is covered, with any prescribed lower cutoff on x. -/
theorem eventually_cover {delta : ℝ} (hd : 0 ≤ delta) (x0 : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∃ j : ℕ,
      x0 ≤ (2 : ℝ)^j ∧ scale delta ((2 : ℝ)^j) / 2 < t ∧
        t ≤ scale delta ((2 : ℝ)^j) := by
  have hp : Tendsto (fun j : ℕ => (2 : ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (hp.eventually (eventually_ge_atTop (max x0 (Real.exp 1))))
  let f : ℕ → ℝ := fun j => scale delta ((2 : ℝ)^(j+J))
  have hf : Tendsto f atTop atTop :=
    (scale_tendsto delta).comp (hp.comp (tendsto_add_atTop_nat J))
  have hdou : ∀ j, f (j+1) ≤ 2*f j := by
    intro j
    dsimp [f]
    rw [show j+1+J = (j+J)+1 by omega, pow_succ, mul_comm ((2 : ℝ)^(j+J))]
    exact scale_doubling hd (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num))
      ((le_max_right _ _).trans (hJ _ (by omega))))
  filter_upwards [eventually_gt_atTop (f 0)] with t ht
  obtain ⟨j, hjlo, hjhi⟩ := dyadic_cover hf hdou ht
  exact ⟨j+J, (le_max_left _ _).trans (hJ _ (by omega)), hjlo, hjhi⟩

/-- Uniform logarithm comparisons on the entire half-scale interval. -/
theorem eventually_log_compare {delta : ℝ} (hd : 0 ≤ delta) :
    ∀ᶠ x : ℝ in atTop, ∀ h : ℝ,
      scale delta x / 2 < h → h ≤ scale delta x →
      0 < Real.log x ∧ (Real.log x)/2 ≤ Real.log h ∧ Real.log h ≤ Real.log x := by
  filter_upwards [eventually_logY_le delta (by norm_num : (0 : ℝ)<1/4),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*Real.log 2)),
    eventually_ge_atTop (Real.exp 1)] with x hsmall hlarge hx h hlo hhi
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx
  have hp : 0 < scale delta x := div_pos hx0 (Y_pos delta hx1)
  have hh0 : 0 < h := lt_trans (half_pos hp) hlo
  have hlog : Real.log (scale delta x / 2) < Real.log h :=
    Real.log_lt_log (half_pos hp) hlo
  rw [Real.log_div hp.ne' (by norm_num), scale_eq_exp delta hx1, Real.log_exp] at hlog
  exact ⟨Real.log_pos hx1, by linarith,
    Real.log_le_log hh0 (hhi.trans (scale_le_self hd hx))⟩

/-- One bound accommodates powers of either sign; no hidden delta>=2 hypothesis. -/
lemma rpow_between_half {L v e : ℝ} (hL : 0 < L) (hlo : L/2 ≤ v) (hhi : v ≤ L) :
    v^e ≤ max 1 ((1/2 : ℝ)^e) * L^e := by
  by_cases he : 0 ≤ e
  · calc
      v^e ≤ L^e := Real.rpow_le_rpow (by linarith) hhi he
      _ = 1 * L^e := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL.le _)
  · calc
      v^e ≤ (L/2)^e := Real.rpow_le_rpow_of_nonpos (by linarith) hlo (le_of_not_ge he)
      _ = (1/2 : ℝ)^e * L^e := by
        rw [show L/2 = (1/2 : ℝ)*L by ring, Real.mul_rpow (by norm_num) hL.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL.le _)

/-- Both exponent estimates are uniform in h on the entire half-scale interval. -/
theorem eventually_exponents {delta m : ℝ} (hd : 0 ≤ delta) (hm : 0 < m) :
    ∀ᶠ x : ℝ in atTop, ∀ h : ℝ,
      scale delta x / 2 < h → h ≤ scale delta x →
      8 * Real.log x ^ delta ≤ Real.log h ^ (delta+1) ∧
      Real.log h ^ (delta-2) ≤ m * Real.log x ^ (delta-1) / Real.log (Real.log x) := by
  let c1 : ℝ := (1/2 : ℝ)^(delta+1)
  let c2 : ℝ := max 1 ((1/2 : ℝ)^(delta-2))
  have hc1 : 0 < c1 := Real.rpow_pos_of_pos (by norm_num) _
  filter_upwards [eventually_log_compare hd,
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

/-- A modulus threshold can replace the height threshold, for x>=exp(1). -/
theorem eventually_exponents_in_h {delta m : ℝ} (hd : 0 ≤ delta) (hm : 0 < m) :
    ∀ᶠ h : ℝ in atTop, ∀ x : ℝ, Real.exp 1 ≤ x →
      scale delta x / 2 < h → h ≤ scale delta x →
      8 * Real.log x ^ delta ≤ Real.log h ^ (delta+1) ∧
      Real.log h ^ (delta-2) ≤ m * Real.log x ^ (delta-1) / Real.log (Real.log x) := by
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (eventually_exponents hd hm)
  filter_upwards [eventually_ge_atTop x0] with h hh x hx hlo hhi
  exact hx0 x (hh.trans (hhi.trans (scale_le_self hd hx))) h hlo hhi

/-- Deliberate failing boundary: doubling must not start at x=1. -/
lemma doubling_boundary_control : ¬ scale 1 (2*1) ≤ 2 * scale 1 1 := by
  have h : 0 < (2 : ℝ) / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
  simpa [scale, Y, Real.rpow_one] using (not_le_of_gt h)

/-- Control the loss of delta*log L across an interval of logarithmic heights. -/
lemma log_gap {delta L V : ℝ} (hL : 0 < L) (hLV : L ≤ V) (hd : 2*delta ≤ L) :
    (V-L)/2 ≤ (V-delta*Real.log V) - (L-delta*Real.log L) := by
  have hV : 0 < V := hL.trans_le hLV
  have hg : 0 ≤ Real.log V - Real.log L := sub_nonneg.mpr (Real.log_le_log hL hLV)
  have hl := Real.log_le_sub_one_of_pos (div_pos hV hL)
  rw [Real.log_div hV.ne' hL.ne'] at hl
  have h1 := mul_le_mul_of_nonneg_right hl hL.le
  have he : (V/L-1)*L = V-L := by field_simp
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_right hd hg
  nlinarith

lemma log_scale_pow (delta : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Real.log (scale delta ((2 : ℝ)^j)) =
      (j : ℝ)*Real.log 2 - delta*Real.log ((j : ℝ)*Real.log 2) := by
  have hx : 1 < (2 : ℝ)^j := one_lt_pow₀ (by norm_num) (by omega)
  rw [scale_eq_exp delta hx, Real.log_exp, Real.log_pow]

/-- Uniform separation of logarithmic dyadic scales above their turning point. -/
lemma log_scale_separation (delta : ℝ) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hd : 2*delta ≤ (j : ℝ)*Real.log 2) :
    ((k : ℝ)-(j : ℝ))*Real.log 2 / 2 ≤
      Real.log (scale delta ((2 : ℝ)^k)) - Real.log (scale delta ((2 : ℝ)^j)) := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hkj : (j : ℝ) ≤ k := by exact_mod_cast hjk
  rw [log_scale_pow delta hj, log_scale_pow delta (hj.trans hjk)]
  have h := log_gap (mul_pos hj0 hl2) (mul_le_mul_of_nonneg_right hkj hl2.le) hd
  nlinarith

/-- A finite set of indices in a fixed scale window has this explicit diameter bound. -/
theorem finite_window_card (delta : ℝ) (S : Finset ℕ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v)
    (hS : ∀ j ∈ S, 1 ≤ j ∧ 2*delta ≤ (j : ℝ)*Real.log 2 ∧
      u ≤ scale delta ((2 : ℝ)^j) ∧ scale delta ((2 : ℝ)^j) ≤ v) :
    (S.card : ℝ) ≤ 1 + 2*(Real.log v-Real.log u)/Real.log 2 := by
  classical
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hv : 0 < v := hu.trans_le huv
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := Finset.min'_mem S hne
    have hhi : hi ∈ S := Finset.max'_mem S hne
    have hmin : ∀ j ∈ S, lo ≤ j := fun j hj => Finset.min'_le S j hj
    have hmax : ∀ j ∈ S, j ≤ hi := fun j hj => Finset.le_max' S j hj
    have hcard : (S.card : ℝ) ≤ (hi : ℝ)-(lo : ℝ)+1 := by
      have hsub : S ⊆ Icc lo hi := fun j hj => Finset.mem_Icc.mpr ⟨hmin j hj, hmax j hj⟩
      have hc : (S.card : ℝ) ≤ ((Icc lo hi).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have he : (Icc lo hi).card + lo = hi+1 := by
        rw [Nat.card_Icc]; have := hmin hi hhi; omega
      have he' : ((Icc lo hi).card : ℝ)+(lo : ℝ) = (hi : ℝ)+1 := by exact_mod_cast he
      linarith
    have hsep := log_scale_separation delta (hS lo hlo).1 (hmin hi hhi) (hS lo hlo).2.1
    have hlow : Real.log u ≤ Real.log (scale delta ((2 : ℝ)^lo)) :=
      Real.log_le_log hu (hS lo hlo).2.2.1
    have hscalehi : 0 < scale delta ((2 : ℝ)^hi) := hu.trans_le (hS hi hhi).2.2.1
    have hupp : Real.log (scale delta ((2 : ℝ)^hi)) ≤ Real.log v :=
      Real.log_le_log hscalehi (hS hi hhi).2.2.2
    have hmul : ((S.card : ℝ)-1)*Real.log 2 ≤ 2*(Real.log v-Real.log u) := by nlinarith
    have hdiv := (le_div_iff₀ hl2).mpr hmul
    linarith
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]; simp only [Finset.card_empty, Nat.cast_zero]
    have hlog : 0 ≤ Real.log v-Real.log u := sub_nonneg.mpr (Real.log_le_log hu huv)
    positivity

/-- The full set of indices is finite, even before using logarithmic separation. -/
lemma height_indices_finite (delta u v : ℝ) :
    Set.Finite {j : ℕ | u ≤ scale delta ((2 : ℝ)^j) ∧ scale delta ((2 : ℝ)^j) < v} := by
  have hp : Tendsto (fun j : ℕ => (2 : ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (((scale_tendsto delta).comp hp).eventually (eventually_gt_atTop v))
  apply (Set.finite_Iio J).subset
  intro j hj
  change j < J
  by_contra hn
  have hh := hJ j (le_of_not_gt hn)
  exact (not_lt_of_ge hh.le) hj.2

noncomputable def heightIndices (delta u v : ℝ) : Finset ℕ :=
  (height_indices_finite delta u v).toFinset

@[simp] theorem mem_heightIndices (delta u v : ℝ) (j : ℕ) :
    j ∈ heightIndices delta u v ↔
      u ≤ scale delta ((2 : ℝ)^j) ∧ scale delta ((2 : ℝ)^j) < v := by
  exact Set.Finite.mem_toFinset (height_indices_finite delta u v)

/-- Increasing lower windows exclude every fixed finite initial set of heights. -/
lemma eventually_index_ge (delta A : ℝ) (J : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ j : ℕ,
      scale A t ≤ scale delta ((2 : ℝ)^j) → J ≤ j := by
  let M : ℝ := ∑ j ∈ range J, |scale delta ((2 : ℝ)^j)|
  filter_upwards [(scale_tendsto A).eventually (eventually_gt_atTop M)] with t ht j hj
  by_contra hn
  have hjJ : j ∈ range J := Finset.mem_range.mpr (lt_of_not_ge hn)
  have hterm : |scale delta ((2 : ℝ)^j)| ≤ M :=
    Finset.single_le_sum (fun k _ => abs_nonneg (scale delta ((2 : ℝ)^k))) hjJ
  linarith [le_abs_self (scale delta ((2 : ℝ)^j))]

/-- Choose a fixed index beyond both the logarithmic turning point and exp(1). -/
lemma exists_height_cutoff (delta : ℝ) : ∃ J : ℕ, 2 ≤ J ∧
    ∀ j : ℕ, J ≤ j → 2*delta ≤ (j : ℝ)*Real.log 2 := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (max (2*delta/Real.log 2) 2)
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hJ2 : 2 ≤ J := by
    have : (2 : ℝ) < J := (le_max_right _ _).trans_lt hJ
    exact_mod_cast this.le
  refine ⟨J, hJ2, fun j hj => ?_⟩
  have hdiv : 2*delta/Real.log 2 < J := (le_max_left _ _).trans_lt hJ
  have hJd := (div_lt_iff₀ hl2).mp hdiv
  have hj' : (J : ℝ) ≤ j := by exact_mod_cast hj
  exact hJd.le.trans (mul_le_mul_of_nonneg_right hj' hl2.le)

/-- The narrow window in the task has at most five dyadic indices for all large t. -/
theorem eventually_narrow_card (delta : ℝ) :
    ∀ᶠ t : ℝ in atTop, (heightIndices delta t (4*t)).card ≤ 5 := by
  obtain ⟨J, hJ2, hJd⟩ := exists_height_cutoff delta
  filter_upwards [eventually_index_ge delta 0 J, eventually_gt_atTop (0 : ℝ)] with t ht ht0
  have hc := finite_window_card delta (heightIndices delta t (4*t)) (u := t) (v := 4*t) ht0 (by linarith)
    (fun j hj => by
      obtain ⟨hlo, hhi⟩ := (mem_heightIndices _ _ _ _).mp hj
      have hJ : J ≤ j := ht j (by simpa [scale, Y] using hlo)
      exact ⟨by omega, hJd j hJ, hlo, hhi.le⟩)
  have he : Real.log (4*t)-Real.log t = 2*Real.log 2 := by
    rw [Real.log_mul (by norm_num) ht0.ne',
      show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    ring
  rw [he] at hc
  have hl2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hc' : ((heightIndices delta t (4*t)).card : ℝ) ≤ 5 := by
    convert hc using 1
    field_simp
    ring
  exact_mod_cast hc'

/-- Logarithmic height bound for every index in the larger counting window. -/
theorem eventually_height_log {delta A : ℝ} (hd : 0 ≤ delta) :
    ∀ᶠ t : ℝ in atTop, ∀ j : ℕ,
      scale A t ≤ scale delta ((2 : ℝ)^j) →
      Real.log t / 2 ≤ Real.log ((2 : ℝ)^j) := by
  filter_upwards [eventually_index_ge delta A 2,
    eventually_logY_le A (by norm_num : (0 : ℝ)<1/2),
    eventually_ge_atTop (Real.exp 1)] with t hidx hsmall ht j hj
  have hj2 : 2 ≤ j := hidx j hj
  have hx4 : (4 : ℝ) ≤ (2 : ℝ)^j := by
    calc (4 : ℝ) = 2^2 := by norm_num
         _ ≤ 2^j := pow_le_pow_right₀ (by norm_num) hj2
  have hx : Real.exp 1 ≤ (2 : ℝ)^j := Real.exp_one_lt_three.le.trans (by linarith)
  have ht1 : 1 < t := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le ht
  have hscale : 0 < scale A t := div_pos (by linarith) (Y_pos A ht1)
  have hlog := Real.log_le_log hscale (hj.trans (scale_le_self hd hx))
  rw [scale_eq_exp A ht1, Real.log_exp] at hlog
  linarith

/-- The wider stage window has O(log log t) indices, with an explicit constant. -/
theorem eventually_wide_card {delta A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ t : ℝ in atTop,
      ((heightIndices delta (scale A t) (4*t)).card : ℝ) ≤
        (5 + 2*A/Real.log 2) * Real.log (Real.log t) := by
  obtain ⟨J, hJ2, hJd⟩ := exists_height_cutoff delta
  filter_upwards [eventually_index_ge delta A J, eventually_ge_atTop (Real.exp (Real.exp 1))]
      with t ht htbig
  have htE : Real.exp 1 ≤ t := by
    exact (Real.exp_le_exp.mpr (Real.one_le_exp (by norm_num : (0 : ℝ)≤1))).trans htbig
  have ht0 : 0 < t := (Real.exp_pos _).trans_le htE
  have ht1 : 1 < t := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le htE
  have hloglog : 1 ≤ Real.log (Real.log t) := by
    have hlogt : Real.exp 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr htbig
    exact (Real.le_log_iff_exp_le (Real.log_pos ht1)).mpr hlogt
  have hscale : 0 < scale A t := div_pos ht0 (Y_pos A ht1)
  have hscalele : scale A t ≤ 4*t := (scale_le_self hA htE).trans (by linarith)
  have hc := finite_window_card delta (heightIndices delta (scale A t) (4*t)) hscale hscalele
    (fun j hj => by
      obtain ⟨hlo, hhi⟩ := (mem_heightIndices _ _ _ _).mp hj
      have hJ : J ≤ j := ht j hlo
      exact ⟨by omega, hJd j hJ, hlo, hhi.le⟩)
  have he : Real.log (4*t)-Real.log (scale A t) =
      2*Real.log 2 + A*Real.log (Real.log t) := by
    rw [scale_eq_exp A ht1, Real.log_exp, Real.log_mul (by norm_num) ht0.ne',
      show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    ring
  rw [he] at hc
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have he' : 1 + 2*(2*Real.log 2+A*Real.log (Real.log t))/Real.log 2 =
      5+(2*A/Real.log 2)*Real.log (Real.log t) := by
    field_simp
    ring
  rw [he'] at hc
  nlinarith

/-- Direct level-D form with nonnegative K; all constants precede x, S and the classes. -/
theorem BVIn_two_heights_level (hBV : BV.BVIn) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ D : ℝ, D ≤ Real.sqrt x / Real.log x ^ B →
      ∀ S : Finset ℕ, (∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) < D) →
      ∀ r : ℕ → ℕ, (∀ q ∈ S, Nat.Coprime (r q) q) →
      ∀ P : ℝ, 0 ≤ P → P ≤ x →
      ∑ q ∈ S, |(BV.piAP q (r q) x - BV.piAP q (r q) P) -
        (BV.piAP 1 1 x - BV.piAP 1 1 P) / (q.totient : ℝ)| ≤
          2*K*x / Real.log x ^ (3 : ℝ) := by
  obtain ⟨B, hB, K, hK⟩ := BVIn_two_heights hBV
  refine ⟨B, hB, max K 0, le_max_right _ _, ?_⟩
  intro x hx D hD S hS r hr P hP hPx
  have hb := hK x hx P hP hPx S r (level_subset S hD hS) hr
  refine hb.trans ?_
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left K 0) (by norm_num)) (by linarith)

/-- The exact narrow-window logarithmic conclusion in the request, in stronger form. -/
theorem eventually_narrow_height_log {delta : ℝ} (hd : 0 ≤ delta) :
    ∀ᶠ t : ℝ in atTop, ∀ j : ℕ, t ≤ scale delta ((2 : ℝ)^j) →
      Real.log t / 2 ≤ Real.log ((2 : ℝ)^j) := by
  simpa only [scale, Y, Real.rpow_zero, div_one] using
    (eventually_height_log (A := 0) hd)

/-- An explicit O(log log t) bound for the narrow window, stronger boundedness above. -/
theorem eventually_narrow_card_loglog (delta : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      ((heightIndices delta t (4*t)).card : ℝ) ≤ 5 * Real.log (Real.log t) := by
  filter_upwards [eventually_narrow_card delta,
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop |>.eventually (eventually_ge_atTop (1 : ℝ))]
      with t hc hl
  have hc' : ((heightIndices delta t (4*t)).card : ℝ) ≤ 5 := by exact_mod_cast hc
  change 1 ≤ Real.log (Real.log t) at hl
  linarith

/-- Match an exponential definition of Y without importing a stage plan. -/
theorem Y_eq_exp (delta : ℝ) {x : ℝ} (hx : 1 < x) :
    Y delta x = Real.exp (delta * Real.log (Real.log x)) := by
  rw [← log_Y delta hx, Real.exp_log (Y_pos delta hx)]

end ModuliLowAux1533
