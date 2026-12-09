import SharpSquare1552
import ModuliAuxDimension
import RoughCertificate1555

namespace SharpRoughRest1555
open Finset Filter

lemma Lw_one_pos (W : ℝ) : 0 < Moduli.Lw W 1 := by
  simp only [Moduli.Lw, Nat.primeFactors_one, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, ite_true, mul_one]
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  exact div_pos (by linarith) (by linarith)

lemma log_Lw_one (W : ℝ) :
    Real.log (Moduli.Lw W 1) =
      ∑ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, Real.log ((p : ℝ) / (p-1)) := by
  simp only [Moduli.Lw, Nat.primeFactors_one, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, ite_true, mul_one]
  apply Real.log_prod
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  exact ne_of_gt (div_pos (by linarith) (by linarith))

lemma log_factor_bound {p : ℕ} (hp : 3 ≤ p) :
    Real.log ((p : ℝ)/(p-1)) ≤ (1 : ℝ)/p + (1/(p-2)-1/p) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (p : ℝ)) (by linarith : 0 < (p : ℝ)-1))
  have he : (p : ℝ)/(p-1)-1 = 1/(p-1) := by field_simp [ne_of_gt (by linarith : 0 < (p : ℝ)-1)]; ring
  rw [he] at h
  have hh : (1 : ℝ)/(p-1) ≤ 1/(p-2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

lemma cW_upper (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w →
      |Moduli.Vsum c w - Real.log c| ≤ C/w)
    {W : ℝ} (hW : 2 ≤ W) :
    Moduli.Lw W 1 ≤ Real.exp (C / Real.log 2 + 3) / Real.log 2 * Real.log (W+1) := by
  classical
  let s := (Icc 1 ⌊W⌋₊).filter Nat.Prime
  let t := s.erase 2
  have h2 : 2 ∈ s := by
    simp only [s, mem_filter, mem_Icc]
    exact ⟨⟨by norm_num, (Nat.le_floor_iff (by linarith : 0 ≤ W)).mpr hW⟩, Nat.prime_two⟩
  have ht : ∀ q ∈ t, 3 ≤ q := by
    intro q hq
    obtain ⟨hne, hqs⟩ := Finset.mem_erase.mp hq
    have hp := (Finset.mem_filter.mp hqs).2.two_le
    omega
  have hsub : t ⊆ ModuliAux.oddInterval 2 (W+1) := by
    intro q hq
    have hqs := (Finset.mem_erase.mp hq).2
    have hp := Finset.mem_filter.mp hqs
    have hqW : (q : ℝ) ≤ W := (Nat.le_floor_iff (by linarith : 0 ≤ W)).mp (Finset.mem_Icc.mp hp.1).2
    exact (ModuliAux.mem_oddInterval_iff 2 (W+1) q).mpr
      ⟨hp.2, ht q hq, by exact_mod_cast hp.2.two_le, by linarith⟩
  have hrec : (∑ q ∈ t, (1 : ℝ)/q) ≤
      Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 1/3 := by
    apply le_trans _ (ModuliAux.interval_reciprocal_sum_le C hC hb (by norm_num) (by linarith : (2 : ℝ) < W+1))
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q _ _
    positivity
  have hcorr := ModuliAux.correction_sum_le_three_halves t ht
  have htlog : (∑ q ∈ t, Real.log ((q : ℝ)/(q-1))) ≤
      (∑ q ∈ t, (1 : ℝ)/q) + 3/2 := by
    calc
      _ ≤ ∑ q ∈ t, ((1 : ℝ)/q + (1/(q-2)-1/q)) :=
        Finset.sum_le_sum fun q hq => log_factor_bound (ht q hq)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : Real.log (Moduli.Lw W 1) ≤
      Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 3 := by
    rw [log_Lw_one]
    have hs := Finset.sum_erase_add s (fun q : ℕ => Real.log ((q : ℝ)/(q-1))) h2
    change (∑ q ∈ t, Real.log ((q : ℝ)/(q-1))) + Real.log ((2 : ℝ)/(2-1)) = _ at hs
    norm_num at hs
    change (∑ q ∈ s, Real.log ((q : ℝ)/(q-1))) ≤ _
    linarith
  have hlogp : 0 < Real.log (W+1)/Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) ModuliAux.log_two_pos
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (Lw_one_pos W)] at he
  calc
    _ ≤ Real.exp (Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 3) := he
    _ = _ := by
      rw [show Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 3 =
        Real.log (Real.log (W+1)/Real.log 2) + (C/Real.log 2 + 3) by ring]
      rw [Real.exp_add, Real.exp_log hlogp]
      ring


open SharpSquare1552 (Q shift)

/-- This includes negative w and the natural arguments 0 and 1. -/
theorem Lw_small {w : ℝ} (hw : w < 2) (n : ℕ) : Moduli.Lw w n = 1 := by
  classical
  have hf : ∀ p ∈ n.primeFactors, w < (p : ℝ) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have he : (Icc 1 ⌊w⌋₊).filter Nat.Prime = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
    have hfloor : ⌊w⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr hw
    have := (mem_Icc.mp hpI).2
    have := hpP.two_le
    omega
  unfold Moduli.Lw
  rw [he, prod_empty, ite_eq_left hf, mul_one]

noncomputable def rough (ν : ℤ) (x w : ℝ) : Finset ℕ :=
  (Q ν x).filter fun q => ∀ p ∈ (shift ν q).primeFactors, w < (p : ℝ)

lemma rough_eq_explicit (ν : ℤ) (x w : ℝ) :
    rough ν x w = (Icc 1 ((⌊x⌋₊ : ℤ) + ν).toNat).filter fun q : ℕ =>
      q.Prime ∧ x/2 < (q : ℝ) ∧
        ∀ p ∈ (((q : ℤ) - ν).toNat).primeFactors, w < (p : ℝ) := by
  classical
  ext q
  change q ∈ (Q ν x).filter (fun q => ∀ p ∈ (shift ν q).primeFactors, w < (p : ℝ)) ↔ _
  rw [mem_filter, mem_filter, SharpSquare1552.mem_Q, mem_Icc]
  simp only [shift]
  constructor
  · rintro ⟨⟨hp, hlo, hhi⟩, hf⟩
    have hz : (q : ℤ) ≤ (⌊x⌋₊ : ℤ) + ν := by exact_mod_cast hhi
    exact ⟨⟨hp.one_le, by omega⟩, hp, hlo, hf⟩
  · rintro ⟨⟨hq1, hqhi⟩, hp, hlo, hf⟩
    have hz : (q : ℤ) ≤ (⌊x⌋₊ : ℤ) + ν := by omega
    exact ⟨⟨hp, hlo, by exact_mod_cast hz⟩, hf⟩

lemma rough_small (ν : ℤ) (x : ℝ) {w : ℝ} (hw : w < 2) :
    rough ν x w = Q ν x := by
  classical
  apply filter_eq_self.mpr
  intro q _ p hp
  have h2 : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  linarith

/-- In fact the small-w count works for every integer shift, including zero. -/
theorem small_w_count (hD : Moduli.DyadicIn) (ν : ℤ) :
    ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ, w < 2 →
      c*x/Real.log x ≤ Moduli.Lw w 1 * (rough ν x w).card := by
  obtain ⟨c0, hc0, hQ⟩ := SharpSquare1552.dyadic_Q_lower hD
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (hQ ν)
  refine ⟨c0/4, x0, by positivity, ?_⟩
  intro x hx w hw
  rw [Lw_small hw, one_mul, rough_small ν x hw]
  convert hx0 x hx using 1
  ring

/-- The large-w upper bound from BandEst also controls all smaller real w. -/
theorem uniform_cW (hB : Moduli.BandEst) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ w : ℝ,
      w ≤ Real.exp (Real.log x ^ (1/2 : ℝ)) →
      Moduli.Lw w 1 ≤ C * (Real.log x ^ (1/2 : ℝ) + 1) := by
  obtain ⟨B, hB0, hb⟩ := hB
  let K := Real.exp (B/Real.log 2 + 3)/Real.log 2
  have hK : 0 < K := div_pos (Real.exp_pos _) (Real.log_pos (by norm_num))
  refine ⟨K+1, by positivity, ?_⟩
  intro x hx w hw
  have ht : 0 ≤ Real.log x ^ (1/2 : ℝ) := Real.rpow_nonneg (Real.log_nonneg hx) _
  by_cases hw2 : w < 2
  · rw [Lw_small hw2]
    nlinarith
  · have hwu : w+1 ≤ 2 * Real.exp (Real.log x ^ (1/2 : ℝ)) := by
      have := Real.one_le_exp ht
      linarith
    have hlog := Real.log_le_log (show (0 : ℝ) < w+1 by linarith) hwu
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
    have hl2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hu := cW_upper B hB0 hb (le_of_not_gt hw2)
    change Moduli.Lw w 1 ≤ K * Real.log (w+1) at hu
    nlinarith

lemma Lw_of_rough {w : ℝ} {n : ℕ}
    (hf : ∀ p ∈ n.primeFactors, w < (p : ℝ)) : Moduli.Lw w n = Moduli.Lw w 1 := by
  unfold Moduli.Lw
  rw [ite_eq_left hf]
  simp only [Nat.primeFactors_one, notMem_empty, IsEmpty.forall_iff,
    implies_true, ite_true]

/-- All growth choices are made before w. The certificate is polynomial. -/
lemma eventually_log_bound (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧
      2*C*(Real.log x ^ (1/2 : ℝ) + 1) ≤ Real.log (x/4) := by
  have ht := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (max 1 (8*C)))
  have hL := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*Real.log 4))
  filter_upwards [ht, hL, eventually_ge_atTop (4 : ℝ)] with x ht hL hx
  have hx0 : 0 < x := by linarith
  have hsq := Real.sq_sqrt (Real.log_nonneg (show 1 ≤ x by linarith))
  have hc := square_certificate C (Real.sqrt (Real.log x)) hC
    ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)
  rw [hsq] at hc
  rw [Real.sqrt_eq_rpow] at hc
  refine ⟨by linarith, ?_⟩
  rw [Real.log_div hx0.ne' (by norm_num)]
  linarith

/-- Signed-shift geometry, strictly away from the truncated-toNat edge. -/
lemma shifted_lower {ν : ℤ} {x : ℝ} (hx : 4*((ν.natAbs : ℝ)+1) ≤ x)
    {q : ℕ} (hq : q ∈ Q ν x) : x/4 < (shift ν q : ℝ) := by
  have habs : (ν.natAbs : ℝ) < x/2 := by
    have : (0 : ℝ) ≤ ν.natAbs := Nat.cast_nonneg _
    linarith
  have hb := SharpSquare1552.shift_bounds habs hq
  have hz : ((shift ν q : ℕ) : ℤ) = (q : ℤ)-ν := Int.toNat_of_nonneg hb.1.le
  have he : (shift ν q : ℝ) = (q : ℝ)-(ν : ℝ) := by exact_mod_cast hz
  have hν : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
    have hh : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ) := Int.cast_le.mpr Int.le_natAbs
    simpa only [Int.cast_natCast] using hh
  have hlo := ((SharpSquare1552.mem_Q ν x q).mp hq).2.1
  linarith

/-- No parity or nonzero assumption is needed for the pointwise part. -/
theorem pointwise (hB : Moduli.BandEst) (ν : ℤ) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
      w ≤ Real.exp (Real.log x ^ (1/2 : ℝ)) → ∀ q ∈ rough ν x w,
      Moduli.Lw w 1 ≤ |(if (shift ν q).Prime then Real.log (shift ν q) else 0)
        - Moduli.Lw w (shift ν q)| := by
  obtain ⟨C, hC, hu⟩ := uniform_cW hB
  have hall : ∀ᶠ x : ℝ in atTop, ∀ w : ℝ,
      w ≤ Real.exp (Real.log x ^ (1/2 : ℝ)) → ∀ q ∈ rough ν x w,
      Moduli.Lw w 1 ≤ |(if (shift ν q).Prime then Real.log (shift ν q) else 0)
        - Moduli.Lw w (shift ν q)| := by
    filter_upwards [eventually_log_bound C hC.le,
      eventually_ge_atTop (4*((ν.natAbs : ℝ)+1))] with x hlog hx w hw q hq
    obtain ⟨hqQ, hf⟩ := mem_filter.mp hq
    have hcw := hu x hlog.1 w hw
    have hx0 : 0 < x := by linarith [hlog.1]
    have hn := shifted_lower hx hqQ
    have hlogn := Real.log_le_log (show (0 : ℝ) < x/4 by positivity) hn.le
    have htwice : 2*Moduli.Lw w 1 ≤ Real.log (shift ν q) := by
      linarith [hlog.2]
    rw [Lw_of_rough hf]
    by_cases hp : (shift ν q).Prime
    · rw [ite_eq_left hp]
      apply le_trans _ (le_abs_self _)
      linarith
    · rw [ite_eq_right hp, zero_sub, abs_neg]
      exact le_abs_self _
  exact eventually_atTop.mp hall

theorem small_w_count_explicit (hD : Moduli.DyadicIn) (ν : ℤ) :
    ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ, w < 2 →
      c*x/Real.log x ≤ Moduli.Lw w 1 *
        (((Icc 1 ((⌊x⌋₊ : ℤ)+ν).toNat).filter fun q : ℕ =>
          q.Prime ∧ x/2 < (q : ℝ) ∧
          ∀ p ∈ (((q : ℤ)-ν).toNat).primeFactors, w < (p : ℝ)).card : ℝ) := by
  simpa only [rough_eq_explicit] using small_w_count hD ν

theorem uniform_cW_threshold (hB : Moduli.BandEst) :
    ∃ C x0 : ℝ, 0 < C ∧ ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
      w ≤ Real.exp (Real.log x ^ (1/2 : ℝ)) →
      Moduli.Lw w 1 ≤ C*(Real.log x ^ (1/2 : ℝ)+1) := by
  obtain ⟨C, hC, hu⟩ := uniform_cW hB
  exact ⟨C, 1, hC, hu⟩

theorem pointwise_explicit (hB : Moduli.BandEst) (ν : ℤ) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
      w ≤ Real.exp (Real.log x ^ (1/2 : ℝ)) →
      ∀ q ∈ ((Icc 1 ((⌊x⌋₊ : ℤ)+ν).toNat).filter fun q : ℕ =>
          q.Prime ∧ x/2 < (q : ℝ) ∧
          ∀ p ∈ (((q : ℤ)-ν).toNat).primeFactors, w < (p : ℝ)),
        Moduli.Lw w 1 ≤
          |(if (((q : ℤ)-ν).toNat).Prime then Real.log (((q : ℤ)-ν).toNat) else 0)
            - Moduli.Lw w (((q : ℤ)-ν).toNat)| := by
  obtain ⟨x0, hp⟩ := pointwise hB ν
  refine ⟨x0, ?_⟩
  intro x hx w hw q hq
  have hq' : q ∈ rough ν x w := by
    rw [rough_eq_explicit]
    exact hq
  exact hp x hx w hw q hq'

/-- Concrete boundary pins distinguish p<w from p<=w, and include the convention at zero. -/
theorem cutoff_pins : Moduli.Lw (3/2) 2 = 1 ∧ Moduli.Lw 2 2 = 0 ∧
    Moduli.Lw 2 1 = 2 ∧ Moduli.Lw 2 0 = 2 := by
  refine ⟨Lw_small (by norm_num) 2, ?_⟩
  have h2 : (Icc 1 2).filter Nat.Prime = {2} := by decide
  norm_num [Moduli.Lw, Nat.primeFactors, h2]

theorem negative_w_pins : Moduli.Lw (-5) 0 = 1 ∧ Moduli.Lw (-5) 1 = 1 ∧
    Moduli.Lw (-5) 6 = 1 := by
  exact ⟨Lw_small (by norm_num) 0, Lw_small (by norm_num) 1, Lw_small (by norm_num) 6⟩

/-- A shifted value 1 is rough, nonprime, and satisfies the inequality with equality. -/
theorem shifted_one_pin : 3 ∈ rough 2 3 2 ∧ shift 2 3 = 1 ∧
    |(if (shift 2 3).Prime then Real.log (shift 2 3) else 0)
      - Moduli.Lw 2 (shift 2 3)| = Moduli.Lw 2 1 := by
  have hm : 3 ∈ Q 2 3 := by
    apply (SharpSquare1552.mem_Q 2 3 3).mpr
    norm_num
  refine ⟨mem_filter.mpr ⟨hm, ?_⟩, by norm_num [shift], ?_⟩
  · norm_num [shift]
  · rw [show shift 2 3 = 1 by norm_num [shift]]
    simp only [Nat.not_prime_one, ite_false, zero_sub, abs_neg]
    exact abs_of_pos (Lw_one_pos 2)

/-- A control rejecting the same pointwise assertion without its eventual threshold. -/
theorem small_x_failure : 5 ∈ rough 2 4 0 ∧
    |(if (shift 2 5).Prime then Real.log (shift 2 5) else 0)
      - Moduli.Lw 0 (shift 2 5)| < Moduli.Lw 0 1 := by
  have hm : 5 ∈ Q 2 4 := by
    apply (SharpSquare1552.mem_Q 2 4 5).mpr
    norm_num
  constructor
  · apply mem_filter.mpr
    refine ⟨hm, ?_⟩
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  · rw [Lw_small (by norm_num : (0 : ℝ)<2), Lw_small (by norm_num : (0 : ℝ)<2)]
    rw [show shift 2 5 = 3 by norm_num [shift]]
    norm_num only [Nat.cast_ofNat, Nat.prime_three, ite_true]
    apply abs_lt.mpr
    have hlo := Real.log_pos (by norm_num : (1 : ℝ)<3)
    have hhi := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ)<3) (by norm_num : (3 : ℝ)≠1)
    constructor <;> linarith

/-- The conditional assembly has CORE written out, with no definition hiding its content. -/
theorem assemble (_hBV : BV.BVIn) (_hF : FundLemma.Lower)
    (hD : Moduli.DyadicIn) (hB : Moduli.BandEst)
    (hCORE : ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c x3 : ℝ, 0 < c ∧
      ∀ x : ℝ, x3 ≤ x → ∀ w : ℝ, 2 ≤ w →
      w ≤ Real.exp (Real.log x ^ (1/2 : ℝ)) →
      c*x/Real.log x ≤ Moduli.Lw w 1 *
        (((Icc 1 ((⌊x⌋₊ : ℤ)+ν).toNat).filter fun q : ℕ =>
          q.Prime ∧ x/2 < (q : ℝ) ∧
          ∀ p ∈ (((q : ℤ)-ν).toNat).primeFactors, w < (p : ℝ)).card : ℝ)) :
    ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c C x3 : ℝ, 0 < c ∧
      ∀ x : ℝ, x3 ≤ x → ∀ w : ℝ,
      w ≤ Real.exp (Real.log x ^ (1/2 : ℝ)) →
      c*x/Real.log x ≤ Moduli.Lw w 1 *
        (((Icc 1 ((⌊x⌋₊ : ℤ)+ν).toNat).filter fun q : ℕ =>
          q.Prime ∧ x/2 < (q : ℝ) ∧
          ∀ p ∈ (((q : ℤ)-ν).toNat).primeFactors, w < (p : ℝ)).card : ℝ) ∧
      Moduli.Lw w 1 ≤ C*(Real.log x ^ (1/2 : ℝ)+1) ∧
      ∀ q ∈ ((Icc 1 ((⌊x⌋₊ : ℤ)+ν).toNat).filter fun q : ℕ =>
          q.Prime ∧ x/2 < (q : ℝ) ∧
          ∀ p ∈ (((q : ℤ)-ν).toNat).primeFactors, w < (p : ℝ)),
        Moduli.Lw w 1 ≤
          |(if (((q : ℤ)-ν).toNat).Prime then Real.log (((q : ℤ)-ν).toNat) else 0)
            - Moduli.Lw w (((q : ℤ)-ν).toNat)| := by
  intro ν hν hEven
  obtain ⟨cc, xc, hcc, hc⟩ := hCORE ν hν hEven
  obtain ⟨cs, xs, hcs, hs⟩ := small_w_count hD ν
  obtain ⟨C, _, hu⟩ := uniform_cW hB
  obtain ⟨xp, hp⟩ := pointwise hB ν
  refine ⟨min cc cs, C, max 2 (max xc (max xs xp)), lt_min hcc hcs, ?_⟩
  intro x hx w hw
  have hxs : 2 ≤ x ∧ xc ≤ x ∧ xs ≤ x ∧ xp ≤ x := by
    simpa only [max_le_iff] using hx
  have hxx : 1 ≤ x := by linarith [hxs.1]
  have hmono : ∀ d : ℝ, min cc cs ≤ d →
      min cc cs * x / Real.log x ≤ d*x/Real.log x := by
    intro d hd
    have hnonneg : 0 ≤ x / Real.log x :=
      div_nonneg (by linarith [hxs.1]) (Real.log_nonneg hxx)
    have hh := mul_le_mul_of_nonneg_right hd hnonneg
    simpa only [mul_div_assoc] using hh
  refine ⟨?_, hu x hxx w hw, ?_⟩
  · by_cases hw2 : w < 2
    · have hh := (hmono cs (min_le_right _ _)).trans (hs x hxs.2.2.1 w hw2)
      simpa only [rough_eq_explicit] using hh
    · exact (hmono cc (min_le_left _ _)).trans
        (hc x hxs.2.1 w (le_of_not_gt hw2) hw)
  · intro q hq
    have hq' : q ∈ rough ν x w := by
      rw [rough_eq_explicit]
      exact hq
    exact hp x hxs.2.2.2 w hw q hq'

end SharpRoughRest1555
