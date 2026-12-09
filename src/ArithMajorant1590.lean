import ArithSeriesCore1590

namespace OmegaSD1590
open Finset OmegaSD OmegaSDPlan


theorem bAF_multiplicative_of (hLocal : BwzLocal) (w : ℝ) (z : ℂ) :
    (bAF w z).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simpa only [bwz_eq_bAF] using hLocal.1 w z
  · intro m n h
    simpa only [bwz_eq_bAF] using hLocal.2.1 w z m n h

theorem bAF_two_pow_of (hLocal : BwzLocal) (w : ℝ) (z : ℂ) (j : ℕ) :
    bAF w z (2 ^ j) = dz (-z) (2 ^ j) := by
  simpa only [bwz_eq_bAF, dz_prime_pow _ Nat.prime_two] using hLocal.2.2.1 w z j

theorem bAF_odd_prime_pow_explicit_of (hLocal : BwzLocal) (w : ℝ) (z : ℂ)
    {q : ℕ} (hq : q.Prime) (ho : 2 < q) (j : ℕ) :
    bAF w z (q ^ j) = ∑ i ∈ range (j + 1),
      ((if i = 0 then 1 else 1 + eps w q : ℝ) : ℂ) * z ^ i * dzPP (-z) (j - i) := by
  rw [← bwz_eq_bAF, hLocal.2.2.2 w z q j hq ho]
  apply sum_congr rfl
  intro i hi
  by_cases hi0 : i = 0
  · simp [hi0]
  · simp only [if_neg hi0, eps]
    by_cases hqw : (q : ℝ) ≤ w
    · simp only [if_pos hqw, Complex.ofReal_add, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      have hn : (q : ℂ) - 2 ≠ 0 := by
        have : (q : ℂ) ≠ 2 := by exact_mod_cast (show q ≠ 2 by omega)
        exact sub_ne_zero.mpr this
      field_simp
      <;> ring
    · simp [hqw]

theorem bAF_odd_prime_pow_of (hLocal : BwzLocal) (w : ℝ) (z : ℂ)
    {q : ℕ} (hq : q.Prime) (ho : 2 < q) (j : ℕ) :
    bAF w z (q ^ j) = ∑ i ∈ range (j + 1),
      (hw w (q ^ i) : ℂ) * z ^ i * dz (-z) (q ^ (j - i)) := by
  rw [bAF_odd_prime_pow_explicit_of hLocal w z hq ho]
  simp only [hw_prime_pow w hq ho, dz_prime_pow _ hq]
theorem eps_nonneg (w : ℝ) {q : ℕ} (ho : 2 < q) : 0 ≤ eps w q := by
  have hqr : (2 : ℝ) < q := by exact_mod_cast ho
  unfold eps
  split_ifs <;> positivity

theorem eps_le_one (w : ℝ) {q : ℕ} (ho : 2 < q) : eps w q ≤ 1 := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  unfold eps
  split_ifs
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · norm_num

theorem hw_prime_pow_nonneg (w : ℝ) {q : ℕ} (hq : q.Prime) (ho : 2 < q) (j : ℕ) :
    0 ≤ hw w (q ^ j) := by
  rw [hw_prime_pow w hq ho]
  split_ifs
  · norm_num
  · linarith [eps_nonneg w ho]

theorem hw_prime_pow_le_two (w : ℝ) {q : ℕ} (hq : q.Prime) (ho : 2 < q) (j : ℕ) :
    hw w (q ^ j) ≤ 2 := by
  rw [hw_prime_pow w hq ho]
  split_ifs
  · norm_num
  · linarith [eps_le_one w ho]

theorem norm_bAF_odd_prime_pow_le (hLocal : BwzLocal) (w : ℝ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R)
    {q : ℕ} (hq : q.Prime) (ho : 2 < q) (j : ℕ) :
    ‖bAF w z (q ^ j)‖ ≤ 2 * cMajor R j := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  rw [bAF_odd_prime_pow_of hLocal w z hq ho]
  calc
    ‖∑ i ∈ range (j + 1), (hw w (q ^ i) : ℂ) * z ^ i * dz (-z) (q ^ (j - i))‖
        ≤ ∑ i ∈ range (j + 1), ‖(hw w (q ^ i) : ℂ) * z ^ i * dz (-z) (q ^ (j - i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ range (j + 1), 2 * (R ^ i * rPP R (j - i)) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hw_prime_pow_nonneg w hq ho i)]
      have hd : ‖dz (-z) (q ^ (j - i))‖ ≤ rPP R (j - i) := by
        rw [dz_prime_pow _ hq]
        exact norm_dzPP_le (by simpa using hz) _
      calc
        hw w (q ^ i) * ‖z‖ ^ i * ‖dz (-z) (q ^ (j - i))‖
          ≤ 2 * R ^ i * rPP R (j - i) :=
            mul_le_mul (mul_le_mul (hw_prime_pow_le_two w hq ho i)
              (pow_le_pow_left₀ (norm_nonneg z) hz i) (pow_nonneg (norm_nonneg z) i)
              (by norm_num)) hd (norm_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hR i))
        _ = 2 * (R ^ i * rPP R (j - i)) := by ring
    _ = 2 * cMajor R j := by rw [cMajor, mul_sum]

theorem bAF_odd_prime_first (hLocal : BwzLocal) (w : ℝ) (z : ℂ) {q : ℕ} (hq : q.Prime) (ho : 2 < q) :
    bAF w z q = (eps w q : ℂ) * z := by
  have h := bAF_odd_prime_pow_explicit_of hLocal w z hq ho 1
  simp [Finset.sum_range_succ] at h
  rw [h]
  ring

theorem norm_bAF_odd_prime_first_le (hLocal : BwzLocal) (w : ℝ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R)
    {q : ℕ} (hq : q.Prime) (ho : 2 < q) :
    ‖bAF w z q‖ ≤ R / ((q : ℝ) - 2) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hqr : (2 : ℝ) < q := by exact_mod_cast ho
  rw [bAF_odd_prime_first hLocal w z hq ho, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (eps_nonneg w ho)]
  unfold eps
  split_ifs
  · simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1 / ((q : ℝ) - 2))
  · simp only [zero_mul]
    exact div_nonneg hR (by linarith)

/-- Prime-power values of a majorant independent of w and z. -/
noncomputable def BPP (R : ℝ) (p j : ℕ) : ℝ :=
  if j = 0 then 1 else if p = 2 then rPP R j
    else if j = 1 then R / ((p : ℝ) - 2) else 2 * cMajor R j

@[simp] theorem BPP_zero_index (R : ℝ) (p : ℕ) : BPP R p 0 = 1 := by simp [BPP]

noncomputable def majorantAF (R : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (BPP R), by simp⟩

@[simp] theorem majorantAF_apply (R : ℝ) (n : ℕ) :
    majorantAF R n = if n = 0 then 0 else n.factorization.prod (BPP R) := rfl

theorem majorantAF_multiplicative (R : ℝ) : (majorantAF R).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp, ?_⟩
  intro m n hm hn hc
  simp only [majorantAF_apply, if_neg hm, if_neg hn, if_neg (Nat.mul_ne_zero hm hn)]
  rw [Nat.factorization_mul_of_coprime hc]
  apply Finsupp.prod_add_index_of_disjoint
  simpa [Nat.support_factorization] using hc.disjoint_primeFactors

theorem majorantAF_prime_pow (R : ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    majorantAF R (p ^ j) = BPP R p j := by
  rw [majorantAF_apply, if_neg (pow_ne_zero j hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index]
  simp

theorem BPP_nonneg {R : ℝ} (hR : 0 ≤ R) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    0 ≤ BPP R p j := by
  unfold BPP
  split_ifs with hj hp2 hj1
  · norm_num
  · exact rPP_nonneg hR j
  · have ho : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hpr : (2 : ℝ) < p := by exact_mod_cast ho
    exact div_nonneg hR (by linarith)
  · exact mul_nonneg (by norm_num) (cMajor_nonneg hR j)

theorem majorantAF_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : 0 ≤ majorantAF R n := by
  rw [majorantAF_apply]
  split_ifs with hn
  · exact le_rfl
  · apply prod_nonneg
    intro p hp
    exact BPP_nonneg hR (Nat.prime_of_mem_primeFactors (by
      simpa only [Nat.support_factorization] using hp)) _

theorem norm_bAF_prime_pow_le_BPP (hLocal : BwzLocal) (w : ℝ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R)
    {p : ℕ} (hp : p.Prime) (j : ℕ) : ‖bAF w z (p ^ j)‖ ≤ BPP R p j := by
  by_cases hj : j = 0
  · subst j
    rw [pow_zero, (bAF_multiplicative_of hLocal w z).1, norm_one, BPP_zero_index]
  by_cases hp2 : p = 2
  · subst p
    rw [BPP, if_neg hj, if_pos rfl, bAF_two_pow_of hLocal w z, dz_prime_pow _ Nat.prime_two]
    exact norm_dzPP_le (by simpa using hz) j
  have ho : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  rw [BPP, if_neg hj, if_neg hp2]
  by_cases hj1 : j = 1
  · subst j
    rw [if_pos rfl, pow_one]
    exact norm_bAF_odd_prime_first_le hLocal w hz hp ho
  · rw [if_neg hj1]
    exact norm_bAF_odd_prime_pow_le hLocal w hz hp ho j

theorem norm_bAF_le_majorantAF (hLocal : BwzLocal) (w : ℝ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖bAF w z n‖ ≤ majorantAF R n := by
  by_cases hn : n = 0
  · subst n; simp only [ArithmeticFunction.map_zero, norm_zero, le_refl]
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    (bAF_multiplicative_of hLocal w z) hn, majorantAF_apply, if_neg hn]
  simp only [Finsupp.prod, norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  exact norm_bAF_prime_pow_le_BPP hLocal w hz (Nat.prime_of_mem_primeFactors (by
    simpa only [Nat.support_factorization] using hp)) _


theorem nonnegative_multiplicative_summable (hEuler : EulerIneq)
    (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) (hfn : ∀ n, 0 ≤ f n)
    (hfs : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖f (p ^ j)‖))
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hus : Summable u)
    (hlocal : ∀ {p : ℕ}, p.Prime → (∑' j : ℕ, f (p ^ j)) ≤ 1 + u p) :
    Summable f ∧ (∀ t : Finset ℕ, ∑ n ∈ t, f n ≤ Real.exp (∑' n, u n)) := by
  classical
  have hbound : ∀ n, ∑ m ∈ Icc 1 n, f m ≤ Real.exp (∑' n, u n) := by
    intro n
    apply (hEuler f hfn hf.1 (fun m n h => hf.2 h) n).trans
    calc
      (∏ p ∈ (Icc 1 n).filter Nat.Prime, ∑ j ∈ range (n + 1), f (p ^ j))
        ≤ ∏ p ∈ (Icc 1 n).filter Nat.Prime, Real.exp (u p) := by
          apply prod_le_prod₀ (fun p hp => sum_nonneg (fun j hj => hfn _))
          intro p hp
          have hpp := (mem_filter.mp hp).2
          exact ((hfs hpp).of_norm.sum_le_tsum _ (fun j _ => hfn _)).trans
            ((hlocal hpp).trans (by simpa only [add_comm] using Real.add_one_le_exp (u p)))
      _ = Real.exp (∑ p ∈ (Icc 1 n).filter Nat.Prime, u p) := by rw [Real.exp_sum]
      _ ≤ Real.exp (∑' n, u n) := Real.exp_le_exp.mpr (hus.sum_le_tsum _ (fun n _ => hu n))
  have hsum : ∀ t : Finset ℕ, ∑ n ∈ t, f n ≤ Real.exp (∑' n, u n) := by
    intro t
    have hs : t.erase 0 ⊆ Icc 1 (t.sup id) := by
      intro n hn
      have hh := mem_erase.mp hn
      exact mem_Icc.mpr ⟨by omega, by simpa using (Finset.le_sup (f := id) hh.2)⟩
    have he : (∑ n ∈ t.erase 0, f n) = ∑ n ∈ t, f n := by
      by_cases h0 : 0 ∈ t
      · rw [sum_erase_eq_sub h0, ArithmeticFunction.map_zero, sub_zero]
      · rw [erase_eq_of_notMem h0]
    rw [← he]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hfn n)).trans (hbound _)
  exact ⟨summable_of_sum_le hfn hsum, hsum⟩
theorem odd_local_series_bound {R rho t K : ℝ} (hKpos : 0 < K)
    (hcg : ∀ j, cMajor R j ≤ K * rho ^ j) (hR : 0 ≤ R) (hrho : 1 < rho)
    (hRrho : R < rho) (ht : 0 ≤ t) (hrt : rho * t < 1)
    {q : ℕ} (hq : q.Prime) (ho : 2 < q) :
    Summable (fun j : ℕ => BPP R q j * t ^ j) ∧
      (∑' j : ℕ, BPP R q j * t ^ j) ≤
        1 + R / ((q : ℝ) - 2) * t +
          (2 * K * (rho * t) ^ 2) * (1 - rho * t)⁻¹ := by
  let F := fun j : ℕ => BPP R q j * t ^ j
  let A := 2 * K * (rho * t) ^ 2
  have hp : 0 < rho := by linarith
  have hK : 0 ≤ K := hKpos.le
  have hrt0 : 0 ≤ rho * t := mul_nonneg hp.le ht
  have hg : HasSum (fun n : ℕ => A * (rho * t) ^ n) (A * (1 - rho * t)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (show ‖rho * t‖ < 1 by
      rwa [Real.norm_eq_abs, abs_of_nonneg hrt0])).mul_left A
  have hn : ∀ n, 0 ≤ F (n + 2) := fun n => mul_nonneg (BPP_nonneg hR hq _) (pow_nonneg ht _)
  have hb : ∀ n : ℕ, F (n + 2) ≤ A * (rho * t) ^ n := by
    intro n
    dsimp [F, A]
    rw [BPP, if_neg (by omega), if_neg (by omega : q ≠ 2), if_neg (by omega)]
    calc
      2 * cMajor R (n + 2) * t ^ (n + 2)
        ≤ 2 * (K * rho ^ (n + 2)) * t ^ (n + 2) := by
          gcongr
          exact hcg (n + 2)
      _ = 2 * K * (rho * t) ^ 2 * (rho * t) ^ n := by
        rw [mul_pow, mul_pow, pow_add, pow_add]
        ring
  have hsTail : Summable (fun n : ℕ => F (n + 2)) := hg.summable.of_nonneg_of_le hn hb
  have hs : Summable F := (summable_nat_add_iff 2).mp hsTail
  refine ⟨hs, ?_⟩
  have htail := hsTail.tsum_le_tsum hb hg.summable
  rw [hg.tsum_eq] at htail
  rw [← hs.sum_add_tsum_nat_add 2]
  have hfirst : (∑ j ∈ range 2, F j) = 1 + R / ((q : ℝ) - 2) * t := by
    simp [F, BPP, sum_range_succ, show q ≠ 2 by omega]
  rw [hfirst]
  exact add_le_add_right htail _

noncomputable def weightedMajorantAF (R sigma : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => majorantAF R n * (n : ℝ) ^ (-sigma), by simp⟩

@[simp] theorem weightedMajorantAF_apply (R sigma : ℝ) (n : ℕ) :
    weightedMajorantAF R sigma n = majorantAF R n * (n : ℝ) ^ (-sigma) := rfl

theorem weightedMajorantAF_multiplicative (R sigma : ℝ) :
    (weightedMajorantAF R sigma).IsMultiplicative := by
  refine ⟨by simp [((majorantAF_multiplicative R).1)], ?_⟩
  intro m n hc
  simp only [weightedMajorantAF_apply, (majorantAF_multiplicative R).2 hc,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem weightedMajorantAF_nonneg {R : ℝ} (hR : 0 ≤ R) (sigma : ℝ) (n : ℕ) :
    0 ≤ weightedMajorantAF R sigma n :=
  mul_nonneg (majorantAF_nonneg hR n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem weightedMajorantAF_prime_pow (R sigma : ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    weightedMajorantAF R sigma (p ^ j) = BPP R p j * ((p : ℝ) ^ (-sigma)) ^ j := by
  rw [weightedMajorantAF_apply, majorantAF_prime_pow R hp, Nat.cast_pow,
    ← Real.rpow_pow_comm (Nat.cast_nonneg p)]

@[simp] theorem BPP_two (R : ℝ) (j : ℕ) : BPP R 2 j = rPP R j := by
  by_cases hj : j = 0
  · subst j; simp
  · simp [BPP, hj]

theorem two_local_series_hasSum (R sigma : ℝ) (hs : 0 < sigma) :
    HasSum (fun j : ℕ => weightedMajorantAF R sigma (2 ^ j))
      ((1 - (2 : ℝ) ^ (-sigma)) ^ (-R)) := by
  simp only [weightedMajorantAF_prime_pow R sigma Nat.prime_two, BPP_two]
  exact rPP_hasSum R (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem exists_majorant_parameters {R : ℝ} (hR3 : R < 3) :
    ∃ sigma rho : ℝ, 1 / 2 < sigma ∧ sigma < 1 ∧ 1 < rho ∧ R < rho ∧
      rho * (3 : ℝ) ^ (-sigma) < 1 := by
  obtain ⟨rho, hrhomax, hrho3⟩ := exists_between (show max 1 R < (3 : ℝ) by
    exact max_lt (by norm_num) hR3)
  have hrho : 1 < rho := lt_of_le_of_lt (le_max_left _ _) hrhomax
  have hRrho : R < rho := lt_of_le_of_lt (le_max_right _ _) hrhomax
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hratio : Real.log rho / Real.log 3 < 1 := by
    rw [div_lt_one hlog3]
    exact Real.log_lt_log (by linarith) hrho3
  obtain ⟨sigma, hsmax, hs1⟩ := exists_between
    (show max (1 / 2 : ℝ) (Real.log rho / Real.log 3) < 1 by
      exact max_lt (by norm_num) hratio)
  have hs : 1 / 2 < sigma := lt_of_le_of_lt (le_max_left _ _) hsmax
  have hrhos : rho < (3 : ℝ) ^ sigma := by
    rw [Real.lt_rpow_iff_log_lt (by linarith : 0 < rho) (by norm_num : (0 : ℝ) < 3)]
    exact (div_lt_iff₀ hlog3).mp (lt_of_le_of_lt (le_max_right _ _) hsmax)
  refine ⟨sigma, rho, hs, hs1, hrho, hRrho, ?_⟩
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
    div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
  exact hrhos

noncomputable def tailBudget (K rho sigma : ℝ) : ℝ :=
  2 * K * rho ^ 2 / (1 - rho * (3 : ℝ) ^ (-sigma))

theorem odd_weighted_local_bound {R rho sigma K : ℝ} (hKpos : 0 < K)
    (hcg : ∀ j, cMajor R j ≤ K * rho ^ j) (hR : 0 ≤ R)
    (hrho : 1 < rho) (hRrho : R < rho) (hsigma : 0 < sigma)
    (hrt3 : rho * (3 : ℝ) ^ (-sigma) < 1)
    {q : ℕ} (hq : q.Prime) (ho : 2 < q) :
    Summable (fun j : ℕ => ‖weightedMajorantAF R sigma (q ^ j)‖) ∧
      (∑' j : ℕ, weightedMajorantAF R sigma (q ^ j)) ≤
        1 + 3 * R * (q : ℝ) ^ (-sigma - 1) +
          tailBudget K rho sigma * (q : ℝ) ^ (-2 * sigma) := by
  have hp : 0 < rho := by linarith
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  have hqpos : (0 : ℝ) < q := by linarith
  let t := (q : ℝ) ^ (-sigma)
  have ht : 0 ≤ t := Real.rpow_nonneg hqpos.le _
  have htle : t ≤ (3 : ℝ) ^ (-sigma) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hqr (by linarith)
  have hrt : rho * t < 1 :=
    (mul_le_mul_of_nonneg_left htle hp.le).trans_lt hrt3
  obtain ⟨hss, hbb⟩ := odd_local_series_bound hKpos hcg hR hrho hRrho ht hrt hq ho
  have heq : (fun j : ℕ => weightedMajorantAF R sigma (q ^ j)) =
      (fun j : ℕ => BPP R q j * t ^ j) := by
    funext j
    exact weightedMajorantAF_prime_pow R sigma hq j
  have hssf : Summable (fun j : ℕ => weightedMajorantAF R sigma (q ^ j)) := by
    rw [heq]
    exact hss
  refine ⟨hssf.norm, ?_⟩
  rw [heq]
  apply hbb.trans
  have hfirst : R / ((q : ℝ) - 2) * t ≤ 3 * R * (q : ℝ) ^ (-sigma - 1) := by
    have hd : 1 / ((q : ℝ) - 2) ≤ 3 / (q : ℝ) := by
      apply (div_le_div_iff₀ (by linarith) hqpos).mpr
      nlinarith
    calc
      R / ((q : ℝ) - 2) * t = R * t * (1 / ((q : ℝ) - 2)) := by ring
      _ ≤ R * t * (3 / (q : ℝ)) := mul_le_mul_of_nonneg_left hd (mul_nonneg hR ht)
      _ = 3 * R * (q : ℝ) ^ (-sigma - 1) := by
        rw [Real.rpow_sub hqpos, Real.rpow_one]
        dsimp [t]
        ring
  have hd3 : 0 < 1 - rho * (3 : ℝ) ^ (-sigma) := by linarith
  have hdinv : (1 - rho * t)⁻¹ ≤ (1 - rho * (3 : ℝ) ^ (-sigma))⁻¹ :=
    inv_anti₀ hd3 (sub_le_sub_left (mul_le_mul_of_nonneg_left htle hp.le) 1)
  have htail : (2 * K * (rho * t) ^ 2) * (1 - rho * t)⁻¹ ≤
      tailBudget K rho sigma * (q : ℝ) ^ (-2 * sigma) := by
    calc
      (2 * K * (rho * t) ^ 2) * (1 - rho * t)⁻¹
        ≤ (2 * K * (rho * t) ^ 2) * (1 - rho * (3 : ℝ) ^ (-sigma))⁻¹ :=
          mul_le_mul_of_nonneg_left hdinv (by
            exact mul_nonneg (mul_nonneg (by norm_num) hKpos.le) (sq_nonneg _))
      _ = tailBudget K rho sigma * (q : ℝ) ^ (-2 * sigma) := by
        have ht2 : t ^ 2 = (q : ℝ) ^ (-2 * sigma) := by
          dsimp [t]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
          congr 1
          ring
        rw [mul_pow, ht2]
        unfold tailBudget
        ring
  exact add_le_add (add_le_add_right hfirst 1) htail

noncomputable def primeBudget (R K rho sigma : ℝ) (n : ℕ) : ℝ :=
  (if n = 2 then (1 - (2 : ℝ) ^ (-sigma)) ^ (-R) else 0) +
    3 * R * (n : ℝ) ^ (-sigma - 1) + tailBudget K rho sigma * (n : ℝ) ^ (-2 * sigma)

theorem primeBudget_nonneg {R rho sigma K : ℝ} (hKpos : 0 < K) (hR : 0 ≤ R) (hrho : 1 < rho)
    (hRrho : R < rho) (hsigma : 0 < sigma) (hrt3 : rho * (3 : ℝ) ^ (-sigma) < 1)
    (n : ℕ) : 0 ≤ primeBudget R K rho sigma n := by
  have h2 : 0 < 1 - (2 : ℝ) ^ (-sigma) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (show -sigma < 0 by linarith)
    linarith
  have htail : 0 ≤ tailBudget K rho sigma := by
    unfold tailBudget
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKpos.le)
      (sq_nonneg _)) (by linarith)
  unfold primeBudget
  apply add_nonneg
  · apply add_nonneg
    · split_ifs
      · exact (Real.rpow_pos_of_pos h2 _).le
      · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by norm_num) hR) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact mul_nonneg htail (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem primeBudget_summable (R K rho : ℝ) {sigma : ℝ} (hsigma : 1 / 2 < sigma) :
    Summable (primeBudget R K rho sigma) := by
  apply Summable.add
  · apply Summable.add
    · exact (hasSum_ite_eq (2 : ℕ) ((1 - (2 : ℝ) ^ (-sigma)) ^ (-R))).summable
    · exact (Real.summable_nat_rpow.mpr (by linarith : -sigma - 1 < -1)).mul_left (3 * R)
  · exact (Real.summable_nat_rpow.mpr (by linarith : -2 * sigma < -1)).mul_left
      (tailBudget K rho sigma)

theorem weightedMajorantAF_summable (hEuler : EulerIneq) {R rho sigma K : ℝ}
    (hKpos : 0 < K) (hcg : ∀ j, cMajor R j ≤ K * rho ^ j) (hR : 0 ≤ R) (hrho : 1 < rho)
    (hRrho : R < rho) (hsigma : 1 / 2 < sigma)
    (hrt3 : rho * (3 : ℝ) ^ (-sigma) < 1) :
    Summable (weightedMajorantAF R sigma) ∧
      ∀ t : Finset ℕ, ∑ n ∈ t, weightedMajorantAF R sigma n ≤
        Real.exp (∑' n, primeBudget R K rho sigma n) := by
  have hspos : 0 < sigma := by linarith
  have hnon : ∀ n, 0 ≤ weightedMajorantAF R sigma n := weightedMajorantAF_nonneg hR sigma
  apply nonnegative_multiplicative_summable hEuler _ (weightedMajorantAF_multiplicative R sigma) hnon
    (u := primeBudget R K rho sigma)
  · intro p hp
    by_cases hp2 : p = 2
    · subst p
      exact (two_local_series_hasSum R sigma hspos).summable.norm
    · exact (odd_weighted_local_bound hKpos hcg hR hrho hRrho hspos hrt3 hp (by
        have := hp.two_le; omega)).1
  · exact primeBudget_nonneg hKpos hR hrho hRrho hspos hrt3
  · exact primeBudget_summable R K rho hsigma
  · intro p hp
    by_cases hp2 : p = 2
    · subst p
      rw [(two_local_series_hasSum R sigma hspos).tsum_eq]
      unfold primeBudget
      rw [if_pos rfl]
      have htail : 0 ≤ tailBudget K rho sigma := by
        unfold tailBudget
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKpos.le)
          (sq_nonneg _)) (by linarith)
      have hterm1 : 0 ≤ 3 * R * (2 : ℝ) ^ (-sigma - 1) := by positivity
      have hterm2 : 0 ≤ tailBudget K rho sigma * (2 : ℝ) ^ (-2 * sigma) := by positivity
      norm_num only [Nat.cast_ofNat]
      linarith
    · have ho : 2 < p := by have := hp.two_le; omega
      have hb := (odd_weighted_local_bound hKpos hcg hR hrho hRrho hspos hrt3 hp ho).2
      simpa only [primeBudget, if_neg hp2, zero_add, add_assoc] using hb


theorem arithMaj (hLocal : BwzLocal) (hEuler : EulerIneq) (hSeries : MajSeries) : ArithMaj := by
  intro R hR hR3
  obtain ⟨sigma, rho, hs, hs1, hrho, hRrho, hrt3⟩ := exists_majorant_parameters hR3
  obtain ⟨K0, hK0⟩ := hSeries R rho hR.le hRrho hrho
  let K := max K0 1
  have hK : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hcg : ∀ j, cMajor R j ≤ K * rho ^ j := by
    intro j
    have hj : cMajor R j ≤ K0 * rho ^ j := by
      simpa only [cMajor, rPP_eq_asc] using hK0 j
    exact hj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _))
  obtain ⟨hsum, hbound⟩ := weightedMajorantAF_summable hEuler hK hcg hR.le hrho hRrho hs hrt3
  refine ⟨sigma, Real.exp (∑' n, primeBudget R K rho sigma n), majorantAF R, hs1, ?_, ?_⟩
  · intro n
    exact hbound (Icc 1 n)
  · intro w hw z hz m
    rw [bwz_eq_bAF]
    exact norm_bAF_le_majorantAF hLocal w hz m


end OmegaSD1590
