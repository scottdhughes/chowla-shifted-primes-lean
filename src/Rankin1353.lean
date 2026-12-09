import DkPlan
namespace Rankin1353
open Finset ArithmeticFunction
noncomputable def V (δ : ℝ) : ArithmeticFunction ℝ := prodPrimeFactors (fun p => (p : ℝ)^δ)
noncomputable def B (δ : ℝ) : ArithmeticFunction ℝ := prodPrimeFactors (fun p => 2*(p : ℝ)^δ+1)

lemma V_prime (δ : ℝ) (p : ℕ) (hp : p.Prime) : V δ p = (p : ℝ)^δ := by
  simp [V, prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]
lemma B_prime (δ : ℝ) (p : ℕ) (hp : p.Prime) : B δ p = 2*(p : ℝ)^δ+1 := by
  simp [B, prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]
lemma V_eq (δ : ℝ) (n : ℕ) (hn : Squarefree n) : V δ n = (n : ℝ)^δ := by
  rw [V, prodPrimeFactors_apply hn.ne_zero, Real.finsetProd_rpow _ _ (fun p hp => Nat.cast_nonneg p) δ]
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
lemma B_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ B δ n := by
  unfold B prodPrimeFactors
  dsimp
  split_ifs
  · rfl
  · apply prod_nonneg; intros; positivity

lemma sum_relation (δ : ℝ) (g : ℕ) (hg : Squarefree g) :
    (g.divisors.card : ℝ) * (∑ e ∈ g.divisors, (e : ℝ)^δ) = ∑ e ∈ g.divisors, B δ e := by
  classical
  have hv := (IsMultiplicative.prodPrimeFactors (fun p => (p : ℝ)^δ)).prodPrimeFactors_one_add_of_squarefree hg
  have hb := (IsMultiplicative.prodPrimeFactors (fun p => 2*(p : ℝ)^δ+1)).prodPrimeFactors_one_add_of_squarefree hg
  have hz := (isMultiplicative_zeta.natCast (R := ℝ)).prodPrimeFactors_one_add_of_squarefree hg
  simp only [natCoe_apply] at hz
  change (∏ p ∈ g.primeFactors, (1+V δ p)) = _ at hv
  change (∏ p ∈ g.primeFactors, (1+B δ p)) = ∑ e ∈ g.divisors, B δ e at hb
  have hvs : (∏ p ∈ g.primeFactors, (1+(p : ℝ)^δ)) = ∑ e ∈ g.divisors, (e : ℝ)^δ := by
    calc
      _ = ∏ p ∈ g.primeFactors, (1+V δ p) := by
        apply prod_congr rfl; intro p hp; rw [V_prime _ _ (Nat.prime_of_mem_primeFactors hp)]
      _ = _ := hv.trans (sum_congr rfl (fun e he => V_eq δ e (hg.squarefree_of_dvd (Nat.dvd_of_mem_divisors he))))
  have hzs : (∏ p ∈ g.primeFactors, (2:ℝ)) = (g.divisors.card : ℝ) := by
    have hpz (p : ℕ) (hp : p ∈ g.primeFactors) : (zeta p : ℝ) = 1 := by
      simp [zeta_apply_ne (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hdz (e : ℕ) (he : e ∈ g.divisors) : (zeta e : ℝ) = 1 := by
      have he0 : e ≠ 0 := by
        intro he0; subst e
        have := Nat.dvd_of_mem_divisors he
        simp at this
        exact hg.ne_zero this
      simp [zeta_apply_ne he0]
    have hleft : (∏ p ∈ g.primeFactors, (1+(zeta p : ℝ))) = ∏ p ∈ g.primeFactors, (2:ℝ) := by
      apply prod_congr rfl
      intro p hp
      rw [hpz p hp]
      norm_num
    have hright : (∑ e ∈ g.divisors, (zeta e : ℝ)) = (g.divisors.card : ℝ) := by
      calc
        _ = ∑ e ∈ g.divisors, (1:ℝ) := sum_congr rfl hdz
        _ = _ := by simp
    rw [hleft, hright] at hz
    exact hz
  rw [← hvs, ← hzs, ← prod_mul_distrib, ← hb]
  apply prod_congr rfl
  intro p hp
  rw [B_prime _ _ (Nat.prime_of_mem_primeFactors hp)]
  ring

lemma local_rankin (δ E : ℝ) (hδ : 0 ≤ δ) (hE : 0 < E) (g : ℕ) (hg : Squarefree g) :
    E^δ * (((g.divisors.filter (fun e : ℕ => E < (e : ℝ))).card : ℝ)^2) ≤
      ∑ e ∈ g.divisors, B δ e := by
  classical
  let a : ℝ := ((g.divisors.filter (fun e : ℕ => E < (e : ℝ))).card : ℝ)
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have ha : a ≤ (g.divisors.card : ℝ) := by
    dsimp [a]
    exact_mod_cast (card_filter_le (s := g.divisors) (p := fun e : ℕ => E < (e : ℝ)))
  have ht : E^δ*a ≤ ∑ e ∈ g.divisors, (e : ℝ)^δ := by
    calc
      _ = ∑ e ∈ g.divisors.filter (fun e : ℕ => E < (e : ℝ)), E^δ := by simp [a, mul_comm]
      _ ≤ ∑ e ∈ g.divisors.filter (fun e : ℕ => E < (e : ℝ)), (e : ℝ)^δ := by
        apply sum_le_sum; intro e he
        exact Real.rpow_le_rpow (le_of_lt hE) (le_of_lt (mem_filter.mp he).2) hδ
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e he hnot => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc
    _ = a*(E^δ*a) := by ring
    _ ≤ (g.divisors.card : ℝ)*(∑ e ∈ g.divisors, (e : ℝ)^δ) :=
      mul_le_mul ha ht (by positivity) (Nat.cast_nonneg _)
    _ = _ := sum_relation δ g hg

lemma PP_prime (w : ℝ) (h : ℤ) (p : ℕ) (hp : p ∈ DkPlan.PP w h) : p.Prime :=
  (mem_filter.mp (mem_filter.mp hp).1).2
lemma P_squarefree (w : ℝ) (h : ℤ) : Squarefree (DkPlan.Pw w h) := by
  unfold DkPlan.Pw
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (PP_prime w h p hp) (PP_prime w h q hq)).mpr hpq
  · intro p hp; exact (PP_prime w h p hp).squarefree
lemma P_factors (w : ℝ) (h : ℤ) : (DkPlan.Pw w h).primeFactors = DkPlan.PP w h :=
  Nat.primeFactors_prod (PP_prime w h)
noncomputable def W (δ : ℝ) : ArithmeticFunction ℝ :=
  prodPrimeFactors (fun p => (2*(p : ℝ)^δ+1)/(p : ℝ))
lemma W_prime (δ : ℝ) (p : ℕ) (hp : p.Prime) :
    W δ p = (2*(p : ℝ)^δ+1)/(p : ℝ) := by
  simp [W, prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]
lemma W_eq (δ : ℝ) (n : ℕ) (hn : Squarefree n) : W δ n = B δ n / (n : ℝ) := by
  rw [W, prodPrimeFactors_apply hn.ne_zero, B, prodPrimeFactors_apply hn.ne_zero,
    prod_div_distrib]
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

lemma divisors_gcd (P n : ℕ) (hP : Squarefree P) :
    (Nat.gcd P n).divisors = P.divisors.filter (fun e => e ∣ n) := by
  classical
  have hg : Squarefree (Nat.gcd P n) := hP.squarefree_of_dvd (Nat.gcd_dvd_left P n)
  ext e
  have hP0 : P ≠ 0 := hP.ne_zero
  have hg0 : Nat.gcd P n ≠ 0 := hg.ne_zero
  simp [Nat.mem_divisors, hP0, hg0, Nat.dvd_gcd_iff]

lemma multiples_bound (d : ℕ) (hd : d ≠ 0) (x : ℝ) (hx : 0 ≤ x) :
    (((Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n)).card : ℝ) ≤ x/(d : ℝ) := by
  classical
  have hs : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext n; simp; omega
  rw [hs, Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hx) (Nat.cast_nonneg _))

lemma sum_gcd_bound (δ x : ℝ) (hx : 0 ≤ x) (P : ℕ) (hP : Squarefree P) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ e ∈ (Nat.gcd P n).divisors, B δ e) ≤
      x * ∑ e ∈ P.divisors, B δ e / (e : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ e ∈ P.divisors, if e ∣ n then B δ e else 0 := by
      apply sum_congr rfl; intro n hn
      rw [divisors_gcd P n hP, sum_filter]
    _ = ∑ e ∈ P.divisors, ∑ n ∈ Icc 1 ⌊x⌋₊, if e ∣ n then B δ e else 0 := sum_comm
    _ ≤ ∑ e ∈ P.divisors, x*(B δ e/(e : ℝ)) := by
      apply sum_le_sum; intro e he
      have he0 : e ≠ 0 := by
        intro hz; subst e
        exact hP.ne_zero (by simpa using Nat.dvd_of_mem_divisors he)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      calc
        _ ≤ (x/(e : ℝ))*B δ e := mul_le_mul_of_nonneg_right (multiples_bound e he0 x hx) (B_nonneg δ e)
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm

lemma weighted_sum (δ x E : ℝ) (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hE : 0 < E)
    (P : ℕ) (hP : Squarefree P) :
    E^δ * (∑ n ∈ Icc 1 ⌊x⌋₊,
      (((P.divisors.filter (fun e : ℕ => e ∣ n ∧ E < (e : ℝ))).card : ℝ)^2)) ≤
      x * ∑ e ∈ P.divisors, B δ e/(e : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, E^δ *
      (((P.divisors.filter (fun e : ℕ => e ∣ n ∧ E < (e : ℝ))).card : ℝ)^2) := mul_sum _ _ _
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ e ∈ (Nat.gcd P n).divisors, B δ e := by
      apply sum_le_sum; intro n hn
      have hg := hP.squarefree_of_dvd (Nat.gcd_dvd_left P n)
      have hf : (Nat.gcd P n).divisors.filter (fun e : ℕ => E < (e : ℝ)) =
          P.divisors.filter (fun e : ℕ => e ∣ n ∧ E < (e : ℝ)) := by
        rw [divisors_gcd P n hP, filter_filter]
      rw [← hf]
      exact local_rankin δ E hδ hE (Nat.gcd P n) hg
    _ ≤ _ := sum_gcd_bound δ x hx P hP

lemma sum_B_div (δ : ℝ) (P : ℕ) (hP : Squarefree P) :
    (∑ e ∈ P.divisors, B δ e/(e : ℝ)) =
      ∏ p ∈ P.primeFactors, (1+(2*(p : ℝ)^δ+1)/(p : ℝ)) := by
  classical
  have ht := (IsMultiplicative.prodPrimeFactors (fun p => (2*(p : ℝ)^δ+1)/(p : ℝ))).prodPrimeFactors_one_add_of_squarefree hP
  change (∏ p ∈ P.primeFactors, (1+W δ p)) = ∑ e ∈ P.divisors, W δ e at ht
  calc
    _ = ∑ e ∈ P.divisors, W δ e := by
      apply sum_congr rfl; intro e he
      exact (W_eq δ e (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors he))).symm
    _ = _ := ht.symm.trans (prod_congr rfl (fun p hp => by rw [W_prime δ p (Nat.prime_of_mem_primeFactors hp)]))
lemma prime_power_bound (w : ℝ) (hw : 2 ≤ w) (p : ℕ) (hp : p.Prime)
    (hpw : (p : ℝ) ≤ w) : (p : ℝ)^(1/Real.log w) ≤ 3 := by
  have wp : 0 < Real.log w := Real.log_pos (by linarith)
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Real.rpow_def_of_pos pp]
  calc
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
      rw [mul_one_div, div_le_one wp]
      exact Real.log_le_log pp hpw)
    _ ≤ 3 := Real.exp_one_lt_three.le

lemma product_bound (D : ℝ) (hD : ∀ y : ℝ, 2 ≤ y →
    |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ)/(p : ℝ) - Real.log (Real.log y)| ≤ D)
    (h : ℤ) (w : ℝ) (hw : 2 ≤ w) :
    (∏ p ∈ DkPlan.PP w h, (1+(2*(p : ℝ)^(1/Real.log w)+1)/(p : ℝ))) ≤
      Real.exp (7*D) * Real.log w^7 := by
  classical
  have wp : 0 < Real.log w := Real.log_pos (by linarith)
  let primes := (Icc 1 ⌊w⌋₊).filter Nat.Prime
  have hsub : DkPlan.PP w h ⊆ primes := filter_subset _ _
  have hsum : (∑ p ∈ DkPlan.PP w h, (1 : ℝ)/(p : ℝ)) ≤
      ∑ p ∈ primes, (1 : ℝ)/(p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  calc
    _ ≤ ∏ p ∈ DkPlan.PP w h, Real.exp (7/(p : ℝ)) := by
      apply prod_le_prod₀
      · intro p hp; positivity
      · intro p hp
        have pp := PP_prime w h p hp
        have pp0 : (0 : ℝ) < p := by exact_mod_cast pp.pos
        have hpw : (p : ℝ) ≤ w := by
          have hpf := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
          exact (Nat.cast_le.mpr hpf).trans (Nat.floor_le (by linarith))
        have hb := prime_power_bound w hw p pp hpw
        calc
          _ ≤ 1+7/(p : ℝ) := add_le_add_right (div_le_div_of_nonneg_right (show 2*(p : ℝ)^(1/Real.log w)+1 ≤ 7 by linarith) (le_of_lt pp0)) 1
          _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (7/(p : ℝ))
    _ = Real.exp (7 * ∑ p ∈ DkPlan.PP w h, (1 : ℝ)/(p : ℝ)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl; intros; ring
    _ ≤ Real.exp (7 * ∑ p ∈ primes, (1 : ℝ)/(p : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ ≤ Real.exp (7*(Real.log (Real.log w)+D)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hd := (abs_le.mp (hD w hw)).2
      dsimp [primes]
      linarith
    _ = _ := by
      rw [show 7*(Real.log (Real.log w)+D) = 7*D+Real.log (Real.log w)*7 by ring,
        Real.exp_add, Real.exp_mul (Real.log (Real.log w)) 7, Real.exp_log wp]
      norm_num [Real.rpow_natCast]

theorem rankin : DkPlan.Rankin := by
  intro hr
  obtain ⟨D,hD⟩ := hr
  refine ⟨Real.exp (7*D), ?_⟩
  intro h x w E hh hx hw hE
  have wp : 0 < Real.log w := Real.log_pos (by linarith)
  have ep : 0 < E := by linarith
  have ht := weighted_sum (1/Real.log w) x E (by positivity) (by linarith) ep
    (DkPlan.Pw w h) (P_squarefree w h)
  rw [sum_B_div _ _ (P_squarefree w h), P_factors] at ht
  have hf := product_bound D hD h w hw
  have he : 0 < E^(1/Real.log w) := Real.rpow_pos_of_pos ep _
  have hfinal : E^(1/Real.log w) * (∑ n ∈ Icc 1 ⌊x⌋₊,
      (((DkPlan.Pw w h).divisors.filter (fun e : ℕ => e ∣ n ∧ E < (e : ℝ))).card : ℝ)^2) ≤
      x * (Real.exp (7*D) * Real.log w^7) :=
    ht.trans (mul_le_mul_of_nonneg_left hf (by linarith))
  rw [Real.rpow_neg (le_of_lt ep)]
  calc
    _ ≤ (x * (Real.exp (7*D) * Real.log w^7)) / E^(1/Real.log w) := by
      apply (le_div_iff₀ he).mpr
      simpa [mul_comm] using hfinal
    _ = _ := by ring
end Rankin1353
