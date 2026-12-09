import Mathlib
import SharpSquare1552

/-!
# Elementary arithmetic bounds for Proposition 4 (second sentence)

Self-contained finite-sum bounds used in the Selberg sieve upper bound (`SharpLogUpper`):
1. Harmonic sum bounds: `harmonic_le_one_add_log`, `harmonic_ge_log_succ`, `harmonic_ge_half_log_two_mul`.
2. Squarefree divisor sum: `sum_nine_omega_le` (`∑_{1 ≤ d ≤ Y, sqfree d} 9^{ω(d)} ≤ Y (1 + log Y)^9`).
3. Squarefull `τ_3` sum: `sum_tau3_squarefull_le` (`∑_{1 ≤ s ≤ N, squarefull s} τ_3(s) / s ≤ exp 48`).
4. Coprime harmonic lower bound: `coprime_harmonic_ge` (`∑_{n ≤ t, (n, K) = 1} 1/n ≥ (φ(K)/K) * (1/2) log(2t)`).
5. Cubic moment of `F(n) = (n / φ(n))^3` and triple sum via AM-GM: `sum_F_cube_le`, `sum_F_triple_le`.
6. Interval residue-class count: `card_Ioc_mod_err` (`|#{q ∈ Ioc a b : q % d = c} - (b - a)/d| ≤ 1`).
-/

namespace SharpLogArith

open Finset
open scoped ArithmeticFunction.omega

/-! ## 1. Harmonic sum bounds -/

/-- `∑_{n=1}^N 1/n ≤ 1 + log N` for `1 ≤ N`. -/
theorem harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by
      ext k; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hNpos hN1pos)
    rw [Real.log_div hNpos.ne' hN1pos.ne'] at hlog
    have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
      push_cast
      have : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by field_simp; ring
      linarith
    linarith

/-- `log (N + 1) ≤ ∑_{n=1}^N 1/n`. -/
theorem harmonic_ge_log_succ (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by
      ext k; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN2pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hN2pos hN1pos)
    rw [Real.log_div hN2pos.ne' hN1pos.ne'] at hlog
    have hstep : Real.log ((N + 2 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      have : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 = 1 / ((N : ℝ) + 1) := by field_simp; ring
      linarith
    linarith

/-- For every real `t ≥ 1`, `(1/2) log(2t) ≤ ∑_{n=1}^{⌊t⌋₊} 1/n`. -/
theorem harmonic_ge_half_log_two_mul {t : ℝ} (ht : 1 ≤ t) :
    (1 / 2 : ℝ) * Real.log (2 * t) ≤ ∑ n ∈ Icc 1 ⌊t⌋₊, (1 : ℝ) / (n : ℝ) := by
  by_cases ht2 : t < 2
  · have hfl : ⌊t⌋₊ = 1 := Nat.floor_eq_iff (by linarith) |>.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl]
    simp only [Icc_self, sum_singleton, Nat.cast_one, div_one]
    have h1 : Real.log (2 * t) ≤ Real.log 4 := Real.log_le_log (by linarith) (by linarith)
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · push Not at ht2
    have h1 : Real.log t ≤ Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log (by linarith)
      push_cast
      exact (Nat.lt_floor_add_one t).le
    have h2 : Real.log (2 * t) ≤ 2 * Real.log t := by
      rw [show (2 : ℝ) * Real.log t = Real.log (t ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num]
      apply Real.log_le_log (by linarith)
      nlinarith
    have h3 := harmonic_ge_log_succ ⌊t⌋₊
    linarith

/-! ## 2. Squarefree divisor sum `∑ 9^{ω(d)}` -/

lemma omega_eq_card_primeFactors (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

lemma primeFactors_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨q, hq, hqp⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    have := ((hS q hq).eq_one_or_self_of_dvd p hqp).resolve_left hp.ne_one
    rwa [this]
  · intro hp
    exact ⟨hS p hp, Finset.dvd_prod_of_mem _ hp,
      (Finset.prod_pos (fun q hq => (hS q hq).pos)).ne'⟩

/-- For squarefree `d ≠ 0`, `((k + 1) : ℝ)^{ω(d)} = ∑_{a ∣ d} k^{ω(a)}`. -/
lemma pow_succ_omega_eq_sum_divisors {d : ℕ} (hd : Squarefree d) (k : ℕ) :
    (((k + 1 : ℕ) : ℝ)) ^ (ω d) = ∑ a ∈ d.divisors, (k : ℝ) ^ (ω a) := by
  classical
  have hd0 : d ≠ 0 := hd.ne_zero
  have hbij : (∑ a ∈ d.divisors, (k : ℝ) ^ (ω a)) =
      ∑ S ∈ d.primeFactors.powerset, (k : ℝ) ^ S.card := by
    symm
    refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      refine Nat.mem_divisors.mpr ⟨?_, hd0⟩
      have hdvd : (∏ p ∈ S, p) ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
      rwa [Nat.prod_primeFactors_of_squarefree hd] at hdvd
    · intro S1 hS1 S2 hS2 heq
      have h1 := primeFactors_prod_of_primes (fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS1 hp))
      have h2 := primeFactors_prod_of_primes (fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS2 hp))
      rw [← h1, ← h2, heq]
    · intro a ha
      obtain ⟨had, _⟩ := Nat.mem_divisors.mp ha
      have ha_sq : Squarefree a := hd.squarefree_of_dvd had
      refine ⟨a.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono had hd0),
        Nat.prod_primeFactors_of_squarefree ha_sq⟩
    · intro S hS
      have hpf := primeFactors_prod_of_primes (fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp))
      rw [omega_eq_card_primeFactors, hpf]
  rw [hbij, omega_eq_card_primeFactors]
  have hprod : (∑ S ∈ d.primeFactors.powerset, (k : ℝ) ^ S.card) =
      ∏ _p ∈ d.primeFactors, (1 + (k : ℝ)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl (fun S _ => by simp)
  rw [hprod, Finset.prod_const]
  push_cast
  ring

/-- `∑_{1 ≤ d ≤ N, sqfree d} k^{ω(d)} / d ≤ (∑_{n=1}^N 1/n)^k`. -/
theorem sum_pow_omega_div_le (k N : ℕ) :
    (∑ d ∈ (Icc 1 N).filter Squarefree, ((k : ℝ) ^ (ω d)) / (d : ℝ)) ≤
      (∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ)) ^ k := by
  classical
  let SF := (Icc 1 N).filter Squarefree
  induction k with
  | zero =>
    rw [pow_zero]
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have h1SF : 1 ∈ SF := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one⟩
      have hsum : (∑ d ∈ SF, ((0 : ℝ) ^ (ω d)) / (d : ℝ)) = 1 := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro d hd hd1
          have hd_pos : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
          have hpf : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
          have hω : ω d ≠ 0 := by
            rw [omega_eq_card_primeFactors]
            exact hpf.card_pos.ne'
          simp [zero_pow hω]
        · intro h; exact (h h1SF).elim
      change (∑ d ∈ SF, (((0 : ℕ) : ℝ) ^ (ω d)) / (d : ℝ)) ≤ 1
      simp only [Nat.cast_zero]
      rw [hsum]
  | succ k ih =>
    rw [pow_succ]
    have hstep1 :
        (∑ d ∈ SF, (((k + 1 : ℕ) : ℝ) ^ (ω d)) / (d : ℝ)) =
        ∑ p ∈ SF.sigma (fun d => d.divisors), ((k : ℝ) ^ (ω p.2)) / (p.1 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [pow_succ_omega_eq_sum_divisors (mem_filter.mp hd).2 k, Finset.sum_div]
    rw [hstep1]
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
    have hmaps : ∀ p ∈ SF.sigma (fun d => d.divisors), f p ∈ SF ×ˢ Icc 1 N := by
      intro ⟨d, a⟩ hp
      obtain ⟨hdSF, haD⟩ := Finset.mem_sigma.mp hp
      dsimp only at hdSF haD
      obtain ⟨hdI, hdSq⟩ := mem_filter.mp hdSF
      obtain ⟨hd1, hdN⟩ := mem_Icc.mp hdI
      obtain ⟨had, _⟩ := Nat.mem_divisors.mp haD
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos had (by omega)
      have haN : a ≤ N := (Nat.le_of_dvd (by omega) had).trans hdN
      have hb1 : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd (by omega) had) ha1
      have hbN : d / a ≤ N := (Nat.div_le_self d a).trans hdN
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, haN⟩, hdSq.squarefree_of_dvd had⟩,
        mem_Icc.mpr ⟨hb1, hbN⟩⟩
    have hinj : Set.InjOn f (SF.sigma (fun d => d.divisors)) := by
      intro ⟨d1, a1⟩ hp1 ⟨d2, a2⟩ hp2 heq
      have h1 : a1 = a2 := congrArg Prod.fst heq
      have h2 : d1 / a1 = d2 / a2 := congrArg Prod.snd heq
      have hd1 : a1 ∣ d1 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp1).2).1
      have hd2 : a2 ∣ d2 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp2).2).1
      have hd_eq : d1 = d2 := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h2, h1]
      subst hd_eq h1; rfl
    have hle :
        (∑ p ∈ SF.sigma (fun d => d.divisors), ((k : ℝ) ^ (ω p.2)) / (p.1 : ℝ)) ≤
        ∑ q ∈ SF ×ˢ Icc 1 N, (((k : ℝ) ^ (ω q.1)) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2 : ℝ)) := by
      let G : ℕ × ℕ → ℝ := fun q => (((k : ℝ) ^ (ω q.1)) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2 : ℝ))
      calc
        _ = ∑ p ∈ SF.sigma (fun d => d.divisors), G (f p) := by
          refine Finset.sum_congr rfl (fun ⟨d, a⟩ hp => ?_)
          have had : a ∣ d := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1
          have hd_eq : (a : ℝ) * ((d / a : ℕ) : ℝ) = (d : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' had
          dsimp [f, G]
          rw [mul_one_div, div_div, hd_eq]
        _ = ∑ q ∈ (SF.sigma (fun d => d.divisors)).image f, G q :=
          (Finset.sum_image (f := G) hinj).symm
        _ ≤ ∑ q ∈ SF ×ˢ Icc 1 N, G q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun q _ _ => by dsimp [G]; positivity)
    calc
      (∑ p ∈ SF.sigma (fun d => d.divisors), ((k : ℝ) ^ (ω p.2)) / (p.1 : ℝ))
          ≤ ∑ q ∈ SF ×ˢ Icc 1 N, (((k : ℝ) ^ (ω q.1)) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2 : ℝ)) := hle
      _ = (∑ a ∈ SF, ((k : ℝ) ^ (ω a)) / (a : ℝ)) * (∑ b ∈ Icc 1 N, (1 : ℝ) / (b : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        dsimp only
        exact (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ)) ^ k * (∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg (fun _ _ => by positivity))

/-- `∑_{1 ≤ d ≤ Y, sqfree d} 9^{ω(d)} ≤ Y (1 + log Y)^9` for `1 ≤ Y`. -/
theorem sum_nine_omega_le {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ d ∈ (Icc 1 ⌊Y⌋₊).filter Squarefree, (9 : ℝ) ^ (ω d)) ≤ Y * (1 + Real.log Y) ^ 9 := by
  have hN1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ Y by simpa using hY)
  have hY0 : 0 ≤ Y := by linarith
  have hH : (∑ n ∈ Icc 1 ⌊Y⌋₊, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log Y := by
    have h1 := harmonic_le_one_add_log ⌊Y⌋₊ hN1
    have h2 : Real.log (⌊Y⌋₊ : ℝ) ≤ Real.log Y :=
      Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hY0)
    linarith
  calc
    (∑ d ∈ (Icc 1 ⌊Y⌋₊).filter Squarefree, (9 : ℝ) ^ (ω d))
        ≤ ∑ d ∈ (Icc 1 ⌊Y⌋₊).filter Squarefree, Y * (((9 : ℝ) ^ (ω d)) / (d : ℝ)) := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hdI := mem_Icc.mp (mem_filter.mp hd).1
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hdY : (d : ℝ) ≤ Y := (Nat.le_floor_iff hY0).mp hdI.2
      rw [mul_div_assoc', le_div_iff₀ hdpos]
      have h9nn : (0 : ℝ) ≤ (9 : ℝ) ^ (ω d) := by positivity
      nlinarith
    _ = Y * ∑ d ∈ (Icc 1 ⌊Y⌋₊).filter Squarefree, (((9 : ℕ) : ℝ) ^ (ω d)) / (d : ℝ) := by
      rw [← Finset.mul_sum]; norm_num
    _ ≤ Y * (∑ n ∈ Icc 1 ⌊Y⌋₊, (1 : ℝ) / (n : ℝ)) ^ 9 :=
      mul_le_mul_of_nonneg_left (sum_pow_omega_div_le 9 ⌊Y⌋₊) hY0
    _ ≤ Y * (1 + Real.log Y) ^ 9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hH 9) hY0

/-! ## 3. Squarefull `τ_3` sum `∑_{s squarefull} τ_3(s)/s ≤ exp 48` -/

/-- Number of ordered triples `(a, b, c)` of positive integers with `a * b * c = n`. -/
def tau3 (n : ℕ) : ℕ :=
  (((n.divisors ×ˢ n.divisors) ×ˢ n.divisors).filter (fun t => t.1.1 * t.1.2 * t.2 = n)).card

lemma tau3_one : tau3 1 = 1 := by decide

/-- `tau3` is multiplicative on coprime positive integers. -/
theorem tau3_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    tau3 (a * b) = tau3 a * tau3 b := by
  classical
  let SA := ((a.divisors ×ˢ a.divisors) ×ˢ a.divisors).filter (fun t => t.1.1 * t.1.2 * t.2 = a)
  let SB := ((b.divisors ×ˢ b.divisors) ×ˢ b.divisors).filter (fun t => t.1.1 * t.1.2 * t.2 = b)
  let SAB := (((a * b).divisors ×ˢ (a * b).divisors) ×ˢ (a * b).divisors).filter
    (fun t => t.1.1 * t.1.2 * t.2 = a * b)
  change SAB.card = SA.card * SB.card
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p _ => ((p.1.1.1 * p.2.1.1, p.1.1.2 * p.2.1.2), p.1.2 * p.2.2)) ?_ ?_ ?_
  · intro ⟨⟨⟨a1, a2⟩, a3⟩, ⟨⟨b1, b2⟩, b3⟩⟩ hp
    obtain ⟨hA, hB⟩ := mem_product.mp hp
    obtain ⟨hAprod, hAeq⟩ := mem_filter.mp hA
    obtain ⟨hBprod, hBeq⟩ := mem_filter.mp hB
    have hmul : (a1 * b1) * (a2 * b2) * (a3 * b3) = a * b := by
      calc (a1 * b1) * (a2 * b2) * (a3 * b3) = (a1 * a2 * a3) * (b1 * b2 * b3) := by ring
        _ = a * b := by rw [hAeq, hBeq]
    have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩, hmul⟩
    · exact Nat.mem_divisors.mpr ⟨⟨(a2 * b2) * (a3 * b3), by linarith⟩, hab0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨(a1 * b1) * (a3 * b3), by linarith⟩, hab0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨(a1 * b1) * (a2 * b2), by linarith⟩, hab0⟩
  · intro ⟨⟨⟨a1, a2⟩, a3⟩, ⟨⟨b1, b2⟩, b3⟩⟩ hp1 ⟨⟨⟨c1, c2⟩, c3⟩, ⟨⟨d1, d2⟩, d3⟩⟩ hp2 heq
    have hA1 := (mem_filter.mp (mem_product.mp hp1).1).2
    have hB1 := (mem_filter.mp (mem_product.mp hp1).2).2
    have hA2 := (mem_filter.mp (mem_product.mp hp2).1).2
    have hB2 := (mem_filter.mp (mem_product.mp hp2).2).2
    have split_eq : ∀ x1 y1 x2 y2 : ℕ, x1 ∣ a → x2 ∣ a → y1 ∣ b → y2 ∣ b →
        x1 * y1 = x2 * y2 → x1 = x2 ∧ y1 = y2 := by
      intro x1 y1 x2 y2 hx1 hx2 hy1 hy2 hxy
      have hc1 : Nat.Coprime x1 y2 := (hcop.coprime_dvd_left hx1).coprime_dvd_right hy2
      have hc2 : Nat.Coprime x2 y1 := (hcop.coprime_dvd_left hx2).coprime_dvd_right hy1
      have h12 : x1 ∣ x2 := hc1.dvd_of_dvd_mul_right ⟨y1, by linarith⟩
      have h21 : x2 ∣ x1 := hc2.dvd_of_dvd_mul_right ⟨y2, by linarith⟩
      have hx : x1 = x2 := Nat.dvd_antisymm h12 h21
      have hxpos : 0 < x1 := Nat.pos_of_dvd_of_pos hx1 (Nat.pos_of_ne_zero ha)
      exact ⟨hx, Nat.eq_of_mul_eq_mul_left hxpos (hx ▸ hxy)⟩
    have he1 : a1 * b1 = c1 * d1 := congrArg (fun t => t.1.1) heq
    have he2 : a2 * b2 = c2 * d2 := congrArg (fun t => t.1.2) heq
    have he3 : a3 * b3 = c3 * d3 := congrArg (fun t => t.2) heq
    obtain ⟨h1a, h1b⟩ := split_eq a1 b1 c1 d1 ⟨a2 * a3, by linarith⟩ ⟨c2 * c3, by linarith⟩
      ⟨b2 * b3, by linarith⟩ ⟨d2 * d3, by linarith⟩ he1
    obtain ⟨h2a, h2b⟩ := split_eq a2 b2 c2 d2 ⟨a1 * a3, by linarith⟩ ⟨c1 * c3, by linarith⟩
      ⟨b1 * b3, by linarith⟩ ⟨d1 * d3, by linarith⟩ he2
    obtain ⟨h3a, h3b⟩ := split_eq a3 b3 c3 d3 ⟨a1 * a2, by linarith⟩ ⟨c1 * c2, by linarith⟩
      ⟨b1 * b2, by linarith⟩ ⟨d1 * d2, by linarith⟩ he3
    subst h1a h1b h2a h2b h3a h3b; rfl
  · intro ⟨⟨x, y⟩, z⟩ hxyz
    have heq := (mem_filter.mp hxyz).2
    have hfactor : ∀ w : ℕ, w ∣ a * b → Nat.gcd w a * Nat.gcd w b = w := by
      intro w hw
      apply Nat.dvd_antisymm
      · have hc : Nat.Coprime (Nat.gcd w a) (Nat.gcd w b) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right w a)).coprime_dvd_right (Nat.gcd_dvd_right w b)
        exact hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left w a) (Nat.gcd_dvd_left w b)
      · have h1 : w ∣ Nat.gcd w a * b := by
          have : Nat.gcd (w * b) (a * b) = Nat.gcd w a * b := Nat.gcd_mul_right w b a
          rw [← this]
          exact Nat.dvd_gcd (dvd_mul_right w b) hw
        have h2 : w ∣ Nat.gcd w a * Nat.gcd w b := by
          have : Nat.gcd (Nat.gcd w a * w) (Nat.gcd w a * b) = Nat.gcd w a * Nat.gcd w b :=
            Nat.gcd_mul_left (Nat.gcd w a) w b
          rw [← this]
          exact Nat.dvd_gcd (dvd_mul_left w (Nat.gcd w a)) h1
        exact h2
    have hx : x ∣ a * b := ⟨y * z, by linarith⟩
    have hy : y ∣ a * b := ⟨x * z, by linarith⟩
    have hz : z ∣ a * b := ⟨x * y, by linarith⟩
    let a1 := Nat.gcd x a; let b1 := Nat.gcd x b
    let a2 := Nat.gcd y a; let b2 := Nat.gcd y b
    let a3 := Nat.gcd z a; let b3 := Nat.gcd z b
    have h1 : a1 * b1 = x := hfactor x hx
    have h2 : a2 * b2 = y := hfactor y hy
    have h3 : a3 * b3 = z := hfactor z hz
    have hprod : (a1 * a2 * a3) * (b1 * b2 * b3) = a * b := by
      calc (a1 * a2 * a3) * (b1 * b2 * b3) = (a1 * b1) * (a2 * b2) * (a3 * b3) := by ring
        _ = x * y * z := by rw [h1, h2, h3]
        _ = a * b := heq
    have hca : Nat.Coprime (b1 * b2 * b3) a :=
      ((hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right x b)).mul_left
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right y b))).mul_left
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right z b))
    have hcb : Nat.Coprime (a1 * a2 * a3) b :=
      ((hcop.coprime_dvd_left (Nat.gcd_dvd_right x a)).mul_left
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right y a))).mul_left
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right z a))
    have ha_eq : a1 * a2 * a3 = a := by
      apply Nat.dvd_antisymm
      · exact hcb.dvd_of_dvd_mul_right ⟨b1 * b2 * b3, by linarith⟩
      · exact hca.symm.dvd_of_dvd_mul_right ⟨b, by linarith⟩
    have hb_eq : b1 * b2 * b3 = b :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) (by rw [ha_eq] at hprod; exact hprod)
    refine ⟨(((a1, a2), a3), ((b1, b2), b3)), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x a, ha⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right y a, ha⟩⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right z a, ha⟩⟩, ha_eq⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x b, hb⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right y b, hb⟩⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right z b, hb⟩⟩, hb_eq⟩
    · exact Prod.ext (Prod.ext h1 h2) h3

lemma tau3_prime {p : ℕ} (hp : p.Prime) : tau3 p = 3 := by
  classical
  have h1 : (((p.divisors ×ˢ p.divisors) ×ˢ p.divisors).filter (fun t => t.1.1 * t.1.2 * t.2 = p)) =
      {((p, 1), 1), ((1, p), 1), ((1, 1), p)} := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [mem_filter, mem_product, Nat.mem_divisors, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hx, _⟩, ⟨hy, _⟩⟩, ⟨hz, _⟩⟩, heq⟩
      rcases (Nat.dvd_prime hp).mp hx with hx1 | hxp
      · subst x
        rcases (Nat.dvd_prime hp).mp hy with hy1 | hyp
        · subst y; right; right; exact ⟨⟨rfl, rfl⟩, by simpa using heq⟩
        · subst y; right; left
          have hz1 : z = 1 := by
            have : p * z = p * 1 := by simpa using heq
            exact Nat.eq_of_mul_eq_mul_left hp.pos this
          exact ⟨⟨rfl, rfl⟩, hz1⟩
      · subst x; left
        have hyz : y * z = 1 := by
          have : p * (y * z) = p * 1 := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        exact ⟨⟨rfl, Nat.eq_one_of_mul_eq_one_right hyz⟩, Nat.eq_one_of_mul_eq_one_left hyz⟩
    · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) <;>
        exact ⟨⟨⟨⟨by simp, hp.ne_zero⟩, ⟨by simp, hp.ne_zero⟩⟩, ⟨by simp, hp.ne_zero⟩⟩, by ring⟩
  unfold tau3
  rw [h1, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hp.ne_one]
  · simp [hp.ne_one, hp.ne_one.symm]

/-- Prime-power sum `∑_{e=2}^E τ_3(p^e) / p^e ≤ 48 / p^2`. -/
theorem tau3_prime_pow_sum {p : ℕ} (hp : p.Prime) (E : ℕ) :
    (∑ e ∈ Icc 2 E, (tau3 (p ^ e) : ℝ) / (p : ℝ) ^ e) ≤ 48 / (p : ℝ) ^ 2 := by
  classical
  let t : ℝ := 1 / (p : ℝ)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht_half : t ≤ 1 / 2 := by dsimp [t]; exact one_div_le_one_div_of_le (by norm_num) hp2
  have h1t : 1 / 2 ≤ 1 - t := by linarith
  -- Bound `∑_{e=0}^E τ_3(p^e) t^e ≤ (∑_{j=0}^E t^j)^3` by mapping factorizations to exponent triples.
  have hcube : (∑ e ∈ range (E + 1), (tau3 (p ^ e) : ℝ) * t ^ e) ≤
      (∑ j ∈ range (E + 1), t ^ j) ^ 3 := by
    let triples (e : ℕ) := (((p ^ e).divisors ×ˢ (p ^ e).divisors) ×ˢ (p ^ e).divisors).filter
      (fun q => q.1.1 * q.1.2 * q.2 = p ^ e)
    let lhsSet := (range (E + 1)).sigma triples
    let box := (range (E + 1) ×ˢ range (E + 1)) ×ˢ range (E + 1)
    let phi : (Σ _ : ℕ, (ℕ × ℕ) × ℕ) → (ℕ × ℕ) × ℕ :=
      fun s => ((s.2.1.1.factorization p, s.2.1.2.factorization p), s.2.2.factorization p)
    have hpow_fac : ∀ e x : ℕ, x ∣ p ^ e → x = p ^ (x.factorization p) := by
      intro e x hx
      obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
      rw [hp.factorization_pow, Finsupp.single_eq_same]
    have hsum_eq : ∀ s ∈ lhsSet, (phi s).1.1 + (phi s).1.2 + (phi s).2 = s.1 := by
      intro ⟨e, ⟨x, y⟩, z⟩ hs
      obtain ⟨_, hT⟩ := Finset.mem_sigma.mp hs
      obtain ⟨hD, hxyz⟩ := mem_filter.mp hT
      have hx : x ∣ p ^ e := (Nat.mem_divisors.mp (mem_product.mp (mem_product.mp hD).1).1).1
      have hy : y ∣ p ^ e := (Nat.mem_divisors.mp (mem_product.mp (mem_product.mp hD).1).2).1
      have hz : z ∣ p ^ e := (Nat.mem_divisors.mp (mem_product.mp hD).2).1
      have hpe : p ^ (x.factorization p + y.factorization p + z.factorization p) = p ^ e := by
        rw [pow_add, pow_add, ← hpow_fac e x hx, ← hpow_fac e y hy, ← hpow_fac e z hz, hxyz]
      exact Nat.pow_right_injective hp.two_le hpe
    have hmaps : ∀ s ∈ lhsSet, phi s ∈ box := by
      intro s hs
      have h1 := hsum_eq s hs
      have h2 := mem_range.mp (Finset.mem_sigma.mp hs).1
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
        mem_range.mpr (by omega)⟩
    have hinj : Set.InjOn phi lhsSet := by
      intro ⟨e1, ⟨x1, y1⟩, z1⟩ hs1 ⟨e2, ⟨x2, y2⟩, z2⟩ hs2 heq
      have h1 := hsum_eq _ hs1
      have h2 := hsum_eq _ hs2
      have hf1 : x1.factorization p = x2.factorization p := congrArg (fun q => q.1.1) heq
      have hf2 : y1.factorization p = y2.factorization p := congrArg (fun q => q.1.2) heq
      have hf3 : z1.factorization p = z2.factorization p := congrArg (fun q => q.2) heq
      have he : e1 = e2 := by dsimp [phi] at h1 h2; omega
      subst he
      have hD1 := (mem_filter.mp (Finset.mem_sigma.mp hs1).2).1
      have hD2 := (mem_filter.mp (Finset.mem_sigma.mp hs2).2).1
      have hx : x1 = x2 := by
        rw [hpow_fac e1 x1 (Nat.mem_divisors.mp (mem_product.mp (mem_product.mp hD1).1).1).1,
            hpow_fac e1 x2 (Nat.mem_divisors.mp (mem_product.mp (mem_product.mp hD2).1).1).1, hf1]
      have hy : y1 = y2 := by
        rw [hpow_fac e1 y1 (Nat.mem_divisors.mp (mem_product.mp (mem_product.mp hD1).1).2).1,
            hpow_fac e1 y2 (Nat.mem_divisors.mp (mem_product.mp (mem_product.mp hD2).1).2).1, hf2]
      have hz : z1 = z2 := by
        rw [hpow_fac e1 z1 (Nat.mem_divisors.mp (mem_product.mp hD1).2).1,
            hpow_fac e1 z2 (Nat.mem_divisors.mp (mem_product.mp hD2).2).1, hf3]
      subst hx hy hz; rfl
    have hL : (∑ e ∈ range (E + 1), (tau3 (p ^ e) : ℝ) * t ^ e) =
        ∑ s ∈ lhsSet, t ^ ((phi s).1.1 + (phi s).1.2 + (phi s).2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [show (∑ q ∈ triples e, t ^ ((phi ⟨e, q⟩).1.1 + (phi ⟨e, q⟩).1.2 + (phi ⟨e, q⟩).2)) =
          ∑ _q ∈ triples e, t ^ e from Finset.sum_congr rfl (fun q hq => by
            rw [hsum_eq ⟨e, q⟩ (Finset.mem_sigma.mpr ⟨he, hq⟩)])]
      rw [Finset.sum_const, nsmul_eq_mul]; rfl
    have hR : (∑ j ∈ range (E + 1), t ^ j) ^ 3 =
        ∑ q ∈ box, t ^ (q.1.1 + q.1.2 + q.2) := by
      have hsq : (∑ j ∈ range (E + 1), t ^ j) * (∑ j ∈ range (E + 1), t ^ j) =
          ∑ p ∈ range (E + 1) ×ˢ range (E + 1), t ^ (p.1 + p.2) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by dsimp only; rw [pow_add])
      rw [pow_succ, pow_two, hsq]
      dsimp only [box]
      rw [Finset.sum_product (s := range (E + 1) ×ˢ range (E + 1)) (t := range (E + 1)), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by dsimp only; simp only [pow_add])
    rw [hL, hR]
    let Gq : (ℕ × ℕ) × ℕ → ℝ := fun q => t ^ (q.1.1 + q.1.2 + q.2)
    change (∑ s ∈ lhsSet, Gq (phi s)) ≤ ∑ q ∈ box, Gq q
    have himg : (∑ s ∈ lhsSet, Gq (phi s)) = ∑ q ∈ lhsSet.image phi, Gq q :=
      (Finset.sum_image (s := lhsSet) (f := Gq) hinj).symm
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
      (fun _ _ _ => by dsimp [Gq]; positivity)
  have hgeom : (∑ j ∈ range (E + 1), t ^ j) ≤ 1 / (1 - t) := by
    rw [geom_sum_eq (by linarith)]
    have h1 : 0 ≤ t ^ (E + 1) := by positivity
    have h2 : t ^ (E + 1) - 1 = -(1 - t ^ (E + 1)) := by ring
    have h3 : t - 1 = -(1 - t) := by ring
    rw [h2, h3, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hcube2 : (∑ e ∈ range (E + 1), (tau3 (p ^ e) : ℝ) * t ^ e) ≤ (1 / (1 - t)) ^ 3 :=
    hcube.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hgeom 3)
  by_cases hE2 : E < 2
  · rw [Icc_eq_empty_of_lt hE2, sum_empty]; positivity
  · push Not at hE2
    have hsplit : (∑ e ∈ range (E + 1), (tau3 (p ^ e) : ℝ) * t ^ e) =
        1 + 3 * t + ∑ e ∈ Icc 2 E, (tau3 (p ^ e) : ℝ) * t ^ e := by
      have hset : range (E + 1) = insert 0 (insert 1 (Icc 2 E)) := by
        ext e; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hset, sum_insert (by simp), sum_insert (by simp)]
      simp only [pow_zero, tau3_one, Nat.cast_one, mul_one, pow_one, tau3_prime hp, Nat.cast_ofNat]
      ring
    have hmain : (∑ e ∈ Icc 2 E, (tau3 (p ^ e) : ℝ) * t ^ e) ≤ 48 * t ^ 2 := by
      have hbound : (1 / (1 - t)) ^ 3 - (1 + 3 * t) ≤ 48 * t ^ 2 := by
        have hpos : 0 < (1 - t) ^ 3 := by positivity
        have hid : (1 / (1 - t)) ^ 3 - (1 + 3 * t) = (6 * t ^ 2 - 8 * t ^ 3 + 3 * t ^ 4) / (1 - t) ^ 3 := by
          field_simp; ring
        rw [hid, div_le_iff₀ hpos]
        have h1 : 3 * t ^ 4 ≤ 8 * t ^ 3 := by
          have ht3 : 0 ≤ t ^ 3 := by positivity
          have : 3 * t ≤ 8 := by linarith
          calc 3 * t ^ 4 = (3 * t) * t ^ 3 := by ring
            _ ≤ 8 * t ^ 3 := mul_le_mul_of_nonneg_right this ht3
        have h2 : (1 / 8 : ℝ) ≤ (1 - t) ^ 3 := by nlinarith
        nlinarith [sq_nonneg t]
      linarith
    have hrewrite : (∑ e ∈ Icc 2 E, (tau3 (p ^ e) : ℝ) / (p : ℝ) ^ e) =
        ∑ e ∈ Icc 2 E, (tau3 (p ^ e) : ℝ) * t ^ e := by
      refine Finset.sum_congr rfl (fun e _ => by dsimp [t]; rw [one_div_pow, div_eq_mul_inv, one_div])
    rw [hrewrite]
    simpa [t, div_eq_mul_inv, one_div_pow] using hmain

/-- A positive integer is squarefull if every prime factor appears with exponent ≥ 2. -/
def Squarefull (s : ℕ) : Prop := ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p

/-- `tau3` factors over prime powers of `s`. -/
lemma tau3_eq_prod_primeFactors {s : ℕ} (hs : s ≠ 0) :
    tau3 s = ∏ p ∈ s.primeFactors, tau3 (p ^ (s.factorization p)) := by
  classical
  have hgen : ∀ (P : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ P, p.Prime) →
      tau3 (∏ p ∈ P, p ^ f p) = ∏ p ∈ P, tau3 (p ^ f p) := by
    intro P f hP
    induction P using Finset.induction_on with
    | empty => simp [tau3_one]
    | @insert q P hq ih =>
      rw [Finset.prod_insert hq, Finset.prod_insert hq]
      have hqP : q.Prime := hP q (mem_insert_self q P)
      have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
      have hcop : Nat.Coprime (q ^ f q) (∏ p ∈ P, p ^ f p) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.prod_right
        intro p hp
        apply Nat.Coprime.pow_right
        exact (Nat.coprime_primes hqP (hP' p hp)).mpr (fun heq => hq (heq ▸ hp))
      have h1 : q ^ f q ≠ 0 := (pow_pos hqP.pos _).ne'
      have h2 : (∏ p ∈ P, p ^ f p) ≠ 0 :=
        (Finset.prod_pos (fun p hp => pow_pos (hP' p hp).pos _)).ne'
      rw [tau3_mul_of_coprime h1 h2 hcop, ih hP']
  have hrec := hgen s.primeFactors (fun p => s.factorization p)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hs] at hrec
  exact hrec

/-- General multiplicative sum bound by product over prime powers (no infinite series). -/
theorem sum_le_prod_prime_powers (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (E : Finset ℕ) (g : ℕ → ℝ) (hg1 : g 1 = 1) (hg_nn : ∀ n, 0 ≤ g n)
    (hg_mul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → g (a * b) = g a * g b)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0 ∧ n.primeFactors ⊆ P ∧ ∀ p ∈ P, n.factorization p ∈ E) :
    (∑ n ∈ S, g n) ≤ ∏ p ∈ P, ∑ e ∈ E, g (p ^ e) := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : S ⊆ {1} := by
      intro n hn
      obtain ⟨hn0, hpf, _⟩ := hS n hn
      have hpf_empty : n.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hn1 : n = 1 := by
        by_contra hne
        exact (Nat.nonempty_primeFactors.mpr (by omega)).ne_empty hpf_empty
      exact mem_singleton.mpr hn1
    calc
      (∑ n ∈ S, g n) ≤ ∑ n ∈ ({1} : Finset ℕ), g n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hg_nn _)
      _ = 1 := by simp [hg1]
  | @insert q P hq ih =>
    rw [Finset.prod_insert hq]
    have hqP : q.Prime := hP q (mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    let Se : ℕ → Finset ℕ := fun e => S.filter (fun n => n.factorization q = e)
    have hpart : (∑ n ∈ S, g n) = ∑ e ∈ E, ∑ n ∈ Se e, g n := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n
        simp only [mem_biUnion, Se, mem_filter]
        constructor
        · intro hn
          exact ⟨n.factorization q, (hS n hn).2.2 q (mem_insert_self q P), hn, rfl⟩
        · rintro ⟨_, _, hn, _⟩; exact hn
      · intro e1 _ e2 _ hne
        change Disjoint (Se e1) (Se e2)
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        have h1 := (mem_filter.mp hn1).2
        have h2 := (mem_filter.mp hn2).2
        exact hne (h1.symm.trans h2)
    rw [hpart, Finset.sum_mul]
    refine Finset.sum_le_sum (fun e he => ?_)
    let Te : Finset ℕ := (Se e).image (fun n => n / q ^ e)
    have hTe_props : ∀ n ∈ Se e,
        q ^ e ∣ n ∧ n / q ^ e ≠ 0 ∧ Nat.Coprime (q ^ e) (n / q ^ e) ∧
        (n / q ^ e).primeFactors ⊆ P ∧ ∀ p ∈ P, (n / q ^ e).factorization p ∈ E := by
      intro n hn
      obtain ⟨hnS, hfac⟩ := mem_filter.mp hn
      obtain ⟨hn0, hpf, hE⟩ := hS n hnS
      have hqdvd : q ^ e ∣ n := hfac ▸ Nat.ordProj_dvd n q
      have hm_eq : q ^ e * (n / q ^ e) = n := Nat.mul_div_cancel' hqdvd
      have hm0 : n / q ^ e ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hm_eq; exact hn0 hm_eq.symm
      have hfac_add : n.factorization = (q ^ e).factorization + (n / q ^ e).factorization := by
        conv_lhs => rw [← hm_eq]
        exact Nat.factorization_mul (pow_pos hqP.pos e).ne' hm0
      have hq_not_dvd : ¬ q ∣ n / q ^ e := by
        intro hd
        have h1 : (n / q ^ e).factorization q ≠ 0 :=
          (hqP.factorization_pos_of_dvd hm0 hd).ne'
        have h2 : n.factorization q = e + (n / q ^ e).factorization q := by
          rw [hfac_add, Finsupp.add_apply, hqP.factorization_pow, Finsupp.single_eq_same]
        omega
      have hcop : Nat.Coprime (q ^ e) (n / q ^ e) :=
        Nat.Coprime.pow_left e (hqP.coprime_iff_not_dvd.mpr hq_not_dvd)
      have hmpf : (n / q ^ e).primeFactors ⊆ P := by
        intro p hp
        have hp_in : p ∈ n.primeFactors :=
          Nat.primeFactors_mono ⟨q ^ e, by rw [Nat.mul_comm]; exact hm_eq.symm⟩ hn0 hp
        have hp_ins := hpf hp_in
        rcases mem_insert.mp hp_ins with rfl | hpP
        · exact (hq_not_dvd (Nat.dvd_of_mem_primeFactors hp)).elim
        · exact hpP
      have hmE : ∀ p ∈ P, (n / q ^ e).factorization p ∈ E := by
        intro p hp
        have hpq : p ≠ q := fun heq => hq (heq ▸ hp)
        have heq_fac : (n / q ^ e).factorization p = n.factorization p := by
          rw [hfac_add, Finsupp.add_apply, hqP.factorization_pow, Finsupp.single_eq_of_ne hpq,
            zero_add]
        rw [heq_fac]
        exact hE p (mem_insert_of_mem hp)
      exact ⟨hqdvd, hm0, hcop, hmpf, hmE⟩
    have hSe_eq : (∑ n ∈ Se e, g n) = g (q ^ e) * ∑ m ∈ Te, g m := by
      rw [Finset.mul_sum]
      have hinj : Set.InjOn (fun n => n / q ^ e) (Se e) := by
        intro n1 hn1 n2 hn2 heq
        change n1 / q ^ e = n2 / q ^ e at heq
        have hd1 := (hTe_props n1 hn1).1
        have hd2 := (hTe_props n2 hn2).1
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      obtain ⟨hd, hm0, hcop, _, _⟩ := hTe_props n hn
      conv_lhs => rw [← Nat.mul_div_cancel' hd]
      exact hg_mul (q ^ e) (n / q ^ e) (pow_pos hqP.pos e).ne' hm0 hcop
    rw [hSe_eq]
    refine mul_le_mul_of_nonneg_left (ih hP' Te ?_) (hg_nn _)
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨_, hm0, _, hmpf, hmE⟩ := hTe_props n hn
    exact ⟨hm0, hmpf, hmE⟩

open Classical in
/-- `∑_{1 ≤ s ≤ N, squarefull s} τ_3(s) / s ≤ exp 48`. -/
theorem sum_tau3_squarefull_le (N : ℕ) :
    (∑ s ∈ (Icc 1 N).filter Squarefull, (tau3 s : ℝ) / (s : ℝ)) ≤ Real.exp 48 := by
  classical
  let P : Finset ℕ := (Icc 1 N).filter Nat.Prime
  let E : Finset ℕ := insert 0 (Icc 2 N)
  let SF : Finset ℕ := (Icc 1 N).filter Squarefull
  let g : ℕ → ℝ := fun n => (tau3 n : ℝ) / (n : ℝ)
  have h1 : (∑ s ∈ SF, g s) ≤ ∏ p ∈ P, ∑ e ∈ E, g (p ^ e) := by
    refine sum_le_prod_prime_powers P (fun p hp => (mem_filter.mp hp).2) E g
      (by simp [g, tau3_one]) (fun n => by dsimp [g]; positivity) ?_ SF ?_
    · intro a b ha hb hcop
      dsimp [g]
      rw [tau3_mul_of_coprime ha hb hcop, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
    · intro s hs
      obtain ⟨hsI, hsSq⟩ := mem_filter.mp hs
      obtain ⟨hs1, hsN⟩ := mem_Icc.mp hsI
      have hs0 : s ≠ 0 := by omega
      refine ⟨hs0, ?_, ?_⟩
      · intro p hp
        have hpP := Nat.prime_of_mem_primeFactors hp
        have hple : p ≤ N := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hsN
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpP.one_le, hple⟩, hpP⟩
      · intro p hp
        by_cases hmem : p ∈ s.primeFactors
        · have hge2 : 2 ≤ s.factorization p := hsSq p hmem
          have hleN : s.factorization p ≤ N := by
            have hp2 : 2 ≤ p := (mem_filter.mp hp).2.two_le
            have h1 : p ^ s.factorization p ≤ s :=
              Nat.le_of_dvd (by omega) (Nat.ordProj_dvd s p)
            have h2 : s.factorization p < 2 ^ s.factorization p := Nat.lt_two_pow_self
            have h3 : 2 ^ s.factorization p ≤ p ^ s.factorization p :=
              Nat.pow_le_pow_left hp2 _
            omega
          exact mem_insert_of_mem (mem_Icc.mpr ⟨hge2, hleN⟩)
        · have hzero : s.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hmem)
          rw [hzero]
          exact mem_insert_self 0 _
  have h2 : (∏ p ∈ P, ∑ e ∈ E, g (p ^ e)) ≤ Real.exp 48 := by
    calc
      (∏ p ∈ P, ∑ e ∈ E, g (p ^ e))
          ≤ ∏ p ∈ P, (1 + 48 / (p : ℝ) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg (fun _ _ => by dsimp [g]; positivity))
          (fun p hp => ?_)
        have hpP : p.Prime := (mem_filter.mp hp).2
        have h0not : 0 ∉ Icc 2 N := by simp
        rw [show E = insert 0 (Icc 2 N) from rfl, sum_insert h0not]
        have hg0 : g (p ^ 0) = 1 := by simp [g, tau3_one]
        rw [hg0]
        have hsum : (∑ e ∈ Icc 2 N, g (p ^ e)) ≤ 48 / (p : ℝ) ^ 2 := by
          simpa [g, Nat.cast_pow] using tau3_prime_pow_sum hpP N
        linarith
      _ ≤ ∏ p ∈ P, Real.exp (48 / (p : ℝ) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p _ => ?_)
        linarith [Real.add_one_le_exp (48 / (p : ℝ) ^ 2)]
      _ = Real.exp (∑ p ∈ P, 48 / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 48 := by
        apply Real.exp_le_exp.mpr
        have hrec := SharpSquare1552.prime_reciprocal_le P (fun p hp => (mem_filter.mp hp).2)
        have hsq : (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤
            ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        calc
          (∑ p ∈ P, 48 / (p : ℝ) ^ 2)
              = 48 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p _ => by ring)
          _ ≤ 48 * (11 / 12) := by linarith
          _ ≤ 48 := by norm_num
  exact h1.trans h2

/-! ## 4. Coprime harmonic sum lower bound -/

/-- `∑_{1 ≤ n ≤ t, (n, K) = 1} 1/n ≥ (φ(K) / K) * (1/2) log(2t)` for `K ≥ 1`, `t ≥ 1`. -/
theorem coprime_harmonic_ge {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht : 1 ≤ t) :
    ((K.totient : ℝ) / (K : ℝ)) * ((1 / 2 : ℝ) * Real.log (2 * t)) ≤
      ∑ n ∈ (Icc 1 ⌊t⌋₊).filter (fun n => Nat.Coprime n K), (1 : ℝ) / (n : ℝ) := by
  classical
  let N := ⌊t⌋₊
  let KSmooth : Finset ℕ := (Icc 1 N).filter (fun k => k.primeFactors ⊆ K.primeFactors)
  let KCop : Finset ℕ := (Icc 1 N).filter (fun b => Nat.Coprime b K)
  have hK0 : K ≠ 0 := by omega
  -- 1. Every `n ∈ Icc 1 N` factors uniquely as `n = k * b` with `k ∈ KSmooth` and `b ∈ KCop`.
  have hsplit_sum : (∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤
      (∑ k ∈ KSmooth, (1 : ℝ) / (k : ℝ)) * (∑ b ∈ KCop, (1 : ℝ) / (b : ℝ)) := by
    let splitK (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (· ∈ K.primeFactors), p ^ n.factorization p
    let splitB (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (· ∉ K.primeFactors), p ^ n.factorization p
    have hmul : ∀ n ∈ Icc 1 N, splitK n * splitB n = n := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      dsimp [splitK, splitB]
      rw [Finset.prod_filter_mul_prod_filter_not, ← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hmaps : ∀ n ∈ Icc 1 N, (splitK n, splitB n) ∈ KSmooth ×ˢ KCop := by
      intro n hn
      obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
      have hkb := hmul n hn
      have hk_pos : 1 ≤ splitK n := Finset.prod_pos (fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _)
      have hb_pos : 1 ≤ splitB n := Finset.prod_pos (fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _)
      have hkN : splitK n ≤ N := (Nat.le_of_dvd (by omega) ⟨splitB n, hkb.symm⟩).trans hnN
      have hbN : splitB n ≤ N := (Nat.le_of_dvd (by omega) ⟨splitK n, by rw [Nat.mul_comm]; exact hkb.symm⟩).trans hnN
      have hk_pf : (splitK n).primeFactors ⊆ K.primeFactors := by
        intro p hp
        have hpP := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨q, hq, hqp⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hpd
        obtain ⟨hqn, hqK⟩ := mem_filter.mp hq
        have hqP := Nat.prime_of_mem_primeFactors hqn
        have hpq_dvd : p ∣ q := hpP.dvd_of_dvd_pow hqp
        have : p = q := (hqP.eq_one_or_self_of_dvd p hpq_dvd).resolve_left hpP.ne_one
        exact this ▸ hqK
      have hb_cop : Nat.Coprime (splitB n) K := by
        refine Nat.coprime_of_dvd (fun p hp hpb hpK => ?_)
        obtain ⟨q, hq, hqp⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpb
        obtain ⟨hqn, hqnotK⟩ := mem_filter.mp hq
        have hqP := Nat.prime_of_mem_primeFactors hqn
        have hpq_dvd : p ∣ q := hp.dvd_of_dvd_pow hqp
        have : p = q := (hqP.eq_one_or_self_of_dvd p hpq_dvd).resolve_left hp.ne_one
        exact hqnotK (this ▸ Nat.mem_primeFactors.mpr ⟨hp, hpK, hK0⟩)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hk_pos, hkN⟩, hk_pf⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hb_pos, hbN⟩, hb_cop⟩⟩
    have hinj : Set.InjOn (fun n => (splitK n, splitB n)) (Icc 1 N) := by
      intro n1 hn1 n2 hn2 heq
      have h1 : splitK n1 = splitK n2 := congrArg Prod.fst heq
      have h2 : splitB n1 = splitB n2 := congrArg Prod.snd heq
      rw [← hmul n1 hn1, ← hmul n2 hn2, h1, h2]
    let Gp : ℕ × ℕ → ℝ := fun p => ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))
    calc
      (∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ))
          = ∑ n ∈ Icc 1 N, Gp (splitK n, splitB n) := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hkb : (splitK n : ℝ) * (splitB n : ℝ) = (n : ℝ) := by exact_mod_cast hmul n hn
        dsimp [Gp]
        rw [one_div_mul_one_div, hkb]
      _ = ∑ p ∈ (Icc 1 N).image (fun n => (splitK n, splitB n)), Gp p :=
        (Finset.sum_image (f := Gp) hinj).symm
      _ ≤ ∑ p ∈ KSmooth ×ˢ KCop, Gp p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => by dsimp [Gp]; positivity)
      _ = (∑ k ∈ KSmooth, (1 : ℝ) / (k : ℝ)) * (∑ b ∈ KCop, (1 : ℝ) / (b : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp only [Gp]
        exact (Finset.mul_sum _ _ _).symm
  -- 2. Bound `∑_{k ∈ KSmooth} 1/k ≤ K / φ(K)`.
  have hsmooth_le : (∑ k ∈ KSmooth, (1 : ℝ) / (k : ℝ)) ≤ (K : ℝ) / (K.totient : ℝ) := by
    have h1 := sum_le_prod_prime_powers K.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (range (N + 1)) (fun n => (1 : ℝ) / (n : ℝ)) (by simp) (fun _ => by positivity)
      (fun a b _ _ _ => by push_cast; ring) KSmooth (by
        intro k hk
        obtain ⟨hkI, hkpf⟩ := mem_filter.mp hk
        obtain ⟨hk1, hkN⟩ := mem_Icc.mp hkI
        refine ⟨by omega, hkpf, fun p hp => mem_range.mpr ?_⟩
        have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
        have hpow : p ^ k.factorization p ≤ k := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
        have hlt : k.factorization p < 2 ^ k.factorization p := Nat.lt_two_pow_self
        have h2p : 2 ^ k.factorization p ≤ p ^ k.factorization p := Nat.pow_le_pow_left hp2 _
        omega)
    have h2 : (∏ p ∈ K.primeFactors, ∑ e ∈ range (N + 1), (1 : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
        ∏ p ∈ K.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg (fun _ _ => by positivity))
        (fun p hp => ?_)
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have hgeom : (∑ e ∈ range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ≤ 1 / (1 - 1 / (p : ℝ)) := by
        rw [geom_sum_eq (by
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith)]
        have h1 : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (N + 1) := by positivity
        have h2 : ((1 : ℝ) / (p : ℝ)) ^ (N + 1) - 1 = -(1 - ((1 : ℝ) / (p : ℝ)) ^ (N + 1)) := by ring
        have h3 : 1 / (p : ℝ) - 1 = -(1 - 1 / (p : ℝ)) := by ring
        rw [h2, h3, neg_div_neg_eq]
        exact div_le_div_of_nonneg_right (by linarith) (by
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith)
      have hsum_eq : (∑ e ∈ range (N + 1), (1 : ℝ) / ((p ^ e : ℕ) : ℝ)) =
          ∑ e ∈ range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e := by
        refine Finset.sum_congr rfl (fun e _ => by rw [Nat.cast_pow, one_div_pow])
      rw [hsum_eq]
      have hfrac : 1 / (1 - 1 / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hp1]
      exact hfrac ▸ hgeom
    have hphi : (∏ p ∈ K.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) = (K : ℝ) / (K.totient : ℝ) := by
      have htot : (K.totient : ℝ) = (K : ℝ) * ∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
        have hQ : (K.totient : ℚ) = (K : ℚ) * ∏ p ∈ K.primeFactors, (1 - (p : ℚ)⁻¹) :=
          Nat.totient_eq_mul_prod_factors K
        have hR := congrArg (fun q : ℚ => (q : ℝ)) hQ
        push_cast at hR
        simpa only [one_div] using hR
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
      have hphipos : (0 : ℝ) < K.totient := by exact_mod_cast Nat.totient_pos.mpr hK
      have hprod_eq : (∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
          (∏ p ∈ K.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hp1]
      rw [eq_div_iff hphipos.ne', htot]
      calc (∏ p ∈ K.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
            ((K : ℝ) * ∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))
          = (K : ℝ) * ((∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
              (∏ p ∈ K.primeFactors, (p : ℝ) / ((p : ℝ) - 1))) := by ring
        _ = (K : ℝ) := by rw [hprod_eq, mul_one]
    exact (h1.trans h2).trans hphi.le
  -- 3. Combine with `harmonic_ge_half_log_two_mul`.
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hphipos : (0 : ℝ) < K.totient := by exact_mod_cast Nat.totient_pos.mpr hK
  have hcop_nn : 0 ≤ ∑ b ∈ KCop, (1 : ℝ) / (b : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hharm := harmonic_ge_half_log_two_mul ht
  have hcomb : (1 / 2 : ℝ) * Real.log (2 * t) ≤
      ((K : ℝ) / (K.totient : ℝ)) * ∑ b ∈ KCop, (1 : ℝ) / (b : ℝ) :=
    hharm.trans (hsplit_sum.trans (mul_le_mul_of_nonneg_right hsmooth_le hcop_nn))
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hphipos.le hKpos.le)
  calc
    ((K.totient : ℝ) / (K : ℝ)) * ((1 / 2 : ℝ) * Real.log (2 * t))
        ≤ ((K.totient : ℝ) / (K : ℝ)) * (((K : ℝ) / (K.totient : ℝ)) * ∑ b ∈ KCop, (1 : ℝ) / (b : ℝ)) := hmul
    _ = ∑ b ∈ KCop, (1 : ℝ) / (b : ℝ) := by field_simp

/-! ## 5. Moments of `F(n) = (n / φ(n))^3` and AM-GM triple bound -/

/-- `F(n) = (n / φ(n))^3`. -/
noncomputable def F (n : ℕ) : ℝ := ((n : ℝ) / (n.totient : ℝ)) ^ 3

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    nlinarith

theorem F_eq_prod {n : ℕ} (hn : n ≠ 0) :
    F n = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
  have htot : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hQ : (n.totient : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors n
    have hR := congrArg (fun q : ℚ => (q : ℝ)) hQ
    push_cast at hR
    simpa only [one_div] using hR
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hphi_pos : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hinv : (n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [div_eq_iff hphi_pos.ne', htot]
    have hprod_eq : (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp0, hp1]
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ = (n : ℝ) * ((∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
          (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1))) := by rw [hprod_eq]
      _ = (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
          ((n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) := by ring
  unfold F
  rw [hinv, Finset.prod_pow]

theorem F_ge_one {n : ℕ} (hn : n ≠ 0) : 1 ≤ F n := by
  rw [F_eq_prod hn]
  refine one_le_prod_real _ _ (fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := (one_le_div (by linarith)).mpr (by linarith)
  exact one_le_pow₀ h1

theorem F_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : F (a * b) ≤ F a * F b := by
  classical
  rw [F_eq_prod (mul_ne_zero ha hb), F_eq_prod ha, F_eq_prod hb, Nat.primeFactors_mul ha hb]
  let f : ℕ → ℝ := fun p => ((p : ℝ) / ((p : ℝ) - 1)) ^ 3
  have hf1 : ∀ p ∈ a.primeFactors ∪ b.primeFactors, 1 ≤ f p := by
    intro p hp
    have hpP : p.Prime := by
      rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    exact one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith))
  have hmul : (∏ p ∈ a.primeFactors ∪ b.primeFactors, f p) *
      (∏ p ∈ a.primeFactors ∩ b.primeFactors, f p) =
      (∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p) :=
    Finset.prod_union_inter
  have hint : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, f p :=
    one_le_prod_real _ _ (fun p hp => hf1 p (mem_union_left _ (mem_inter.mp hp).1))
  have hunion : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, f p :=
    Finset.prod_nonneg (fun p hp => le_trans zero_le_one (hf1 p hp))
  nlinarith

/-- Cubic moment `∑_{n=1}^N F(n)^3 ≤ exp 512 * N`. -/
theorem sum_F_cube_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, F n ^ 3) ≤ Real.exp 512 * (N : ℝ) := by
  classical
  let g0 : ℕ → ℝ := fun p => ((p : ℝ) / ((p : ℝ) - 1)) ^ 9 - 1
  have hg0_nn : ∀ p : ℕ, p.Prime → 0 ≤ g0 p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := (one_le_div (by linarith)).mpr (by linarith)
    have h9 : (1 : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 9 := one_le_pow₀ h1
    dsimp [g0]; linarith
  have hg0_ub : ∀ p : ℕ, p.Prime → g0 p ≤ 512 / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    let u : ℝ := (p : ℝ) / ((p : ℝ) - 1)
    have hu1 : 1 ≤ u := (one_le_div (by linarith)).mpr (by linarith)
    have hu2 : u ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hdiff : u - 1 = 1 / ((p : ℝ) - 1) := by dsimp [u]; field_simp [hp1]; ring
    have hgeom : u ^ 9 - 1 = (u - 1) * ∑ k ∈ range 9, u ^ k := by
      have := geom_sum_mul u 9; linarith
    have hsum : (∑ k ∈ range 9, u ^ k) ≤ 512 := by
      calc (∑ k ∈ range 9, u ^ k) ≤ ∑ k ∈ range 9, (2 : ℝ) ^ k :=
            Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (by linarith) hu2 k)
        _ ≤ 512 := by norm_num [Finset.sum_range_succ]
    dsimp [g0]
    change u ^ 9 - 1 ≤ 512 / ((p : ℝ) - 1)
    rw [hgeom, hdiff]
    have hpos : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    calc (1 / ((p : ℝ) - 1)) * ∑ k ∈ range 9, u ^ k ≤ (1 / ((p : ℝ) - 1)) * 512 :=
          mul_le_mul_of_nonneg_left hsum hpos
      _ = 512 / ((p : ℝ) - 1) := by ring
  let G : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, g0 p
  -- Expand `F(n)^3 = ∑_{d ∣ n, sqfree d} G d`.
  have hF3 : ∀ n ∈ Icc 1 N, F n ^ 3 = ∑ d ∈ n.divisors.filter Squarefree, G d := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    rw [F_eq_prod hn0, ← Finset.prod_pow]
    have h1 : (∏ p ∈ n.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 3) ^ 3) =
        ∏ p ∈ n.primeFactors, (1 + g0 p) := by
      refine Finset.prod_congr rfl (fun p _ => by dsimp [g0]; ring)
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hSq : Squarefree (∏ p ∈ S, p) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        -- Simpler: use `Nat.squarefree_finset_prod` or prove directly by induction on `S`.
        have hgen : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) → Squarefree (∏ q ∈ T, q) := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | @insert q T hq ih =>
            rw [Finset.prod_insert hq]
            have hqP := hT q (mem_insert_self q T)
            have hcop : Nat.Coprime q (∏ r ∈ T, r) :=
              Nat.Coprime.prod_right (fun r hr =>
                (Nat.coprime_primes hqP (hT r (mem_insert_of_mem hr))).mpr (fun heq => hq (heq ▸ hr)))
            exact (Nat.squarefree_mul hcop).mpr ⟨hqP.squarefree, ih (fun r hr => hT r (mem_insert_of_mem hr))⟩
        exact (Nat.squarefree_iff_prime_squarefree.mp
          (hgen S (fun q hq => Nat.prime_of_mem_primeFactors (hsub hq))) p hp) hp2
      have hdvd : (∏ p ∈ S, p) ∣ n :=
        (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hSq⟩
    · intro S1 hS1 S2 hS2 heq
      have h1 := primeFactors_prod_of_primes (fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS1 hp))
      have h2 := primeFactors_prod_of_primes (fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS2 hp))
      rw [← h1, ← h2, heq]
    · intro d hd
      obtain ⟨hdD, hdSq⟩ := mem_filter.mp hd
      obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hdD
      exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn0),
        Nat.prod_primeFactors_of_squarefree hdSq⟩
    · intro S hS
      have hpf := primeFactors_prod_of_primes (fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp))
      dsimp [G]; rw [hpf]
  -- Swap sums: `∑_{n=1}^N ∑_{d ∣ n, sqfree d} G d = ∑_{d ≤ N, sqfree d} G d * #{n ≤ N : d ∣ n}`.
  let SF : Finset ℕ := (Icc 1 N).filter Squarefree
  have hswap : (∑ n ∈ Icc 1 N, F n ^ 3) =
      ∑ d ∈ SF, G d * (((Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) := by
    calc
      (∑ n ∈ Icc 1 N, F n ^ 3)
          = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors.filter Squarefree, G d := Finset.sum_congr rfl hF3
      _ = ∑ n ∈ Icc 1 N, ∑ d ∈ SF, if d ∣ n then G d else 0 := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d
        have hn1 := (mem_Icc.mp hn).1
        have hnN := (mem_Icc.mp hn).2
        simp only [SF, mem_filter, Nat.mem_divisors, mem_Icc]
        constructor
        · rintro ⟨⟨hdn, _⟩, hsq⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), (Nat.le_of_dvd (by omega) hdn).trans hnN⟩, hsq⟩, hdn⟩
        · rintro ⟨⟨_, hsq⟩, hdn⟩
          exact ⟨⟨hdn, by omega⟩, hsq⟩
      _ = ∑ d ∈ SF, ∑ n ∈ Icc 1 N, if d ∣ n then G d else 0 := Finset.sum_comm
      _ = ∑ d ∈ SF, G d * (((Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmult_card : ∀ d ∈ SF, (((Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hcard : ((Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
      have hsub : ((Icc 1 N).filter (fun n => d ∣ n)).image (· / d) ⊆ Icc 1 (N / d) := by
        intro q hq
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
        obtain ⟨hnI, hdn⟩ := mem_filter.mp hn
        obtain ⟨hn1, hnN⟩ := mem_Icc.mp hnI
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd1, Nat.div_le_div_right hnN⟩
      have hinj : Set.InjOn (· / d) ((Icc 1 N).filter (fun n => d ∣ n)) := by
        intro n1 hn1 n2 hn2 heq
        change n1 / d = n2 / d at heq
        rw [← Nat.mul_div_cancel' (mem_filter.mp hn1).2, ← Nat.mul_div_cancel' (mem_filter.mp hn2).2, heq]
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; simp)
    exact (by exact_mod_cast hcard : (((Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ ((N / d : ℕ) : ℝ)).trans
      Nat.cast_div_le
  -- Bound `∑_{d ∈ SF} G d / d ≤ ∏_{p ≤ N} (1 + g0 p / p) ≤ exp 512`.
  let P : Finset ℕ := (Icc 1 N).filter Nat.Prime
  have hG_div : (∑ d ∈ SF, G d / (d : ℝ)) ≤ Real.exp 512 := by
    have h1 := sum_le_prod_prime_powers P (fun p hp => (mem_filter.mp hp).2) ({0, 1} : Finset ℕ)
      (fun d => G d / (d : ℝ)) (by simp [G])
      (fun d => div_nonneg (Finset.prod_nonneg (fun p hp => hg0_nn p (Nat.prime_of_mem_primeFactors hp)))
        (Nat.cast_nonneg d))
      (fun a b ha hb hcop => by
        dsimp [G]
        rw [Nat.primeFactors_mul ha hb, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
          Nat.cast_mul, mul_div_mul_comm])
      SF (by
        intro d hd
        obtain ⟨hdI, hdSq⟩ := mem_filter.mp hd
        obtain ⟨hd1, hdN⟩ := mem_Icc.mp hdI
        refine ⟨by omega, ?_, ?_⟩
        · intro p hp
          have hpP := Nat.prime_of_mem_primeFactors hp
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpP.one_le,
            (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hdN⟩, hpP⟩
        · intro p hp
          have hpP := (mem_filter.mp hp).2
          have hle1 : d.factorization p ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hp2 : p * p ∣ d := by
              rw [← pow_two]
              exact (pow_dvd_pow p hgt).trans (Nat.ordProj_dvd d p)
            have hu := Nat.isUnit_iff.mp (hdSq p hp2)
            exact hpP.ne_one hu
          simp only [mem_insert, mem_singleton]; omega)
    have h2 : (∏ p ∈ P, ∑ e ∈ ({0, 1} : Finset ℕ), G (p ^ e) / ((p ^ e : ℕ) : ℝ)) ≤ Real.exp 512 := by
      calc
        (∏ p ∈ P, ∑ e ∈ ({0, 1} : Finset ℕ), G (p ^ e) / ((p ^ e : ℕ) : ℝ))
            = ∏ p ∈ P, (1 + g0 p / (p : ℝ)) := by
          refine Finset.prod_congr rfl (fun p hp => ?_)
          have hpP := (mem_filter.mp hp).2
          rw [sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
          simp [G, hpP.primeFactors]
        _ ≤ ∏ p ∈ P, Real.exp (g0 p / (p : ℝ)) := by
          refine Finset.prod_le_prod₀
            (fun p hp => by have := hg0_nn p (mem_filter.mp hp).2; positivity)
            (fun p _ => by linarith [Real.add_one_le_exp (g0 p / (p : ℝ))])
        _ = Real.exp (∑ p ∈ P, g0 p / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp 512 := by
          apply Real.exp_le_exp.mpr
          have hrec := SharpSquare1552.prime_reciprocal_le P (fun p hp => (mem_filter.mp hp).2)
          have hterm : ∀ p ∈ P, g0 p / (p : ℝ) ≤ 512 * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
            intro p hp
            have hpP := (mem_filter.mp hp).2
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
            have hub := hg0_ub p hpP
            calc g0 p / (p : ℝ) ≤ (512 / ((p : ℝ) - 1)) / (p : ℝ) :=
                  div_le_div_of_nonneg_right hub (by linarith)
              _ = 512 * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
                have hp0 : (p : ℝ) ≠ 0 := by linarith
                have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
                field_simp [hp0, hp1]
          calc (∑ p ∈ P, g0 p / (p : ℝ))
              ≤ ∑ p ∈ P, 512 * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := Finset.sum_le_sum hterm
            _ = 512 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := (Finset.mul_sum _ _ _).symm
            _ ≤ 512 * (11 / 12) := by linarith
            _ ≤ 512 := by norm_num
    exact h1.trans h2
  rw [hswap]
  calc
    (∑ d ∈ SF, G d * (((Icc 1 N).filter (fun n => d ∣ n)).card : ℝ))
        ≤ ∑ d ∈ SF, G d * ((N : ℝ) / (d : ℝ)) :=
      Finset.sum_le_sum (fun d hd =>
        mul_le_mul_of_nonneg_left (hmult_card d hd)
          (Finset.prod_nonneg (fun p hp => hg0_nn p (Nat.prime_of_mem_primeFactors hp))))
    _ = (∑ d ∈ SF, G d / (d : ℝ)) * (N : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    _ ≤ Real.exp 512 * (N : ℝ) := mul_le_mul_of_nonneg_right hG_div (Nat.cast_nonneg N)

/-- Linear moment `∑_{m=1}^N F(m) ≤ exp 512 * N`. -/
theorem sum_F_le (N : ℕ) : (∑ m ∈ Icc 1 N, F m) ≤ Real.exp 512 * (N : ℝ) := by
  calc
    (∑ m ∈ Icc 1 N, F m) ≤ ∑ m ∈ Icc 1 N, F m ^ 3 := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      have h1 : 1 ≤ F m := F_ge_one (by have := (mem_Icc.mp hm).1; omega)
      nlinarith [sq_nonneg (F m - 1)]
    _ ≤ Real.exp 512 * (N : ℝ) := sum_F_cube_le N

/-- Off-diagonal triple moment via AM-GM `abc ≤ (a^3 + b^3 + c^3) / 3`. -/
theorem sum_F_triple_le (N : ℕ) :
    (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
      F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) ≤
      2 * Real.exp 512 * (N : ℝ) ^ 2 := by
  classical
  have hamgm : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
    intro a b c ha hb hc
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h1 :
      (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
        F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) ≤
      ((∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1), F m1 ^ 3) +
       (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1), F m2 ^ 3) +
       (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
         F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) ^ 3)) / 3 := by
    have hsplit :
        ((∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1), F m1 ^ 3) +
         (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1), F m2 ^ 3) +
         (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
           F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) ^ 3)) / 3 =
        ∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
          (F m1 ^ 3 + F m2 ^ 3 + F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) ^ 3) / 3 := by
      simp_rw [← Finset.sum_div, ← Finset.sum_add_distrib]
    rw [hsplit]
    refine Finset.sum_le_sum (fun m1 hm1 => Finset.sum_le_sum (fun m2 hm2 => ?_))
    have hm1_1 : 1 ≤ m1 := (mem_Icc.mp hm1).1
    have hm2_1 : 1 ≤ m2 := (mem_Icc.mp (mem_filter.mp hm2).1).1
    have hne : m2 ≠ m1 := (mem_filter.mp hm2).2
    have hm10 : m1 ≠ 0 := by omega
    have hm20 : m2 ≠ 0 := by omega
    have hd0 : Int.natAbs ((m1 : ℤ) - (m2 : ℤ)) ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    exact hamgm _ _ _ (le_trans zero_le_one (F_ge_one hm10))
      (le_trans zero_le_one (F_ge_one hm20)) (le_trans zero_le_one (F_ge_one hd0))
  have hcardN : ((Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
  have hS1 : (∑ m1 ∈ Icc 1 N, ∑ _m2 ∈ (Icc 1 N).filter (· ≠ m1), F m1 ^ 3) ≤
      Real.exp 512 * (N : ℝ) ^ 2 := by
    calc
      (∑ m1 ∈ Icc 1 N, ∑ _m2 ∈ (Icc 1 N).filter (· ≠ m1), F m1 ^ 3)
          ≤ ∑ m1 ∈ Icc 1 N, (N : ℝ) * F m1 ^ 3 := by
        refine Finset.sum_le_sum (fun m1 hm1 => ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : (((Icc 1 N).filter (· ≠ m1)).card : ℝ) ≤ (N : ℝ) := by
          rw [← hcardN]; exact_mod_cast Finset.card_filter_le _ _
        have hm1_1 : 1 ≤ m1 := (mem_Icc.mp hm1).1
        have hF0 : 0 ≤ F m1 ^ 3 := pow_nonneg (le_trans zero_le_one (F_ge_one (by omega))) 3
        exact mul_le_mul_of_nonneg_right hc hF0
      _ = (N : ℝ) * ∑ m1 ∈ Icc 1 N, F m1 ^ 3 := (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℝ) * (Real.exp 512 * (N : ℝ)) := mul_le_mul_of_nonneg_left (sum_F_cube_le N) (Nat.cast_nonneg N)
      _ = Real.exp 512 * (N : ℝ) ^ 2 := by ring
  have hS2 : (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1), F m2 ^ 3) ≤
      Real.exp 512 * (N : ℝ) ^ 2 := by
    calc
      (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1), F m2 ^ 3)
          ≤ ∑ _m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N, F m2 ^ 3 := by
        refine Finset.sum_le_sum (fun m1 _ => ?_)
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m2 hm2 _ => ?_)
        have hm2_1 : 1 ≤ m2 := (mem_Icc.mp hm2).1
        exact pow_nonneg (le_trans zero_le_one (F_ge_one (by omega))) 3
      _ = (N : ℝ) * ∑ m2 ∈ Icc 1 N, F m2 ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardN]
      _ ≤ Real.exp 512 * (N : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (sum_F_cube_le N) (Nat.cast_nonneg N)
        linarith
  have hS3 : (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
      F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) ^ 3) ≤ 2 * Real.exp 512 * (N : ℝ) ^ 2 := by
    have hsplit : ∀ m1 ∈ Icc 1 N,
        (∑ m2 ∈ (Icc 1 N).filter (· ≠ m1), F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) ^ 3) ≤
        2 * ∑ d ∈ Icc 1 N, F d ^ 3 := by
      intro m1 hm1
      have hsub1 : (Icc 1 N).filter (fun m2 => m2 ≠ m1) =
          ((Icc 1 N).filter (fun m2 => m2 < m1)) ∪ ((Icc 1 N).filter (fun m2 => m1 < m2)) := by
        ext m2
        simp only [mem_filter, mem_union]
        have hne : m2 ≠ m1 ↔ m2 < m1 ∨ m1 < m2 := Nat.ne_iff_lt_or_gt
        tauto
      have hdisj : Disjoint ((Icc 1 N).filter (fun m2 => m2 < m1))
          ((Icc 1 N).filter (fun m2 => m1 < m2)) := by
        rw [Finset.disjoint_left]; intro m2 h1 h2
        have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2; omega
      rw [hsub1, Finset.sum_union hdisj]
      let f3 : ℕ → ℝ := fun d => F d ^ 3
      have hlt : (∑ m2 ∈ (Icc 1 N).filter (· < m1), F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) ^ 3) ≤
          ∑ d ∈ Icc 1 N, F d ^ 3 := by
        have hinj : Set.InjOn (fun m2 => m1 - m2) ((Icc 1 N).filter (· < m1)) := by
          intro a ha b hb heq
          change m1 - a = m1 - b at heq
          have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2; omega
        have himg : ((Icc 1 N).filter (· < m1)).image (fun m2 => m1 - m2) ⊆ Icc 1 N := by
          intro d hd
          obtain ⟨m2, hm2, rfl⟩ := mem_image.mp hd
          have hm1N := (mem_Icc.mp hm1).2
          have hm2lt := (mem_filter.mp hm2).2
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        calc
          _ = ∑ m2 ∈ (Icc 1 N).filter (· < m1), f3 (m1 - m2) := by
            refine Finset.sum_congr rfl (fun m2 hm2 => ?_)
            have h2 := (mem_filter.mp hm2).2
            dsimp [f3]
            rw [show Int.natAbs ((m1 : ℤ) - (m2 : ℤ)) = m1 - m2 by omega]
          _ = ∑ d ∈ ((Icc 1 N).filter (· < m1)).image (fun m2 => m1 - m2), f3 d :=
            (Finset.sum_image (f := f3) hinj).symm
          _ ≤ ∑ d ∈ Icc 1 N, f3 d :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun d hd _ => by
              have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
              exact pow_nonneg (le_trans zero_le_one (F_ge_one (by omega))) 3)
      have hgt : (∑ m2 ∈ (Icc 1 N).filter (m1 < ·), F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) ^ 3) ≤
          ∑ d ∈ Icc 1 N, F d ^ 3 := by
        have hinj : Set.InjOn (fun m2 => m2 - m1) ((Icc 1 N).filter (m1 < ·)) := by
          intro a ha b hb heq
          change a - m1 = b - m1 at heq
          have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2; omega
        have himg : ((Icc 1 N).filter (m1 < ·)).image (fun m2 => m2 - m1) ⊆ Icc 1 N := by
          intro d hd
          obtain ⟨m2, hm2, rfl⟩ := mem_image.mp hd
          have hm2N := (mem_Icc.mp (mem_filter.mp hm2).1).2
          have hm2gt := (mem_filter.mp hm2).2
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        calc
          _ = ∑ m2 ∈ (Icc 1 N).filter (m1 < ·), f3 (m2 - m1) := by
            refine Finset.sum_congr rfl (fun m2 hm2 => ?_)
            have h2 := (mem_filter.mp hm2).2
            dsimp [f3]
            rw [show Int.natAbs ((m1 : ℤ) - (m2 : ℤ)) = m2 - m1 by omega]
          _ = ∑ d ∈ ((Icc 1 N).filter (m1 < ·)).image (fun m2 => m2 - m1), f3 d :=
            (Finset.sum_image (f := f3) hinj).symm
          _ ≤ ∑ d ∈ Icc 1 N, f3 d :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun d hd _ => by
              have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
              exact pow_nonneg (le_trans zero_le_one (F_ge_one (by omega))) 3)
      linarith
    calc
      _ ≤ ∑ _m1 ∈ Icc 1 N, 2 * ∑ d ∈ Icc 1 N, F d ^ 3 := Finset.sum_le_sum hsplit
      _ = (N : ℝ) * (2 * ∑ d ∈ Icc 1 N, F d ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul, hcardN]
      _ ≤ (N : ℝ) * (2 * (Real.exp 512 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_F_cube_le N) (by norm_num))
          (Nat.cast_nonneg N)
      _ = 2 * Real.exp 512 * (N : ℝ) ^ 2 := by ring
  have hexp_pos : (0 : ℝ) < Real.exp 512 := Real.exp_pos _
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-! ## 6. Interval residue-class count error `≤ 1` -/

/-- For any `a ≤ b`, `1 ≤ d`, and `c < d`, the number of `q ∈ Ioc a b` with `q % d = c` differs
from `(b - a) / d` by at most `1`. -/
theorem card_Ioc_mod_err (a b d c : ℕ) (hab : a ≤ b) (hd : 1 ≤ d) (hc : c < d) :
    |(((Ioc a b).filter (fun q => q % d = c)).card : ℝ) - (((Ioc a b).card : ℝ) / (d : ℝ))| ≤ 1 := by
  classical
  have hd0 : 0 < d := hd
  have hcardI : (Ioc a b).card = b - a := Nat.card_Ioc a b
  -- Exact count in a single residue class over a block of length `d` is `1`.
  have hblock : ∀ m : ℕ, ((Ioc m (m + d)).filter (fun q => q % d = c)).card = 1 := by
    intro m
    let r : ℕ := (c + d - (m + 1) % d) % d
    let q0 : ℕ := m + 1 + r
    have hr_lt : r < d := Nat.mod_lt _ hd0
    have hq0_mem : q0 ∈ (Ioc m (m + d)).filter (fun q => q % d = c) := by
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hmod : (m + 1) % d < d := Nat.mod_lt _ hd0
      have hadd : (m + 1) % d + (c + d - (m + 1) % d) = c + d := by omega
      calc q0 % d = ((m + 1) % d + ((c + d - (m + 1) % d) % d) % d) % d := by
            dsimp [q0, r]; exact Nat.add_mod _ _ _
        _ = ((m + 1) % d % d + (c + d - (m + 1) % d) % d) % d := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = ((m + 1) % d + (c + d - (m + 1) % d)) % d := (Nat.add_mod _ _ _).symm
        _ = (c + d) % d := by rw [hadd]
        _ = c := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    have huniq : (Ioc m (m + d)).filter (fun q => q % d = c) = {q0} := by
      ext q
      simp only [mem_singleton]
      constructor
      · intro hq
        obtain ⟨hqI, hqmod⟩ := mem_filter.mp hq
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hqI
        have hq0I := mem_Ioc.mp (mem_filter.mp hq0_mem).1
        have hq0mod := (mem_filter.mp hq0_mem).2
        have hmodeq : q ≡ q0 [MOD d] := hqmod.trans hq0mod.symm
        by_cases hle : q0 ≤ q
        · have hdvd : d ∣ q - q0 := (Nat.modEq_iff_dvd' hle).mp hmodeq.symm
          have hlt : q - q0 < d := by omega
          have h0 : q - q0 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          omega
        · have hle' : q ≤ q0 := by omega
          have hdvd : d ∣ q0 - q := (Nat.modEq_iff_dvd' hle').mp hmodeq
          have hlt : q0 - q < d := by omega
          have h0 : q0 - q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          omega
      · rintro rfl; exact hq0_mem
    rw [huniq, Finset.card_singleton]
  -- By induction on `k`, `Ioc a (a + k * d)` has exact count `k`.
  have hk_blocks : ∀ k : ℕ, ((Ioc a (a + k * d)).filter (fun q => q % d = c)).card = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Ioc a (a + (k + 1) * d) = Ioc a (a + k * d) ∪ Ioc (a + k * d) (a + k * d + d) := by
        ext q; simp only [mem_Ioc, mem_union]; ring_nf; omega
      have hdisj : Disjoint (Ioc a (a + k * d)) (Ioc (a + k * d) (a + k * d + d)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have := (mem_Ioc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj),
        ih, hblock]
  let k : ℕ := (b - a) / d
  have hk_lo : a + k * d ≤ b := by
    have h1 : k * d ≤ b - a := Nat.div_mul_le_self (b - a) d
    omega
  have hk_hi : b ≤ a + (k + 1) * d := by
    have hdiv : d * k + (b - a) % d = b - a := Nat.div_add_mod (b - a) d
    have hmod : (b - a) % d < d := Nat.mod_lt (b - a) hd0
    have hcomm : (k + 1) * d = d * k + d := by ring
    omega
  have hsub1 : (Ioc a (a + k * d)).filter (fun q => q % d = c) ⊆
      (Ioc a b).filter (fun q => q % d = c) := by
    intro q hq; obtain ⟨hqI, hm⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hqI).1, (mem_Ioc.mp hqI).2.trans hk_lo⟩, hm⟩
  have hsub2 : (Ioc a b).filter (fun q => q % d = c) ⊆
      (Ioc a (a + (k + 1) * d)).filter (fun q => q % d = c) := by
    intro q hq; obtain ⟨hqI, hm⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hqI).1, (mem_Ioc.mp hqI).2.trans hk_hi⟩, hm⟩
  have hclo : k ≤ ((Ioc a b).filter (fun q => q % d = c)).card := by
    rw [← hk_blocks k]; exact Finset.card_le_card hsub1
  have hchi : ((Ioc a b).filter (fun q => q % d = c)).card ≤ k + 1 := by
    rw [← hk_blocks (k + 1)]; exact Finset.card_le_card hsub2
  have hcloR : (k : ℝ) ≤ (((Ioc a b).filter (fun q => q % d = c)).card : ℝ) := by exact_mod_cast hclo
  have hchiR : (((Ioc a b).filter (fun q => q % d = c)).card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hchi
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hqlo : (k : ℝ) ≤ ((b - a : ℕ) : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self (b - a) d
  have hqhi : ((b - a : ℕ) : ℝ) / (d : ℝ) ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hdpos]
    have : b - a ≤ (k + 1) * d := by
      have hdiv := Nat.div_add_mod (b - a) d; have hmod := Nat.mod_lt (b - a) hd0
      dsimp [k] at *; nlinarith
    exact_mod_cast this
  rw [hcardI, abs_le]
  constructor <;> linarith

end SharpLogArith

