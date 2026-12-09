import Rankin1353
import Large1353
import TailCert1354

namespace Tail1354
open Finset ArithmeticFunction

noncomputable def F (δ : ℝ) : ArithmeticFunction ℝ :=
  prodPrimeFactors (fun p => (p : ℝ)^δ / ((p : ℝ)-1))

lemma totient_squarefree (n : ℕ) (hn : Squarefree n) :
    (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ)-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
    Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul, Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

lemma F_prime (δ : ℝ) (p : ℕ) (hp : p.Prime) :
    F δ p = (p : ℝ)^δ / ((p : ℝ)-1) := by
  simp [F, prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

lemma F_eq (δ : ℝ) (n : ℕ) (hn : Squarefree n) :
    F δ n = (n : ℝ)^δ / (n.totient : ℝ) := by
  rw [F, prodPrimeFactors_apply hn.ne_zero, prod_div_distrib,
    ← totient_squarefree n hn]
  congr 1
  rw [Real.finsetProd_rpow _ _ (fun p hp => Nat.cast_nonneg p),
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

lemma euler_sum (δ : ℝ) (P : ℕ) (hP : Squarefree P) :
    (∑ e ∈ P.divisors, (e : ℝ)^δ / (e.totient : ℝ)) =
      ∏ p ∈ P.primeFactors, (1+(p : ℝ)^δ/((p : ℝ)-1)) := by
  classical
  have ht := (IsMultiplicative.prodPrimeFactors
    (fun p => (p : ℝ)^δ/((p : ℝ)-1))).prodPrimeFactors_one_add_of_squarefree hP
  change (∏ p ∈ P.primeFactors, (1+F δ p)) = ∑ e ∈ P.divisors, F δ e at ht
  calc
    _ = ∑ e ∈ P.divisors, F δ e := by
      apply sum_congr rfl
      intro e he
      exact (F_eq δ e (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors he))).symm
    _ = _ := ht.symm.trans (prod_congr rfl (fun p hp => by
      rw [F_prime δ p (Nat.prime_of_mem_primeFactors hp)]))

lemma reciprocal_rankin (δ E : ℝ) (hδ : 0 ≤ δ) (hE : 0 < E)
    (P : ℕ) (hP : Squarefree P) :
    (∑ e ∈ P.divisors.filter (fun e : ℕ => E < (e : ℝ)), 1/(e.totient : ℝ)) ≤
      (∏ p ∈ P.primeFactors, (1+(p : ℝ)^δ/((p : ℝ)-1))) * E^(-δ) := by
  classical
  have ht : E^δ * (∑ e ∈ P.divisors.filter (fun e : ℕ => E < (e : ℝ)),
      1/(e.totient : ℝ)) ≤ ∑ e ∈ P.divisors, (e : ℝ)^δ/(e.totient : ℝ) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ e ∈ P.divisors.filter (fun e : ℕ => E < (e : ℝ)),
          (e : ℝ)^δ/(e.totient : ℝ) := by
        apply sum_le_sum
        intro e he
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hE.le (mem_filter.mp he).2.le hδ) (Nat.cast_nonneg _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  rw [euler_sum δ P hP] at ht
  rw [Real.rpow_neg hE.le]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hE δ)).mpr
  simpa [mul_comm, div_eq_mul_inv] using ht

lemma product_bound (D : ℝ) (hD : ∀ y : ℝ, 2 ≤ y →
    |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ)/(p : ℝ) - Real.log (Real.log y)| ≤ D)
    (h : ℤ) (w : ℝ) (hw : 2 ≤ w) :
    (∏ p ∈ DkPlan.PP w h, (1+(p : ℝ)^(1/Real.log w)/((p : ℝ)-1))) ≤
      Real.exp (6*D) * Real.log w^6 := by
  classical
  have wp : 0 < Real.log w := Real.log_pos (by linarith)
  let primes := (Icc 1 ⌊w⌋₊).filter Nat.Prime
  have hsum : (∑ p ∈ DkPlan.PP w h, (1 : ℝ)/(p : ℝ)) ≤
      ∑ p ∈ primes, (1 : ℝ)/(p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  calc
    _ ≤ ∏ p ∈ DkPlan.PP w h, Real.exp (6/(p : ℝ)) := by
      apply prod_le_prod₀
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Rankin1353.PP_prime w h p hp).two_le
        have : (0 : ℝ) ≤ (p : ℝ)-1 := by linarith
        positivity
      · intro p hp
        have pp := Rankin1353.PP_prime w h p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
        have hpw : (p : ℝ) ≤ w := by
          have hpf := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
          exact (Nat.cast_le.mpr hpf).trans (Nat.floor_le (by linarith))
        have hb := Rankin1353.prime_power_bound w hw p pp hpw
        have hb' : (p : ℝ)^(1/Real.log w)/((p : ℝ)-1) ≤ 6/(p : ℝ) := by
          exact TailCert1354.local_bound (p : ℝ) ((p : ℝ)^(1/Real.log w)) hp2 hb
        exact (add_le_add_right hb' 1).trans (by
          simpa [add_comm] using Real.add_one_le_exp (6/(p : ℝ)))
    _ = Real.exp (6 * ∑ p ∈ DkPlan.PP w h, (1 : ℝ)/(p : ℝ)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ Real.exp (6 * ∑ p ∈ primes, (1 : ℝ)/(p : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ ≤ Real.exp (6*(Real.log (Real.log w)+D)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hd := (abs_le.mp (hD w hw)).2
      dsimp [primes]
      linarith
    _ = _ := by
      rw [show 6*(Real.log (Real.log w)+D) = 6*D+Real.log (Real.log w)*6 by ring,
        Real.exp_add, Real.exp_mul (Real.log (Real.log w)) 6, Real.exp_log wp]
      norm_num [Real.rpow_natCast]

lemma norm_Be (hm : DkModel.DkMoment) (k : ℕ) (hk : 1 ≤ k)
    (h : ℤ) (x : ℝ) (hx : 1 ≤ x) (habs : (h.natAbs : ℝ) ≤ x) (e : ℕ) :
    ‖DkPlan.Be k h x e‖ ≤ 2*x*(1+Real.log (2*x))^(k^2-1) := by
  classical
  calc
    _ ≤ ∑ N ∈ (DkPlan.Ival x h).filter (fun N : ℕ => Nat.Coprime N (h.natAbs*e)),
      ‖Titch.dk k N‖ := norm_sum_le _ _
    _ ≤ ∑ N ∈ DkPlan.Ival x h, Large1353.d k N := by
      simp_rw [Large1353.norm_dk]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro N hN hn
        exact Nat.cast_nonneg _)
    _ ≤ ∑ N ∈ DkPlan.Ival x h, Large1353.d k N^2 := by
      apply sum_le_sum
      intro N hN
      rw [pow_two]
      dsimp [Large1353.d]
      exact_mod_cast Nat.le_mul_self ((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) N)
    _ ≤ _ := Large1353.moment_interval hm k hk h x hx habs

lemma norm_tail (hm : DkModel.DkMoment) (k : ℕ) (hk : 1 ≤ k)
    (h : ℤ) (x w E : ℝ) (hx : 1 ≤ x) (habs : (h.natAbs : ℝ) ≤ x) :
    ‖∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => E < (e : ℝ)),
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.Be k h x e / (e.totient : ℂ)‖ ≤
      (2*x*(1+Real.log (2*x))^(k^2-1)) *
        ∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => E < (e : ℝ)),
          1/(e.totient : ℝ) := by
  classical
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro e he
  rw [norm_div, norm_mul, Complex.norm_natCast, mul_one_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hmu : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_intCast, ← Int.cast_abs, Int.cast_le, Int.cast_one] using
      (show (|ArithmeticFunction.moebius e| : ℝ) ≤ 1 by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e))
  exact (mul_le_of_le_one_left (norm_nonneg _) hmu).trans (norm_Be hm k hk h x hx habs e)

lemma decay (k : ℕ) (hk : 1 ≤ k) (x w : ℝ) (hx : 1 ≤ x) (hw : 2 ≤ w) :
    DkPlan.E0 k x ^ (-(1/Real.log w)) =
      Real.exp (-Real.log x/(4*(k : ℝ)*Real.log w)) := by
  have xp : 0 < x := by linarith
  have kp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have wp : 0 < Real.log w := Real.log_pos (by linarith)
  unfold DkPlan.E0
  rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos xp _), Real.log_rpow xp]
  congr 1
  field_simp

theorem tail : DkPlan.Tail := by
  intro hr hm k h hk hh
  obtain ⟨D,hD⟩ := hr
  refine ⟨2*Real.exp (6*D), max 1 (h.natAbs : ℝ), ?_⟩
  intro x w hx hw hhw
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have habs : (h.natAbs : ℝ) ≤ x := (le_max_right _ _).trans hx
  have wp : 0 < Real.log w := Real.log_pos (by linarith)
  have ep : 0 < DkPlan.E0 k x := Real.rpow_pos_of_pos (by linarith) _
  have ht := reciprocal_rankin (1/Real.log w) (DkPlan.E0 k x) (by positivity) ep
    (DkPlan.Pw w h) (Rankin1353.P_squarefree w h)
  rw [Rankin1353.P_factors] at ht
  have hf := product_bound D hD h w hw
  have ha : 0 ≤ 2*x*(1+Real.log (2*x))^(k^2-1) := by
    have := Real.log_nonneg (show 1 ≤ 2*x by linarith)
    positivity
  calc
    _ ≤ (2*x*(1+Real.log (2*x))^(k^2-1)) *
        ∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => DkPlan.E0 k x < (e : ℝ)),
          1/(e.totient : ℝ) := norm_tail hm k hk h x w (DkPlan.E0 k x) hx1 habs
    _ ≤ (2*x*(1+Real.log (2*x))^(k^2-1)) *
        ((Real.exp (6*D)*Real.log w^6) * DkPlan.E0 k x^(-(1/Real.log w))) := by
      apply mul_le_mul_of_nonneg_left _ ha
      exact ht.trans (mul_le_mul_of_nonneg_right hf (by positivity))
    _ = _ := by
      rw [decay k hk x w hx1 hw]
      ring

end Tail1354
