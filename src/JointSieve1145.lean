import CramerPlan
import JointResidue1145
import SieveAnalytic1018
import Remainder1018
import JointProduct1129

noncomputable section
open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace JointSieve1145

/-- A generic residue sieve with at most two forbidden classes at each prime. -/
theorem upper_residue (hSelberg : SelbergPack.FundamentalTheoremSimple) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (h2 : ∀ p ∈ S, (Ω p).card ≤ 2)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (hm : 4 * (∑ p ∈ S, ((Ω p).card : ℝ) / p * Real.log p) ≤ Real.log D) :
    (((Ioc Y1 Y2).filter (fun n : ℕ => ∀ p ∈ S, (n : ZMod p) ∉ Ω p)).card : ℝ) ≤
      2 * ((Y2 - Y1 : ℕ) : ℝ) * (∏ p ∈ S, (1 - ((Ω p).card : ℝ) / p)) +
        D * (1 + Real.log D)^6 := by
  classical
  by_cases he : S = ∅
  · subst S
    have herr : 0 ≤ D * (1 + Real.log D)^6 := by positivity
    have hlen : (0 : ℝ) ≤ (Y2 - Y1 : ℕ) := Nat.cast_nonneg _
    simpa using (show ((Y2 - Y1 : ℕ) : ℝ) ≤
      2 * ((Y2 - Y1 : ℕ) : ℝ) + D * (1 + Real.log D)^6 by linarith)
  have hmoment : 0 < ∑ p ∈ S, ((Ω p).card : ℝ) / p * Real.log p := by
    apply sum_pos
    · intro p hp
      exact mul_pos (div_pos (by exact_mod_cast hpos p hp)
        (by exact_mod_cast (hS p hp).pos))
        (Real.log_pos (by exact_mod_cast (hS p hp).one_lt))
    · exact nonempty_iff_ne_empty.mpr he
  have hD' : 1 < D := by
    apply (Real.log_pos_iff (by linarith : 0 ≤ D)).mp
    linarith
  let s := JointResidue1145.residueSieve S hS Ω hpos hlt Y1 Y2 D hD
  have hfac : s.prodPrimes.primeFactors = S := Nat.primeFactors_prod hS
  have hprime (p : ℕ) (hp : p.Prime) : s.nu p = ((Ω p).card : ℝ) / p := by
    change JointResidue1145.nuFun Ω p = _
    simp only [JointResidue1145.nuFun, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
      hp.primeFactors, prod_singleton]
  have hm' : 4 * (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) ≤
      Real.log s.level := by
    change _ ≤ Real.log D
    rw [hfac]
    convert hm using 1
    congr 1
    apply sum_congr rfl
    intro p hp
    rw [hprime p (hS p hp)]
  have hG : 0 < ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹ := by
    apply prod_pos
    intro p hp
    exact inv_pos.mpr (sub_pos.mpr (s.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      2 * s.totalMass * (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) := by
    calc
      _ ≤ s.totalMass / ((∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (SieveProbe1018.bounding_sum_half s hD' hm')
      _ = _ := by rw [prod_inv_distrib]; field_simp
  have hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ (2 : ℝ)^ω d := by
    intro d hd
    exact JointResidue1145.abs_rem_le_two_pow S hS Ω hpos hlt Y1 Y2 D hD h2
      (Nat.dvd_of_mem_divisors hd)
  have herr : (∑ d ∈ s.prodPrimes.divisors,
      if (d : ℝ) ≤ s.level then (3 : ℝ)^ω d * |s.rem d| else 0) ≤
      s.level * (1 + Real.log s.level)^6 := by
    refine le_trans (sum_le_sum fun d hd => ?_)
      (SieveProbe1018.omega_remainder_bound s.prodPrimes 6
        s.prodPrimes_squarefree s.level s.one_le_level)
    split_ifs
    · norm_num only [Nat.cast_ofNat]
      rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
      exact mul_le_mul_of_nonneg_left (hrem d hd) (by positivity)
    · exact le_rfl
  have hb := (hSelberg s).trans (add_le_add hmain herr)
  rw [JointResidue1145.siftedSum_eq, hfac] at hb
  have hprod : (∏ p ∈ S, (1 - s.nu p)) =
      ∏ p ∈ S, (1 - ((Ω p).card : ℝ) / p) := by
    apply prod_congr rfl
    intro p hp
    rw [hprime p (hS p hp)]
  rw [hprod] at hb
  exact hb

def root (fa : ℕ) (ν : ℤ) (p : ℕ) : ZMod p := -(fa : ZMod p)⁻¹ * ν

def omegaSet (P Q : Finset ℕ) (fa : ℕ) (ν : ℤ) (p : ℕ) : Finset (ZMod p) :=
  (if p ∈ P then {0} else ∅) ∪ (if p ∈ Q then {root fa ν p} else ∅)

theorem root_data (Q : Finset ℕ) (fa : ℕ) (ν : ℤ)
    (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ) * ν)
    {p : ℕ} (hp : p ∈ Q) :
    root fa ν p ≠ 0 ∧ ∀ x : ZMod p,
      (fa : ZMod p) * x + ν = 0 ↔ x = root fa ν p := by
  letI : Fact p.Prime := ⟨(hq p hp).1⟩
  have hab : (fa : ZMod p) * (ν : ZMod p) ≠ 0 := by
    intro h
    apply (hq p hp).2.2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h
  have ha := left_ne_zero_of_mul hab
  have hb := right_ne_zero_of_mul hab
  refine ⟨mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) hb, ?_⟩
  intro x
  constructor
  · intro hx
    apply (mul_left_cancel₀ ha)
    change (fa : ZMod p) * x = (fa : ZMod p) * (-(fa : ZMod p)⁻¹ * ν)
    calc
      _ = -(ν : ZMod p) := eq_neg_of_add_eq_zero_left hx
      _ = _ := by field_simp
  · intro hx
    rw [hx]
    dsimp [root]
    field_simp
    ring

theorem omega_card (P Q : Finset ℕ) (fa : ℕ) (ν : ℤ)
    (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ) * ν)
    (p : ℕ) :
    (omegaSet P Q fa ν p).card = (if p ∈ P then 1 else 0) + (if p ∈ Q then 1 else 0) := by
  classical
  by_cases hP : p ∈ P <;> by_cases hQ : p ∈ Q
  · have hne := (root_data Q fa ν hq hQ).1
    simp [omegaSet, hP, hQ, hne.symm]
  · simp [omegaSet, hP, hQ]
  · simp [omegaSet, hP, hQ]
  · simp [omegaSet, hP, hQ]

theorem omega_avoid (P Q : Finset ℕ) (fa : ℕ) (ν : ℤ)
    (hp : ∀ p ∈ P, p.Prime)
    (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ) * ν)
    (n : ℕ) :
    (∀ p ∈ P ∪ Q, (n : ZMod p) ∉ omegaSet P Q fa ν p) ↔
      (∀ p ∈ P, ¬ p ∣ n) ∧ ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν := by
  classical
  have hmem (p : ℕ) : (n : ZMod p) ∈ omegaSet P Q fa ν p ↔
      (p ∈ P ∧ p ∣ n) ∨ (p ∈ Q ∧ (p : ℤ) ∣ (fa : ℤ) * n + ν) := by
    simp only [omegaSet, mem_union]
    have hf : (n : ZMod p) ∈ (if p ∈ P then ({0} : Finset (ZMod p)) else ∅) ↔ p ∈ P ∧ p ∣ n := by
      by_cases h : p ∈ P <;> simp [h, ZMod.natCast_eq_zero_iff]
    have hg : (n : ZMod p) ∈ (if p ∈ Q then ({root fa ν p} : Finset (ZMod p)) else ∅) ↔
        p ∈ Q ∧ (p : ℤ) ∣ (fa : ℤ) * n + ν := by
      by_cases h : p ∈ Q
      · simp only [h, if_true, mem_singleton, true_and]
        rw [← (root_data Q fa ν hq h).2, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rfl
      · simp [h]
    rw [hf, hg]
  simp_rw [hmem]
  constructor
  · intro h
    exact ⟨fun p hp hd => h p (mem_union_left Q hp) (Or.inl ⟨hp, hd⟩),
      fun p hp hd => h p (mem_union_right P hp) (Or.inr ⟨hp, hd⟩)⟩
  · rintro ⟨hP, hQ⟩ p _ (⟨hp, hd⟩ | ⟨hp, hd⟩)
    · exact hP p hp hd
    · exact hQ p hp hd

theorem sum_union_left (P Q : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ P ∪ Q, if p ∈ P then f p else 0) = ∑ p ∈ P, f p := by
  classical
  rw [← sum_filter]
  congr 1
  ext p
  simp

theorem prod_union_left (P Q : Finset ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ P ∪ Q, if p ∈ P then f p else 1) = ∏ p ∈ P, f p := by
  classical
  rw [← prod_filter]
  congr 1
  ext p
  simp

theorem omega_moment (P Q : Finset ℕ) (fa : ℕ) (ν : ℤ)
    (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ) * ν) :
    (∑ p ∈ P ∪ Q, ((omegaSet P Q fa ν p).card : ℝ) / p * Real.log p) =
      (∑ p ∈ P, Real.log p / p) + ∑ p ∈ Q, Real.log p / p := by
  classical
  calc
    _ = ∑ p ∈ P ∪ Q,
        ((if p ∈ P then Real.log p / p else 0) +
          (if p ∈ Q then Real.log p / p else 0)) := by
      apply sum_congr rfl
      intro p _
      rw [omega_card P Q fa ν hq]
      by_cases hP : p ∈ P <;> by_cases hQ : p ∈ Q <;> simp [hP, hQ] <;> ring
    _ = _ := by
      rw [sum_add_distrib, sum_union_left P Q]
      rw [union_comm P Q, sum_union_left Q P]

theorem omega_product (P Q : Finset ℕ) (fa : ℕ) (ν : ℤ)
    (hp : ∀ p ∈ P, p.Prime)
    (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ) * ν) :
    (∏ p ∈ P ∪ Q, (1 - ((omegaSet P Q fa ν p).card : ℝ) / p)) ≤
      (∏ p ∈ P, (1 - 1 / (p : ℝ))) * (∏ p ∈ Q, (1 - 1 / (p : ℝ))) := by
  classical
  have hnonneg (p : ℕ) (h : p ∈ P ∪ Q) :
      0 ≤ 1 - ((omegaSet P Q fa ν p).card : ℝ) / p := by
    have hlt : (omegaSet P Q fa ν p).card < p := by
      rw [omega_card P Q fa ν hq]
      by_cases hQ : p ∈ Q
      · have := (hq p hQ).2.1
        split_ifs <;> omega
      · have hP := (mem_union.mp h).resolve_right hQ
        simp only [hP, hQ, if_true, if_false, add_zero]
        exact (hp p hP).one_lt
    have hprime : p.Prime := (mem_union.mp h).elim (hp p) (fun hh => (hq p hh).1)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    exact sub_nonneg.mpr ((div_le_one hp0).mpr (by exact_mod_cast hlt.le))
  calc
    _ ≤ ∏ p ∈ P ∪ Q,
        ((if p ∈ P then 1 - 1 / (p : ℝ) else 1) *
          (if p ∈ Q then 1 - 1 / (p : ℝ) else 1)) := by
      apply prod_le_prod₀ hnonneg
      intro p h
      rw [omega_card P Q fa ν hq]
      by_cases hP : p ∈ P <;> by_cases hQ : p ∈ Q
      · simp only [hP, hQ, if_true]
        push_cast
        simpa only [div_eq_mul_inv, one_mul] using
          JointProduct1129.factor_le ((p : ℝ)⁻¹)
      · simp [hP, hQ]
      · simp [hP, hQ]
      · simp [hP, hQ]
    _ = _ := by
      rw [prod_mul_distrib, prod_union_left P Q]
      rw [union_comm P Q, prod_union_left Q P]

/-- Stronger than the requested cutoff form: the base primes may be any finite set. -/
theorem joint_for_sets (hSelberg : SelbergPack.FundamentalTheoremSimple) (P Q : Finset ℕ) (fa : ℕ) (ν : ℤ) (D : ℝ) (Y1 Y2 : ℕ)
    (hp : ∀ p ∈ P, p.Prime)
    (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ) * ν)
    (hD : 1 ≤ D)
    (hm : 4 * ((∑ p ∈ P, Real.log p / p) + ∑ q ∈ Q, Real.log q / q) ≤ Real.log D) :
    (((Ioc Y1 Y2).filter (fun n : ℕ => (∀ p ∈ P, ¬ p ∣ n) ∧
        ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν)).card : ℝ) ≤
      2 * ((Y2 - Y1 : ℕ) : ℝ) * (∏ p ∈ P, (1 - 1 / (p : ℝ))) *
        (∏ q ∈ Q, (1 - 1 / (q : ℝ))) + D * (1 + Real.log D)^6 := by
  classical
  have hS : ∀ p ∈ P ∪ Q, p.Prime :=
    fun p h => (mem_union.mp h).elim (hp p) (fun hq' => (hq p hq').1)
  have hpos : ∀ p ∈ P ∪ Q, 0 < (omegaSet P Q fa ν p).card := by
    intro p h
    rw [omega_card P Q fa ν hq]
    by_cases hP : p ∈ P
    · simp [hP]
    · have hQ : p ∈ Q := (mem_union.mp h).resolve_left hP
      simp [hP, hQ]
  have h2 : ∀ p ∈ P ∪ Q, (omegaSet P Q fa ν p).card ≤ 2 := by
    intro p _
    rw [omega_card P Q fa ν hq]
    split_ifs <;> omega
  have hlt : ∀ p ∈ P ∪ Q, (omegaSet P Q fa ν p).card < p := by
    intro p h
    by_cases hQ : p ∈ Q
    · exact (h2 p h).trans_lt (hq p hQ).2.1
    · have hP := (mem_union.mp h).resolve_right hQ
      rw [omega_card P Q fa ν hq]
      simpa only [hP, hQ, if_true, if_false, add_zero] using (hp p hP).one_lt
  have h := upper_residue hSelberg (P ∪ Q) hS (omegaSet P Q fa ν) hpos hlt h2 Y1 Y2 D hD
    (by rw [omega_moment P Q fa ν hq]; exact hm)
  simp_rw [omega_avoid P Q fa ν hp hq] at h
  refine h.trans ?_
  calc
    _ ≤ 2 * ((Y2 - Y1 : ℕ) : ℝ) *
        ((∏ p ∈ P, (1 - 1 / (p : ℝ))) * (∏ q ∈ Q, (1 - 1 / (q : ℝ)))) +
          D * (1 + Real.log D)^6 :=
      add_le_add (mul_le_mul_of_nonneg_left (omega_product P Q fa ν hp hq)
        (show (0 : ℝ) ≤ 2 * ((Y2 - Y1 : ℕ) : ℝ) by positivity)) le_rfl
    _ = _ := by ring

theorem jointSieve (hSelberg : SelbergPack.FundamentalTheoremSimple) : CramerPlan.JointSieve := by
  intro Q fa ν z D Y1 Y2 hq hD hm
  exact joint_for_sets hSelberg ((Icc 1 ⌊z⌋₊).filter Nat.Prime) Q fa ν D Y1 Y2
    (fun p hp => (mem_filter.mp hp).2) hq hD hm

end JointSieve1145
