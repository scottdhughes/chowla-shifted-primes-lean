import SqModelDefs
import OwnerSqCram
import CramerWRangeProof1131

/-!
# Audit checks for SqModel: the three pins and the consumer term

* `vwVals : SqModel.VwVals`, `vwBounds : SqModel.VwBounds`, `vwFactor : SqModel.VwFactor`.
* `sqCor : OwnerSqCram.SqCramBody → SqModel.SqModelBody → SqCorBody`: (eq:squaresmodel), line 414, with
 `w = L^B`, in the indexing of the frozen statement.
-/

namespace OwnerSqModel

open Finset

theorem primes3 : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
theorem primes5 : (Icc 1 5).filter Nat.Prime = {2, 3, 5} := by decide

theorem cZ3 : Rough.cZ 3 = 3 := by
  unfold Rough.cZ
  rw [show ⌊(3 : ℝ)⌋₊ = 3 from Nat.floor_ofNat 3, primes3]
  norm_num

theorem cZ5 : Rough.cZ 5 = 15 / 4 := by
  unfold Rough.cZ
  rw [show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5, primes5]
  norm_num

theorem vwVals : SqModel.VwVals := by
  refine ⟨cZ3, cZ5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold SqModel.vw
    rw [cZ3, show ⌊(3 : ℝ)⌋₊ = 3 from Nat.floor_ofNat 3,
      show (Icc 1 3).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (1 : ℤ).natAbs ∧ ¬ p ∣ 1) = {3} by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ3, show ⌊(3 : ℝ)⌋₊ = 3 from Nat.floor_ofNat 3,
      show (Icc 1 3).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (1 : ℤ).natAbs ∧ ¬ p ∣ 3) = ∅ by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ5, show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5,
      show (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (3 : ℤ).natAbs ∧ ¬ p ∣ 1) = {5} by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ5, show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5,
      show (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (3 : ℤ).natAbs ∧ ¬ p ∣ 5) = ∅ by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ5, show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5,
      show (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (1 : ℤ).natAbs ∧ ¬ p ∣ 1) = {3, 5} by decide]
    norm_num
  · unfold SqModel.vw
    rw [cZ5, show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_ofNat 5,
      show (Icc 1 5).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * (1 : ℤ).natAbs ∧ ¬ p ∣ 15) = ∅ by decide]
    norm_num

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  refine Finset.prod_nonneg ?_
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  exact div_nonneg (by linarith) (by linarith)

theorem vwBounds : SqModel.VwBounds := by
  intro ν w N
  have hfac : ∀ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ N),
      0 ≤ (1 - 1 / ((p : ℝ) - 1)) ∧ (1 - 1 / ((p : ℝ) - 1)) ≤ 1 := by
    intro p hp
    obtain ⟨hpr, h2, _⟩ := (Finset.mem_filter.1 hp).2
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact h2 (dvd_mul_right 2 _)
    have hp3 : 3 ≤ p := by
      have := hpr.two_le
      omega
    have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hle : 1 / ((p : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    have hnn : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  have h01 := Finset.prod_induction (fun p : ℕ => (1 - 1 / ((p : ℝ) - 1))) (fun y : ℝ => 0 ≤ y ∧ y ≤ 1)
    (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, by
      nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hb.1, hb.2]⟩) ⟨zero_le_one, le_rfl⟩ hfac
  have h0 := h01.1
  have h1 := h01.2
  unfold SqModel.vw
  exact ⟨mul_nonneg (cZ_nonneg w) h0, mul_le_of_le_one_right (cZ_nonneg w) h1⟩

theorem vwFactor : SqModel.VwFactor := by
  intro ν w N hN
  unfold SqModel.vw
  have hsplit : (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ 1) =
      (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ N) ∪
        N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1, hw⟩, hp, hM, _⟩
      by_cases hd : p ∣ N
      · right
        exact ⟨⟨hp, hd, by omega⟩, (Nat.le_floor_iff' (by omega)).1 hw, hM⟩
      · left
        exact ⟨⟨h1, hw⟩, hp, hM, hd⟩
    · rintro (⟨⟨h1, hw⟩, hp, hM, _⟩ | ⟨⟨hp, _, _⟩, hw, hM⟩)
      · exact ⟨⟨h1, hw⟩, hp, hM, fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)⟩
      · exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff' hp.ne_zero).2 hw⟩, hp, hM,
          fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)⟩
  have hdisj : Disjoint ((Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * ν.natAbs ∧ ¬ p ∣ N))
      (N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.1 h1).2.2.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 h2).1)
  rw [hsplit, Finset.prod_union hdisj, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
  have hone : ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs),
      ((1 - 1 / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    refine Finset.prod_eq_one ?_
    intro p hp
    obtain ⟨hpf, _, hM⟩ := Finset.mem_filter.1 hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact hM (dvd_mul_right 2 _)
    have hp3 : 3 ≤ p := by
      have := hpr.two_le
      omega
    have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [hone, mul_one]

/-- `bC` of the two files agree. -/
theorem bC_eq : SqModel.bC = OwnerSqCram.bC := rfl

/-- (eq:squaresmodel), line 414, with `w = L^B`. -/
def SqCorBody : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → η < 1 / 2 → ν ≠ 0 →
    ∃ B K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt SqModel.bC ((p : ℤ) + ν) -
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
            Mob.atInt (SqModel.bv ν (Real.log x ^ B)) ((n : ℤ) + ν)‖ ≤
        K * x * Real.log x ^ (-(3 / 4 : ℝ) + η)

theorem sqCor (hC : OwnerSqCram.SqCramBody) (hM : SqModel.SqModelBody) : SqCorBody := by
  obtain ⟨B0, hB0⟩ := hC
  intro η ν hη hη2 hν
  obtain ⟨K1, x1, h1⟩ := hB0 η ν hη hη2 hν
  obtain ⟨B1, K2, x2, h2⟩ := hM η ν hη hη2 hν
  have hev := Real.tendsto_log_atTop.eventually
    ((CramerWRangeProof1131.eventually_mul_log_le_rpow_half (max B0 B1)).and
      (Filter.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max B0 B1, K1 + K2, max (max (max x1 x2) a) 1, ?_⟩
  intro x hx
  have hxm : max (max x1 x2) a ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxm
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxm
  obtain ⟨hup, hL1⟩ := ha x (le_trans (le_max_right _ _) hxm)
  have hL0 : 0 < Real.log x := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hx)
  set w : ℝ := Real.log x ^ (max B0 B1) with hw
  have hwB0 : Real.log x ^ B0 ≤ w := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hwB1 : Real.log x ^ B1 ≤ w := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hwup : w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
    rw [hw, Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.mpr ((mul_comm _ _).trans_le hup)
  have e1 := h1 x hx1 w hwB0 hwup
  have e2 := h2 x hx2 w hwB1 hwup
  rw [← bC_eq] at e1
  have hLp : 0 ≤ x * Real.log x ^ (-(3 / 4 : ℝ) + η) :=
    mul_nonneg hx0.le (Real.rpow_nonneg hL0.le _)
  calc ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt SqModel.bC ((p : ℤ) + ν) -
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
            Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν)‖
      ≤ ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt SqModel.bC ((p : ℤ) + ν) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν)‖ +
        ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt SqModel.bC ((n : ℤ) + ν) -
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
            Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν)‖ := by
          refine le_trans (le_of_eq ?_) (norm_add_le _ _)
          congr 1
          ring
    _ ≤ K1 * x * Real.log x ^ (-(3 / 4 : ℝ) + η) + K2 * x * Real.log x ^ (-(3 / 4 : ℝ) + η) :=
          add_le_add e1 e2
    _ = (K1 + K2) * x * Real.log x ^ (-(3 / 4 : ℝ) + η) := by ring

end OwnerSqModel
