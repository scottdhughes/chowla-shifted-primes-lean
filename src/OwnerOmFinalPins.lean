import OmFinalDefs

/-!
# Audit proofs of three pins of `OmFinalDefs` (imports `OmFinalDefs` only)

`gPin : OmFinal.GPin`, `cntPin : OmFinal.CntPin`, `mainPin : OmFinal.MainPin`. (`OmFinal.GConvPin` is not proved here.)
-/

namespace OwnerOmFinalPins

open Finset

theorem gAll_one (q : ℕ) : OmFinal.gAll 1 q = 1 := by
  unfold OmFinal.gAll
  split_ifs with h
  · have hq : (2 : ℝ) < q := by exact_mod_cast h.2
    unfold OmegaSD.gfac
    have h1 : (1 : ℝ) - (q : ℝ)⁻¹ ≠ 0 := by
      have : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    simp only [Real.rpow_one, sub_self, zero_div, sub_zero, mul_one, one_div]
    exact inv_mul_cancel₀ h1
  · rfl

theorem gPin : OmFinal.GPin := by
  refine ⟨fun α => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, gAll_one, ?_, ?_⟩
  · simp [OmFinal.gAll]
  · simp [OmFinal.gAll]
  · simp [OmFinal.gAll]
  · have : ¬ Nat.Prime 4 := by decide
    simp [OmFinal.gAll, this]
  · have : Nat.Prime 3 := by decide
    simp [OmFinal.gAll, this]
  · have : Nat.Prime 5 := by decide
    simp [OmFinal.gAll, this]
  · unfold OmFinal.G
    simp [gAll_one]
  · intro q hq h2
    unfold OmFinal.gAll
    rw [if_pos ⟨hq, h2⟩]
    unfold OmegaSD.gfac
    simp

private theorem omega_vals :
    ArithmeticFunction.cardFactors 4 = 2 ∧ ArithmeticFunction.cardFactors 5 = 1 ∧
    ArithmeticFunction.cardFactors 7 = 1 ∧ ArithmeticFunction.cardFactors 9 = 2 ∧
    ArithmeticFunction.cardFactors 13 = 1 ∧ ArithmeticFunction.cardFactors 15 = 2 ∧
    ArithmeticFunction.cardFactors 19 = 1 ∧ ArithmeticFunction.cardFactors 21 = 2 ∧
    ArithmeticFunction.cardFactors 25 = 2 ∧ ArithmeticFunction.cardFactors 31 = 1 ∧
    ArithmeticFunction.cardFactors 33 = 2 ∧ ArithmeticFunction.cardFactors 39 = 2 ∧
    ArithmeticFunction.cardFactors 43 = 1 ∧ ArithmeticFunction.cardFactors 45 = 3 ∧
    ArithmeticFunction.cardFactors 49 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ArithmeticFunction.cardFactors_apply]

private theorem primes50 : (Icc 1 50).filter Nat.Prime =
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} := by decide

private theorem primes20 : (Icc 1 20).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19} := by decide

private theorem cnt_eq (k : ℕ) (x : ℝ) : OmFinal.cnt k x =
    (((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter
      (fun p : ℕ => ArithmeticFunction.cardFactors (p + 2) = k)).card := by
  unfold OmFinal.cnt
  rw [Finset.filter_filter]

theorem cntPin : OmFinal.CntPin := by
  obtain ⟨h4, h5, h7, h9, h13, h15, h19, h21, h25, h31, h33, h39, h43, h45, h49⟩ := omega_vals
  have f20 : ⌊(20 : ℝ)⌋₊ = 20 := Nat.floor_ofNat 20
  have f50 : ⌊(50 : ℝ)⌋₊ = 50 := Nat.floor_ofNat 50
  have f2 : ⌊(2 : ℝ)⌋₊ = 2 := Nat.floor_ofNat 2
  have f32 : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have p2 : (Icc 1 2).filter Nat.Prime = {2} := by decide
  have p1 : (Icc 1 1).filter Nat.Prime = ∅ := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cnt_eq, f20, primes20]
    simp only [Finset.filter_insert, Finset.filter_singleton, Nat.reduceAdd, h4, h5, h7, h9, h13, h15, h19, h21]
    decide
  · rw [cnt_eq, f20, primes20]
    simp only [Finset.filter_insert, Finset.filter_singleton, Nat.reduceAdd, h4, h5, h7, h9, h13, h15, h19, h21]
    decide
  · rw [cnt_eq, f20, primes20]
    simp only [Finset.filter_insert, Finset.filter_singleton, Nat.reduceAdd, h4, h5, h7, h9, h13, h15, h19, h21]
    decide
  · rw [cnt_eq, f50, primes50]
    simp only [Finset.filter_insert, Finset.filter_singleton, Nat.reduceAdd, h4, h5, h7, h9, h13, h15, h19, h21, h25,
      h31, h33, h39, h43, h45, h49]
    decide
  · rw [cnt_eq, f50, primes50]
    simp only [Finset.filter_insert, Finset.filter_singleton, Nat.reduceAdd, h4, h5, h7, h9, h13, h15, h19, h21, h25,
      h31, h33, h39, h43, h45, h49]
    decide
  · rw [cnt_eq, f50, primes50]
    simp only [Finset.filter_insert, Finset.filter_singleton, Nat.reduceAdd, h4, h5, h7, h9, h13, h15, h19, h21, h25,
      h31, h33, h39, h43, h45, h49]
    decide
  · rw [cnt_eq, f50, primes50]
    simp only [Finset.filter_insert, Finset.filter_singleton, Nat.reduceAdd, h4, h5, h7, h9, h13, h15, h19, h21, h25,
      h31, h33, h39, h43, h45, h49]
    decide
  · rw [cnt_eq, f2, p2]
    simp only [Finset.filter_singleton, Nat.reduceAdd, h4]
    decide
  · rw [cnt_eq, f32, p1]
    rfl

theorem mainPin : OmFinal.MainPin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k x
    unfold OmFinal.mainX OmFinal.shape
    ring
  · intro k x
    unfold OmFinal.mainPi OmFinal.mainX
    ring
  · intro x
    unfold OmFinal.shape
    simp
  · intro x
    unfold OmFinal.shape
    have h : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    simp only [h, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.factorial_one, Nat.cast_one, div_one]

end OwnerOmFinalPins
