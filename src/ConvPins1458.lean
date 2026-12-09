import SqEvalPlan
import OwnerSqPins

open SqEvalPlan Finset

namespace ConvPins1458

theorem fl5 : ⌊(5 : ℝ)⌋₊ = 5 := by exact_mod_cast Nat.floor_natCast (R := ℝ) 5
theorem fl3 : ⌊(3 : ℝ)⌋₊ = 3 := by exact_mod_cast Nat.floor_natCast (R := ℝ) 3

theorem pp35 : PP 3 5 = {5} := by
  unfold PP; rw [fl5]; decide

theorem oddP3 : oddP 3 = {3} := by
  unfold oddP
  rw [show Int.natAbs 3 = 3 from rfl, Nat.Prime.primeFactors Nat.prime_three]; decide

theorem oddP1 : oddP 1 = ∅ := by
  unfold oddP
  rw [show Int.natAbs 1 = 1 from rfl, Nat.primeFactors_one]; rfl

theorem qset35 : Qset 3 5 = {3, 5} := by
  unfold Qset; rw [pp35, oddP3]; decide

theorem pp13 : PP 1 3 = {3} := by
  unfold PP; rw [fl3]; decide

theorem qset13 : Qset 1 3 = {3} := by
  unfold Qset; rw [pp13, oddP1]; rfl

theorem atomW_pin : atomW 3 1 {3, 5} = -1 / 3 := by
  unfold atomW eps2 cw
  rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num

theorem UU13 : UU 1 3 = 5 / 9 := by
  unfold UU; rw [qset13, show ({3} : Finset ℕ).powerset = {∅, {3}} from by decide]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp [atomW, atomM, eps2, cw, ep]
  norm_num

theorem UU35 : UU 3 5 = 64 / 135 := by
  unfold UU; rw [qset35, show ({3, 5} : Finset ℕ).powerset = {∅, {3}, {5}, {3, 5}} from by decide]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  repeat rw [Finset.sum_insert (by decide)]
  simp [atomW, atomM, eps2, cw, ep, Finset.prod_insert]
  norm_num


theorem pf1 : Nat.primeFactors 1 = ∅ := Nat.primeFactors_one
theorem pf2 : Nat.primeFactors 2 = {2} := Nat.Prime.primeFactors Nat.prime_two
theorem pf3 : Nat.primeFactors 3 = {3} := Nat.Prime.primeFactors Nat.prime_three
theorem pf5 : Nat.primeFactors 5 = {5} := Nat.Prime.primeFactors Nat.prime_five
theorem pf7 : Nat.primeFactors 7 = {7} := Nat.Prime.primeFactors (by norm_num)
theorem pf4 : Nat.primeFactors 4 = {2} := by
  rw [show (4:ℕ) = 2^2 by rfl, Nat.primeFactors_pow 2 (by decide), pf2]
theorem pf8 : Nat.primeFactors 8 = {2} := by
  rw [show (8:ℕ) = 2^3 by rfl, Nat.primeFactors_pow 2 (by decide), pf2]
theorem pf9 : Nat.primeFactors 9 = {3} := by
  rw [show (9:ℕ) = 3^2 by rfl, Nat.primeFactors_pow 3 (by decide), pf3]
theorem pf6 : Nat.primeFactors 6 = {2,3} := by
  rw [show (6:ℕ) = 2*3 by rfl, Nat.primeFactors_mul (by decide) (by decide), pf2, pf3]; rfl
theorem pf10 : Nat.primeFactors 10 = {2,5} := by
  rw [show (10:ℕ) = 2*5 by rfl, Nat.primeFactors_mul (by decide) (by decide), pf2, pf5]; rfl
theorem pf15 : Nat.primeFactors 15 = {3,5} := by
  rw [show (15:ℕ) = 3*5 by rfl, Nat.primeFactors_mul (by decide) (by decide), pf3, pf5]; rfl

theorem qset22 : Qset 2 2 = ∅ := by
  unfold Qset PP oddP
  rw [show ⌊(2:ℝ)⌋₊ = 2 by norm_num, show Int.natAbs 2 = 2 by rfl, pf2]
  decide

theorem hw_pin : hw 3 5 15 = 4/3 := by
  unfold hw; rw [pf15]
  have : ({3,5}:Finset ℕ).filter (fun p:ℕ => (p:ℝ) ≤ 5 ∧ ¬p ∣ 2 * Int.natAbs 3) = {5} := by
    ext p; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, -, h⟩ <;> revert h <;> norm_num
    · rintro rfl; norm_num
  rw [this]; norm_num

theorem all_pins : AtomPins := by
  classical
  rcases OwnerSqPins.valPin with ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,_⟩
  have bb2 : BB 2 = 2 := by
    unfold BB
    rw [show ⌊(2:ℝ)⌋₊ = 2 by norm_num, show Icc 1 2 = ({1,2}:Finset ℕ) by decide]
    norm_num [b1,b2]
  have bb5 : BB 5 = 4 := by
    unfold BB
    rw [fl5, show Icc 1 5 = ({1,2,3,4,5}:Finset ℕ) by decide]
    norm_num [b1,b2,b3,b4,b5]
  have g3510 : g 3 5 10 = 4/3 := by
    norm_num [g, b10, hw, pf10, Finset.filter_insert, Finset.filter_singleton]
  have g255 : g 2 5 5 = 4/3 := by
    norm_num [g, b5, hw, pf5, Finset.filter_singleton]
  have gg13 : GG 1 3 10 = 4 := by
    unfold GG
    rw [show ⌊(10:ℝ)⌋₊ = 10 by norm_num,
      show Icc 1 10 = ({1,2,3,4,5,6,7,8,9,10}:Finset ℕ) by decide]
    norm_num [g, hw, b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,
      pf1,pf2,pf3,pf4,pf5,pf6,pf7,pf8,pf9,pf10,
      Finset.filter_insert, Finset.filter_singleton]
  have gg23 : GG 2 3 10 = 4 := by
    unfold GG
    rw [show ⌊(10:ℝ)⌋₊ = 10 by norm_num,
      show Icc 1 10 = ({1,2,3,4,5,6,7,8,9,10}:Finset ℕ) by decide]
    norm_num [g, hw, b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,
      pf1,pf2,pf3,pf4,pf5,pf6,pf7,pf8,pf9,pf10,
      Finset.filter_insert, Finset.filter_singleton]
  refine ⟨rfl,rfl,?_,?_,qset35,qset22,?_,atomW_pin,bb2,bb5,hw_pin,g3510,?_,g255,?_,gg13,gg23,UU13,UU35⟩
  all_goals norm_num [eps2, atomM, ep, g]

end ConvPins1458
