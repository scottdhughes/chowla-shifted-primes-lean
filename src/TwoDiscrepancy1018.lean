import TwoRoots1018
import Remainder1018

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
namespace SieveProbe1018

theorem residue_set_error (Y1 Y2 d : ℕ) (hd : 0 < d) (T : Finset (ZMod d)) :
    |(((Finset.Ioc Y1 Y2).filter (fun n : ℕ => (n : ZMod d) ∈ T)).card : ℝ) -
      (T.card : ℝ) * ((Y2 - Y1 : ℕ) : ℝ) / d| ≤ T.card := by
  classical
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let A := Finset.Ioc Y1 Y2
  have hcount : ((A.filter (fun n : ℕ => (n : ZMod d) ∈ T)).card : ℝ) =
      ∑ r ∈ T, ((A.filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) := by
    have hh := Finset.sum_fiberwise_of_maps_to'
      (s := A.filter (fun n : ℕ => (n : ZMod d) ∈ T)) (t := T)
      (g := fun n : ℕ => (n : ZMod d))
      (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ : ZMod d => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro r hr
    apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
    ext n
    simp only [Finset.mem_filter]
    aesop
  have herr : ∀ r ∈ T,
      |((A.filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) -
        ((Y2 - Y1 : ℕ) : ℝ) / d| ≤ 1 := by
    intro r hr
    simpa only [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] using
      residue_error Y1 Y2 d r.val hd
  change |((A.filter _).card : ℝ) - _| ≤ _
  rw [hcount]
  have heq : (∑ r ∈ T, ((A.filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ)) -
      (T.card : ℝ) * ((Y2 - Y1 : ℕ) : ℝ) / d =
      ∑ r ∈ T, (((A.filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) -
        ((Y2 - Y1 : ℕ) : ℝ) / d) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum herr).trans_eq (by simp)

theorem two_affine_error (Y1 Y2 d a1 a2 : ℕ) (b1 b2 : ℤ) (hd : Squarefree d)
    (hs : ∀ p ∈ d.primeFactors,
      ¬ (p : ℤ) ∣ (a1 : ℤ) * a2 * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1)) :
    |(((Finset.Ioc Y1 Y2).filter (fun n : ℕ =>
        (d : ℤ) ∣ ((a1 : ℤ) * n + b1) * ((a2 : ℤ) * n + b2))).card : ℝ) -
      localDensity 2 d * ((Y2 - Y1 : ℕ) : ℝ)| ≤ (2 : ℝ) ^ ω d := by
  classical
  letI : NeZero d := ⟨hd.ne_zero⟩
  let T : Finset (ZMod d) := Finset.univ.filter (fun r => twoPoly a1 a2 b1 b2 r = 0)
  have hcard : T.card = 2 ^ ω d := by
    change T.card = 2 ^ d.primeFactors.card
    have hh := root_card_product d.primeFactors a1 a2 b1 b2
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hs p hp⟩)
    rw [Nat.prod_primeFactors_of_squarefree hd] at hh
    simpa only [RootType, Nat.card_eq_fintype_card, Fintype.card_subtype,
      T] using hh
  have hmem : ∀ n : ℕ, (n : ZMod d) ∈ T ↔
      (d : ℤ) ∣ ((a1 : ℤ) * n + b1) * ((a2 : ℤ) * n + b2) := by
    intro n
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  have hh := residue_set_error Y1 Y2 d (Nat.pos_of_ne_zero hd.ne_zero) T
  rw [hcard] at hh
  simp only [hmem, Nat.cast_pow, Nat.cast_ofNat] at hh
  rw [density_value 2 d hd.ne_zero]
  simpa only [div_mul_eq_mul_div, Nat.cast_ofNat] using hh

end SieveProbe1018
