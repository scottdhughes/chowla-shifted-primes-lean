import SqEvalPlan

/-!
# Proof of `SqEvalPlan.Weights` (route step (4) of SqEval)

For every integer `ν` (including `0`) and every real `w`, with `Q = Qset ν w`:

* `∑_{a<2} ∑_{S ⊆ Q} |atomW ν a S| / √(atomM a S) ≤ 2^(1 + #oddP ν) * e^2`;
* `∑_{a<2} ∑_{S ⊆ Q} |atomW ν a S| (1 + log (atomM a S)) / atomM a S ≤ 2^(2 + #oddP ν) * e^2`.

Proof outline.
1. Termwise, `|atomW ν a S| / √(atomM a S) ≤ ∏_{p ∈ S} x p` with
 `x p = |cw ν p| / √(p ^ ep p)` (`|eps2| ≤ 1 ≤ √(2^a)`, and the square root of a
 finite product of nonnegative reals is the product of the square roots).
2. `∑_{S ⊆ Q} ∏_{p ∈ S} x p = ∏_{p ∈ Q} (1 + x p)` (`Finset.prod_one_add`).
3. `Q = oddP ν ∪ PP ν w` (disjoint). On `oddP ν`, `cw = -1`, so `1 + x p ≤ 2`.
 On `PP ν w`, `1 + x p ≤ exp (x p)` and `x p ≤ 1 / ((p - 2) √p)`.
4. Every `p ∈ PP ν w` is odd and `≥ 3`, so `p = 2j+3` with `j < ⌊w⌋₊`, and
 `1/((2j+1)√(2j+3)) ≤ 2/√(2j+1) - 2/√(2j+3)` telescopes to a sum `≤ 2`.
5. The second sum: `(1 + log m)/m ≤ 2/√m` for real `m ≥ 1`, so it is at most twice
 the first.
-/

namespace SqWeights1460

open Finset SqEvalPlan

/-- The square root of a finite product of nonnegative reals. -/
theorem sqrt_prod (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ S, 0 ≤ f p) :
    Real.sqrt (∏ p ∈ S, f p) = ∏ p ∈ S, Real.sqrt (f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [prod_insert hq, prod_insert hq,
      Real.sqrt_mul (hf q (mem_insert_self q S)),
      ih (fun p hp => hf p (mem_insert_of_mem hp))]

theorem ep_ne_zero (p : ℕ) : ep p ≠ 0 := by
  unfold ep
  split_ifs <;> norm_num

theorem eps2_abs_le (ν : ℤ) (a : ℕ) : |eps2 ν a| ≤ 1 := by
  unfold eps2
  split_ifs <;> norm_num

/-- Every element of `Qset ν w` is prime. -/
theorem prime_of_mem_Qset {ν : ℤ} {w : ℝ} {p : ℕ} (hp : p ∈ Qset ν w) : p.Prime := by
  unfold Qset at hp
  rcases mem_union.1 hp with h | h
  · unfold oddP at h
    exact Nat.prime_of_mem_primeFactors (mem_filter.1 h).1
  · unfold PP at h
    exact (mem_filter.1 h).2.1

theorem disjoint_oddP_PP (ν : ℤ) (w : ℝ) : Disjoint (oddP ν) (PP ν w) := by
  rw [disjoint_left]
  intro p h1 h2
  unfold oddP at h1
  unfold PP at h2
  have hd : p ∣ ν.natAbs := Nat.dvd_of_mem_primeFactors (mem_filter.1 h1).1
  exact (mem_filter.1 h2).2.2 (dvd_mul_of_dvd_right hd 2)

theorem atomM_pos (a : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < atomM a S := by
  unfold atomM
  exact Nat.mul_pos (by positivity) (prod_pos fun p hp => pow_pos (hS p hp).pos _)

/-- Step 1: the termwise bound. -/
theorem term_le (ν : ℤ) (a : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    |atomW ν a S| / Real.sqrt (atomM a S : ℝ) ≤
      ∏ p ∈ S, |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p) := by
  have hM : (atomM a S : ℝ) = (2 : ℝ) ^ a * ∏ p ∈ S, (p : ℝ) ^ ep p := by
    unfold atomM
    push_cast
    ring
  have hpos : ∀ p ∈ S, 0 < (p : ℝ) ^ ep p := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
    positivity
  have h2a : (0 : ℝ) ≤ (2 : ℝ) ^ a := by positivity
  rw [hM, Real.sqrt_mul h2a, sqrt_prod S _ (fun p hp => (hpos p hp).le), prod_div_distrib]
  unfold atomW
  rw [abs_mul, abs_prod]
  have h2 : 1 ≤ Real.sqrt ((2 : ℝ) ^ a) := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
  have hP : 0 < ∏ p ∈ S, Real.sqrt ((p : ℝ) ^ ep p) :=
    prod_pos (fun p hp => Real.sqrt_pos.2 (hpos p hp))
  have hA : 0 ≤ ∏ p ∈ S, |cw ν p| := prod_nonneg (fun p _ => abs_nonneg _)
  have he := eps2_abs_le ν a
  have he0 : 0 ≤ |eps2 ν a| := abs_nonneg _
  rw [div_le_div_iff₀ (by positivity) hP]
  nlinarith [mul_nonneg (mul_nonneg hA hP.le) (sub_nonneg.2 h2),
    mul_nonneg (mul_nonneg hA hP.le) (sub_nonneg.2 he)]

/-- Step 3, the primes of `ν`: each factor is at most `2`. -/
theorem odd_part (ν : ℤ) :
    ∏ p ∈ oddP ν, (1 + |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p)) ≤ 2 ^ (oddP ν).card := by
  calc ∏ p ∈ oddP ν, (1 + |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p))
      ≤ ∏ _p ∈ oddP ν, (2 : ℝ) := by
        apply prod_le_prod₀
        · intro p _
          positivity
        · intro p hp
          have hmem := (mem_filter.1 hp).1
          have hd : p ∣ ν.natAbs := Nat.dvd_of_mem_primeFactors hmem
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
          have hcw : cw ν p = -1 := by
            unfold cw
            rw [ite_eq_left hd]
          rw [hcw, abs_neg, abs_one]
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
          have hs : 1 ≤ Real.sqrt ((p : ℝ) ^ ep p) := Real.one_le_sqrt.2 (one_le_pow₀ hp1)
          have : 1 / Real.sqrt ((p : ℝ) ^ ep p) ≤ 1 := by
            rw [div_le_one (by linarith)]
            exact hs
          linarith
    _ = 2 ^ (oddP ν).card := prod_const 2

/-- The facts used about an element of `PP ν w`. -/
theorem mem_PP_facts {ν : ℤ} {w : ℝ} {p : ℕ} (hp : p ∈ PP ν w) :
    3 ≤ p ∧ p % 2 = 1 ∧ p ≤ ⌊w⌋₊ ∧ ¬ p ∣ ν.natAbs := by
  unfold PP at hp
  obtain ⟨hI, hpr, hnd⟩ := mem_filter.1 hp
  have hle : p ≤ ⌊w⌋₊ := (mem_Icc.1 hI).2
  have hne2 : p ≠ 2 := by
    rintro rfl
    exact hnd (dvd_mul_right 2 _)
  have h2 := hpr.two_le
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hpr.odd_of_ne_two hne2)
  refine ⟨by omega, hodd, hle, fun h => hnd (dvd_mul_of_dvd_right h 2)⟩

/-- The comparison function on the odd numbers `≥ 3`. -/
noncomputable def F (p : ℕ) : ℝ := 1 / (((p : ℝ) - 2) * Real.sqrt (p : ℝ))

/-- The telescoping function. -/
noncomputable def T (j : ℕ) : ℝ := 2 / Real.sqrt (2 * (j : ℝ) + 1)

theorem x_le_F {ν : ℤ} {w : ℝ} {p : ℕ} (hp : p ∈ PP ν w) :
    |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p) ≤ F p := by
  obtain ⟨h3, -, -, hnd⟩ := mem_PP_facts hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hcw : cw ν p = 1 / ((p : ℝ) - 2) := by
    unfold cw
    rw [ite_eq_right hnd]
  have hq : 0 < (p : ℝ) - 2 := by linarith
  rw [hcw, abs_of_pos (div_pos one_pos hq)]
  unfold F
  rw [← div_div]
  apply div_le_div_of_nonneg_left (div_pos one_pos hq).le
  · exact Real.sqrt_pos.2 (by linarith)
  · exact Real.sqrt_le_sqrt (le_self_pow₀ (by linarith) (ep_ne_zero p))

/-- The telescoping inequality `1/((2j+1)√(2j+3)) ≤ 2/√(2j+1) - 2/√(2j+3)`. -/
theorem F_le_T (j : ℕ) : F (2 * j + 3) ≤ T j - T (j + 1) := by
  unfold F T
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e3 : 2 * ((j : ℝ) + 1) + 1 = 2 * (j : ℝ) + 3 := by ring
  rw [e3]
  have ha2 : Real.sqrt (2 * (j : ℝ) + 1) ^ 2 = 2 * (j : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hb2 : Real.sqrt (2 * (j : ℝ) + 3) ^ 2 = 2 * (j : ℝ) + 3 := Real.sq_sqrt (by positivity)
  have ha1 : 1 ≤ Real.sqrt (2 * (j : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
  have hb0 : 0 < Real.sqrt (2 * (j : ℝ) + 3) := Real.sqrt_pos.2 (by positivity)
  set a := Real.sqrt (2 * (j : ℝ) + 1) with ha_def
  set b := Real.sqrt (2 * (j : ℝ) + 3) with hb_def
  have ha0 : 0 < a := by linarith
  -- 2a^2 + 1 ≤ 2ab, from (2ab)^2 - (2a^2+1)^2 = 4a^2 - 1 > 0
  have hsq : (2 * a ^ 2 + 1) ^ 2 ≤ (2 * a * b) ^ 2 := by
    have : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
    rw [this, hb2, ha2]
    nlinarith
  have hkey : 2 * a ^ 2 + 1 ≤ 2 * a * b :=
    (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
  have e1 : 2 * (j : ℝ) + 3 - 2 = a ^ 2 := by rw [ha2]; ring
  rw [e1, div_sub_div _ _ (ne_of_gt ha0) (ne_of_gt hb0),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha0.le hb0.le) (sub_nonneg.2 hkey)]

/-- Step 4: the sum over `PP ν w` is at most `2`. -/
theorem PP_sum_le (ν : ℤ) (w : ℝ) :
    ∑ p ∈ PP ν w, |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p) ≤ 2 := by
  have hsub : PP ν w ⊆ (range ⌊w⌋₊).image (fun j => 2 * j + 3) := by
    intro p hp
    obtain ⟨h3, hodd, hle, -⟩ := mem_PP_facts hp
    rw [mem_image]
    exact ⟨(p - 3) / 2, mem_range.2 (by omega), by omega⟩
  have hinj : Set.InjOn (fun j : ℕ => 2 * j + 3) ↑(range ⌊w⌋₊) := by
    intro x _ y _ h
    simp only at h
    omega
  have hF : ∀ j : ℕ, 0 ≤ F (2 * j + 3) := by
    intro j
    unfold F
    push_cast
    have : 2 * (j : ℝ) + 3 - 2 = 2 * (j : ℝ) + 1 := by ring
    rw [this]
    positivity
  calc ∑ p ∈ PP ν w, |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p)
      ≤ ∑ p ∈ PP ν w, F p := sum_le_sum (fun p hp => x_le_F hp)
    _ ≤ ∑ p ∈ (range ⌊w⌋₊).image (fun j => 2 * j + 3), F p := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro i hi _
        obtain ⟨j, -, rfl⟩ := mem_image.1 hi
        exact hF j
    _ = ∑ j ∈ range ⌊w⌋₊, F (2 * j + 3) := sum_image hinj
    _ ≤ ∑ j ∈ range ⌊w⌋₊, (T j - T (j + 1)) := sum_le_sum (fun j _ => F_le_T j)
    _ = T 0 - T ⌊w⌋₊ := sum_range_sub' T _
    _ ≤ 2 := by
        have hT0 : T 0 = 2 := by
          unfold T
          simp
        have hTN : 0 ≤ T ⌊w⌋₊ := by
          unfold T
          positivity
        linarith

/-- Step 3, the primes of `PP ν w`: the product is at most `e^2`. -/
theorem PP_part (ν : ℤ) (w : ℝ) :
    ∏ p ∈ PP ν w, (1 + |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p)) ≤ Real.exp 2 := by
  calc ∏ p ∈ PP ν w, (1 + |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p))
      ≤ ∏ p ∈ PP ν w, Real.exp (|cw ν p| / Real.sqrt ((p : ℝ) ^ ep p)) := by
        apply prod_le_prod₀
        · intro p _
          positivity
        · intro p _
          rw [add_comm]
          exact Real.add_one_le_exp _
    _ = Real.exp (∑ p ∈ PP ν w, |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p)) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp 2 := Real.exp_le_exp.2 (PP_sum_le ν w)

/-- Step 3: the whole product over `Qset ν w`. -/
theorem prod_bound (ν : ℤ) (w : ℝ) :
    ∏ p ∈ Qset ν w, (1 + |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p)) ≤
      2 ^ (oddP ν).card * Real.exp 2 := by
  unfold Qset
  rw [prod_union (disjoint_oddP_PP ν w)]
  apply mul_le_mul (odd_part ν) (PP_part ν w)
  · exact prod_nonneg (fun p _ => by positivity)
  · positivity

/-- The first bound of `SqEvalPlan.Weights`. -/
theorem first_bound (ν : ℤ) (w : ℝ) :
    (∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
        |atomW ν a S| / Real.sqrt (atomM a S : ℝ)) ≤
      2 ^ (1 + (oddP ν).card) * Real.exp 2 := by
  have hS : ∀ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
      |atomW ν a S| / Real.sqrt (atomM a S : ℝ) ≤ 2 ^ (oddP ν).card * Real.exp 2 := by
    intro a _
    calc ∑ S ∈ (Qset ν w).powerset, |atomW ν a S| / Real.sqrt (atomM a S : ℝ)
        ≤ ∑ S ∈ (Qset ν w).powerset, ∏ p ∈ S, |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p) := by
          apply sum_le_sum
          intro S hS
          exact term_le ν a S (fun p hp => prime_of_mem_Qset (mem_powerset.1 hS hp))
      _ = ∏ p ∈ Qset ν w, (1 + |cw ν p| / Real.sqrt ((p : ℝ) ^ ep p)) :=
          (prod_one_add _).symm
      _ ≤ 2 ^ (oddP ν).card * Real.exp 2 := prod_bound ν w
  calc (∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
        |atomW ν a S| / Real.sqrt (atomM a S : ℝ))
      ≤ ∑ _a ∈ range 2, (2 ^ (oddP ν).card * Real.exp 2) := sum_le_sum hS
    _ = 2 ^ (1 + (oddP ν).card) * Real.exp 2 := by
        rw [sum_const, card_range, nsmul_eq_mul, pow_add]
        push_cast
        ring

/-- Step 5: `(1 + log m) / m ≤ 2 / √m` for real `m ≥ 1`. -/
theorem log_div_le (m : ℝ) (hm : 1 ≤ m) : (1 + Real.log m) / m ≤ 2 / Real.sqrt m := by
  have hm0 : 0 < m := by linarith
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hss : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
  have hlog : Real.log m ≤ 2 * (Real.sqrt m - 1) := by
    have h1 := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hm0.le] at h1
    linarith
  rw [div_le_div_iff₀ hm0 hs]
  nlinarith [mul_le_mul_of_nonneg_right hlog hs.le]

/-- The second bound of `SqEvalPlan.Weights`. -/
theorem second_bound (ν : ℤ) (w : ℝ) :
    (∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
        |atomW ν a S| * (1 + Real.log (atomM a S : ℝ)) / (atomM a S : ℝ)) ≤
      2 ^ (2 + (oddP ν).card) * Real.exp 2 := by
  calc (∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
        |atomW ν a S| * (1 + Real.log (atomM a S : ℝ)) / (atomM a S : ℝ))
      ≤ ∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
          2 * (|atomW ν a S| / Real.sqrt (atomM a S : ℝ)) := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro S hS
        have hm : (1 : ℝ) ≤ (atomM a S : ℝ) := by
          have := atomM_pos a S (fun p hp => prime_of_mem_Qset (mem_powerset.1 hS hp))
          exact_mod_cast this
        rw [mul_div_assoc]
        calc |atomW ν a S| * ((1 + Real.log (atomM a S : ℝ)) / (atomM a S : ℝ))
            ≤ |atomW ν a S| * (2 / Real.sqrt (atomM a S : ℝ)) :=
              mul_le_mul_of_nonneg_left (log_div_le _ hm) (abs_nonneg _)
          _ = 2 * (|atomW ν a S| / Real.sqrt (atomM a S : ℝ)) := by ring
    _ = 2 * (∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
          |atomW ν a S| / Real.sqrt (atomM a S : ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl (fun a _ => ?_)
        rw [mul_sum]
    _ ≤ 2 * (2 ^ (1 + (oddP ν).card) * Real.exp 2) :=
        mul_le_mul_of_nonneg_left (first_bound ν w) (by norm_num)
    _ = 2 ^ (2 + (oddP ν).card) * Real.exp 2 := by ring

/-- `SqEvalPlan.Weights`: route step (4), for every integer `ν` and every real `w`. -/
theorem weights : SqEvalPlan.Weights := fun ν w => ⟨first_bound ν w, second_bound ν w⟩

end SqWeights1460
