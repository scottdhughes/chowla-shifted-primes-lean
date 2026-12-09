import Mathlib
import OmegaSDDefs
import OmegaSDPlan

namespace OmegaSDPf_Value

open Finset OmegaSD OmegaSDPlan Filter Topology

/-! ### The local factor at an odd prime: a recurrence, no Cauchy product -/

theorem sum_split (H z : ℂ) (d : ℕ → ℂ) (j : ℕ) :
    ∑ i ∈ range (j + 1), (if i = 0 then 1 else H) * z ^ i * d (j - i) =
      H * ∑ i ∈ range (j + 1), z ^ i * d (j - i) + (1 - H) * d j := by
  rw [sum_range_succ', sum_range_succ']
  have h : ∑ i ∈ range j, (if i + 1 = 0 then 1 else H) * z ^ (i + 1) * d (j - (i + 1)) =
      H * ∑ i ∈ range j, z ^ (i + 1) * d (j - (i + 1)) := by
    rw [mul_sum]; refine sum_congr rfl ?_; intro i _; simp only [Nat.succ_ne_zero, ite_false]; ring
  rw [h]; simp only [ite_true, pow_zero, Nat.sub_zero]; ring

theorem sum_succ (z : ℂ) (d : ℕ → ℂ) (j : ℕ) :
    ∑ i ∈ range (j + 1 + 1), z ^ i * d (j + 1 - i) =
      z * ∑ i ∈ range (j + 1), z ^ i * d (j - i) + d (j + 1) := by
  rw [sum_range_succ', mul_sum]
  have h : ∀ i ∈ range (j + 1), z ^ (i + 1) * d (j + 1 - (i + 1)) = z * (z ^ i * d (j - i)) := by
    intro i _; rw [Nat.add_sub_add_right, pow_succ]; ring
  rw [sum_congr rfl h]; simp

theorem recurrence (H z : ℂ) (d b : ℕ → ℂ)
    (hb : ∀ j, b j = ∑ i ∈ range (j + 1), (if i = 0 then 1 else H) * z ^ i * d (j - i)) (j : ℕ) :
    b (j + 1) = z * b j + d (j + 1) + (H - 1) * z * d j := by
  rw [hb (j + 1), hb j, sum_split, sum_split, sum_succ]; ring

/-- From the recurrence: `L (1 - z u) = D (1 + (H - 1) z u)` where `L = ∑ b_j u^j`, `D = ∑ d_j u^j`. -/
theorem local_odd (z u D H : ℂ) (d b : ℕ → ℂ)
    (hb : ∀ j, b j = ∑ i ∈ range (j + 1), (if i = 0 then 1 else H) * z ^ i * d (j - i))
    (hd0 : d 0 = 1) (hD : HasSum (fun j => d j * u ^ j) D)
    (hs : Summable (fun j => b j * u ^ j)) :
    (∑' j, b j * u ^ j) * (1 - z * u) = D * (1 + (H - 1) * z * u) := by
  set L := ∑' j, b j * u ^ j with hLdef
  have hL : HasSum (fun j => b j * u ^ j) L := hs.hasSum
  have hb0 : b 0 = 1 := by rw [hb 0]; simp [hd0]
  have h1 : HasSum (fun j => b (j + 1) * u ^ (j + 1)) (L - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr hL
    simpa [hb0] using this
  have h2 : HasSum (fun j => d (j + 1) * u ^ (j + 1)) (D - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr hD
    simpa [hd0] using this
  have h3 : HasSum (fun j => z * u * (b j * u ^ j) + d (j + 1) * u ^ (j + 1) +
      (H - 1) * z * u * (d j * u ^ j)) (z * u * L + (D - 1) + (H - 1) * z * u * D) :=
    ((hL.mul_left _).add h2).add (hD.mul_left _)
  have hfun : (fun j => b (j + 1) * u ^ (j + 1)) = (fun j => z * u * (b j * u ^ j) +
      d (j + 1) * u ^ (j + 1) + (H - 1) * z * u * (d j * u ^ j)) := by
    funext j; rw [recurrence H z d b hb j]; ring
  rw [hfun] at h1
  have h4 := h1.unique h3
  linear_combination h4


/-! ### The summand `f(m) = b_{w,α}(m)/m` -/

/-- Generic: a majorant with bounded weighted partial sums gives summability of `‖b m / m‖`. -/
theorem summable_div (b : ℕ → ℂ) (B : ℕ → ℝ) (σ0 M : ℝ) (hσ : σ0 ≤ 1)
    (hBb : ∀ m, ‖b m‖ ≤ B m) (hBs : ∀ n : ℕ, ∑ m ∈ Icc 1 n, B m * (m : ℝ) ^ (-σ0) ≤ M) :
    Summable (fun m => ‖b m / (m : ℂ)‖) ∧ ∑' m, ‖b m / (m : ℂ)‖ ≤ M := by
  have hterm : ∀ m : ℕ, 1 ≤ m → ‖b m / (m : ℂ)‖ ≤ B m * (m : ℝ) ^ (-σ0) := by
    intro m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < m := by linarith
    rw [norm_div, Complex.norm_natCast]
    have h1 : ‖b m‖ / (m : ℝ) ≤ B m / m := div_le_div_of_nonneg_right (hBb m) hmpos.le
    have h2 : B m / (m : ℝ) ≤ B m * (m : ℝ) ^ (-σ0) := by
      have hB0 : 0 ≤ B m := le_trans (norm_nonneg _) (hBb m)
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm' (by linarith)) hB0
    linarith
  have hpart : ∀ n : ℕ, ∑ i ∈ range n, ‖b i / (i : ℂ)‖ ≤ M := by
    intro n
    have hsub : range n ⊆ insert 0 (Icc 1 n) := by
      intro i hi
      rw [mem_range] at hi
      rw [mem_insert, mem_Icc]
      omega
    have h0 : (0 : ℕ) ∉ Icc 1 n := by simp
    calc ∑ i ∈ range n, ‖b i / (i : ℂ)‖ ≤ ∑ i ∈ insert 0 (Icc 1 n), ‖b i / (i : ℂ)‖ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ = ∑ i ∈ Icc 1 n, ‖b i / (i : ℂ)‖ := by rw [sum_insert h0]; simp
      _ ≤ ∑ i ∈ Icc 1 n, B i * (i : ℝ) ^ (-σ0) := by
          apply sum_le_sum; intro i hi; exact hterm i (mem_Icc.mp hi).1
      _ ≤ M := hBs n
  exact ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) hpart,
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart⟩

/-- `d_{-α}(p^0) = 1`. -/
theorem dzPP_zero' (z : ℂ) : dzPP z 0 = 1 := by simp [dzPP]

/-- The real local factor at a prime `p`. -/
noncomputable def Lr (w α : ℝ) (p : ℕ) : ℝ :=
  if p = 2 then (1 / 2 : ℝ) ^ α
  else (1 - 1 / (p : ℝ)) ^ α * (1 + (if (p : ℝ) ≤ w then α / ((p : ℝ) * ((p : ℝ) - 2)) else 0)) /
    (1 - α / (p : ℝ))

theorem local_two (hB : BinomDz) (hL : BwzLocal) (w α : ℝ) :
    ∑' e : ℕ, bwz w (α : ℂ) (2 ^ e) / (((2 ^ e : ℕ) : ℕ) : ℂ) = ((Lr w α 2 : ℝ) : ℂ) := by
  have h := hB α (1 / 2) (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]; norm_num)
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12] at h
  rw [Lr, if_pos rfl]
  refine (HasSum.tsum_eq ?_)
  convert h using 1
  funext e
  rw [hL.2.2.1 w (α : ℂ) e]
  push_cast
  rw [div_eq_mul_inv, one_div, inv_pow]

theorem local_odd' (hB : BinomDz) (hL : BwzLocal) (w α : ℝ) (hα0 : 0 ≤ α) (hα3 : α < 3)
    (q : ℕ) (hq : q.Prime) (hq2 : 2 < q)
    (hs : Summable (fun e : ℕ => bwz w (α : ℂ) (q ^ e) / (((q ^ e : ℕ) : ℕ) : ℂ))) :
    ∑' e : ℕ, bwz w (α : ℂ) (q ^ e) / (((q ^ e : ℕ) : ℕ) : ℂ) = ((Lr w α q : ℝ) : ℂ) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq2
  have hqpos : (0 : ℝ) < q := by linarith
  set u : ℂ := ((1 / (q : ℝ) : ℝ) : ℂ) with hu
  set D0 : ℝ := (1 - 1 / (q : ℝ)) ^ α with hD0
  set H : ℂ := if (q : ℝ) ≤ w then ((q : ℂ) - 1) / ((q : ℂ) - 2) else 1 with hH
  have hfun : (fun e : ℕ => bwz w (α : ℂ) (q ^ e) / (((q ^ e : ℕ) : ℕ) : ℂ)) =
      (fun e : ℕ => bwz w (α : ℂ) (q ^ e) * u ^ e) := by
    funext e; rw [hu]; push_cast; rw [div_eq_mul_inv, one_div, inv_pow]
  have hD : HasSum (fun j => dzPP (-(α : ℂ)) j * u ^ j) (D0 : ℂ) := by
    have habs : |1 / (q : ℝ)| < 1 := by
      rw [abs_of_pos (by positivity)]; rw [div_lt_one hqpos]; linarith
    exact hB α (1 / q) habs
  have hrel := local_odd (α : ℂ) u (D0 : ℂ) H (dzPP (-(α : ℂ))) (fun j => bwz w (α : ℂ) (q ^ j))
    (fun j => hL.2.2.2 w (α : ℂ) q j hq hq2) (dzPP_zero' _) hD (by rw [← hfun]; exact hs)
  rw [hfun]
  have hne : (1 : ℂ) - (α : ℂ) * u ≠ 0 := by
    have hreal : (1 : ℝ) - α * (1 / (q : ℝ)) ≠ 0 := by
      have : α * (1 / (q : ℝ)) < 1 := by rw [mul_one_div, div_lt_one hqpos]; linarith
      linarith
    have : (1 : ℂ) - (α : ℂ) * u = ((1 - α * (1 / (q : ℝ)) : ℝ) : ℂ) := by rw [hu]; push_cast; ring
    rw [this]; exact_mod_cast hreal
  rw [← eq_div_iff hne] at hrel
  rw [hrel, Lr, if_neg (by omega), ← hD0]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hq2' : (q : ℂ) - 2 ≠ 0 := by
    intro h0
    have : (q : ℝ) = 2 := (by exact_mod_cast (sub_eq_zero.mp h0))
    linarith
  have hqa : (q : ℂ) - (α : ℂ) ≠ 0 := by
    have : (q : ℝ) - α ≠ 0 := ne_of_gt (by linarith)
    exact_mod_cast this
  by_cases hw : (q : ℝ) ≤ w
  · rw [hH, if_pos hw, if_pos hw, hu]
    push_cast
    field_simp
    ring
  · rw [hH, if_neg hw, if_neg hw, hu]
    push_cast
    field_simp
    ring


/-! ### The finite product identity (no infinite product) -/

theorem primesBelow_split (w : ℝ) (hw : 3 ≤ w) (N : ℕ) (hN : ⌊w⌋₊ < N) (g : ℕ → ℝ) :
    ∏ p ∈ N.primesBelow, g p =
      g 2 * (∏ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p), g p) *
        ∏ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊), g p := by
  have hm : 3 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  rw [← prod_filter_mul_prod_filter_not N.primesBelow (fun p => p ≤ ⌊w⌋₊)]
  congr 1
  have hset : N.primesBelow.filter (fun p => p ≤ ⌊w⌋₊) =
      insert 2 ((Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)) := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow, mem_insert, mem_Icc]
    constructor
    · rintro ⟨⟨_, hp⟩, hpw⟩
      by_cases h : p = 2
      · left; exact h
      · right; have := hp.two_le; exact ⟨⟨by omega, hpw⟩, hp, by omega⟩
    · rintro (rfl | ⟨⟨_, hpw⟩, hp, _⟩)
      · exact ⟨⟨by omega, Nat.prime_two⟩, by omega⟩
      · exact ⟨⟨by omega, hp⟩, hpw⟩
  rw [hset, prod_insert (by simp)]

theorem gfac_eq (α : ℝ) (q : ℕ) (hq : 2 < q) :
    (1 - 1 / ((q : ℝ) - 1) ^ 2) *
      ((1 - 1 / (q : ℝ)) ^ α * (1 + α / ((q : ℝ) * ((q : ℝ) - 2))) / (1 - α / (q : ℝ))) =
      gfac α q := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : (q : ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  have h0 : (q : ℝ) ≠ 0 := ne_of_gt (by linarith)
  rw [gfac]
  set D := (1 - 1 / (q : ℝ)) ^ α
  have key : (1 - 1 / ((q : ℝ) - 1) ^ 2) * (1 + α / ((q : ℝ) * ((q : ℝ) - 2))) =
      1 - (1 - α) / ((q : ℝ) - 1) ^ 2 := by field_simp; ring
  rw [div_eq_inv_mul, ← key]; ring

theorem prod_identity (w α : ℝ) (hw : 3 ≤ w) (N : ℕ) (hN : ⌊w⌋₊ < N) :
    PiW w * ∏ p ∈ N.primesBelow, Lr w α p =
      Gw w α * ∏ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊),
        ((1 - 1 / (p : ℝ)) ^ α / (1 - α / (p : ℝ))) := by
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hm : 3 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  rw [primesBelow_split w hw N hN]
  have hB : ∏ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊), Lr w α p =
      ∏ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊),
        ((1 - 1 / (p : ℝ)) ^ α / (1 - α / (p : ℝ))) := by
    apply prod_congr rfl
    intro p hp
    rw [mem_filter] at hp
    have hp2 : p ≠ 2 := by omega
    have hpw : ¬ (p : ℝ) ≤ w := fun h => hp.2 ((Nat.le_floor_iff hw0).mpr h)
    rw [Lr, if_neg hp2, if_neg hpw, add_zero, mul_one]
  have hA : ∏ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      ((1 - 1 / ((p : ℝ) - 1) ^ 2) * Lr w α p) =
      ∏ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p), gfac α p := by
    apply prod_congr rfl
    intro p hp
    rw [mem_filter, mem_Icc] at hp
    have hp2 : p ≠ 2 := by omega
    have hpw : (p : ℝ) ≤ w := (Nat.le_floor_iff hw0).mp hp.1.2
    rw [Lr, if_neg hp2, if_pos hpw]
    exact gfac_eq α p hp.2.2
  have h2 : (2 : ℝ) * Lr w α 2 = (2 : ℝ) ^ (1 - α) := by
    rw [Lr, if_pos rfl, Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one,
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
    ring
  rw [hB, PiW, Gw, ← h2, ← hA, prod_mul_distrib]
  ring

/-! ### The tail over `w < q < N`, uniformly in `N` -/

theorem log_bound (α x : ℝ) (hα0 : 0 ≤ α) (hα3 : α < 3) (hx0 : 0 < x) (hx : x ≤ 1 / 4) :
    |α * Real.log (1 - x) - Real.log (1 - α * x)| ≤ 40 * x ^ 2 := by
  have hx1 : |x| < 1 := by rw [abs_of_pos hx0]; linarith
  have hax0 : 0 ≤ α * x := mul_nonneg hα0 hx0.le
  have hax : α * x ≤ 3 / 4 := by nlinarith
  have hax1 : |α * x| < 1 := by rw [abs_of_nonneg hax0]; linarith
  have e1 := Real.abs_log_sub_add_sum_range_le hx1 1
  have e2 := Real.abs_log_sub_add_sum_range_le hax1 1
  simp only [range_one, sum_singleton, pow_one, zero_add, Nat.cast_zero, div_one] at e1 e2
  rw [abs_of_pos hx0] at e1
  rw [abs_of_nonneg hax0] at e2
  have b1 : x ^ 2 / (1 - x) ≤ 4 / 3 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
  have hα2 : α ^ 2 ≤ 9 := by nlinarith
  have b2 : (α * x) ^ 2 / (1 - α * x) ≤ 36 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h9 : (α * x) ^ 2 ≤ 9 * x ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hα2 (sq_nonneg x)
    nlinarith [mul_le_mul_of_nonneg_left hax (sq_nonneg x)]
  have hsplit : α * Real.log (1 - x) - Real.log (1 - α * x) =
      α * (x + Real.log (1 - x)) - (α * x + Real.log (1 - α * x)) := by ring
  rw [hsplit]
  calc |α * (x + Real.log (1 - x)) - (α * x + Real.log (1 - α * x))|
      ≤ |α * (x + Real.log (1 - x))| + |α * x + Real.log (1 - α * x)| := abs_sub _ _
    _ = α * |x + Real.log (1 - x)| + |α * x + Real.log (1 - α * x)| := by
        rw [abs_mul, abs_of_nonneg hα0]
    _ ≤ 3 * (4 / 3 * x ^ 2) + 36 * x ^ 2 := by
        apply add_le_add
        · exact mul_le_mul hα3.le (e1.trans b1) (abs_nonneg _) (by norm_num)
        · exact e2.trans b2
    _ = 40 * x ^ 2 := by ring

theorem tail_bound (w α : ℝ) (hw : 3 ≤ w) (hα0 : 0 ≤ α) (hα3 : α < 3) (N : ℕ) :
    ∃ s : ℝ, ∏ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊),
        ((1 - 1 / (p : ℝ)) ^ α / (1 - α / (p : ℝ))) = Real.exp s ∧
      |s| ≤ 80 / w ∧ |s| ≤ 20 := by
  have hm3 : 3 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have hp4 : ∀ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊), (4 : ℝ) ≤ p := by
    intro p hp
    rw [mem_filter] at hp
    have : 4 ≤ p := by omega
    exact_mod_cast this
  refine ⟨∑ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊),
    (α * Real.log (1 - 1 / (p : ℝ)) - Real.log (1 - α / (p : ℝ))), ?_, ?_⟩
  · rw [Real.exp_sum]
    apply prod_congr rfl
    intro p hp
    have h4 := hp4 p hp
    have h1 : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have h2 : 0 < 1 - α / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [Real.exp_sub, Real.exp_log h2, Real.rpow_def_of_pos h1, mul_comm]
  · have hterm : ∀ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊),
        |α * Real.log (1 - 1 / (p : ℝ)) - Real.log (1 - α / (p : ℝ))| ≤ 40 * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      have h4 := hp4 p hp
      have hx0 : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      have hx : 1 / (p : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have := log_bound α (1 / (p : ℝ)) hα0 hα3 hx0 hx
      rw [mul_one_div, one_div_pow, one_div ((p : ℝ) ^ 2)] at this
      exact this
    have hsub : N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊) ⊆ Ioo ⌊w⌋₊ N := by
      intro p hp
      rw [mem_filter, Nat.mem_primesBelow] at hp
      rw [mem_Ioo]; omega
    have hsum : ∑ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊), ((p : ℝ) ^ 2)⁻¹ ≤
        2 / ((⌊w⌋₊ : ℝ) + 1) :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_Ioo_inv_sq_le _ _)
    have habs : |∑ p ∈ N.primesBelow.filter (fun p => ¬ p ≤ ⌊w⌋₊),
        (α * Real.log (1 - 1 / (p : ℝ)) - Real.log (1 - α / (p : ℝ)))| ≤
        40 * (2 / ((⌊w⌋₊ : ℝ) + 1)) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum hterm).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    have hwfl : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
    have hm3' : (3 : ℝ) ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast hm3
    refine ⟨habs.trans ?_, habs.trans ?_⟩
    · rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith

/-! ### Elementary bounds -/

theorem abs_exp_sub_one_le' (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_or_gt 0 t with ht | ht
  · have hge : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    rw [abs_of_nonneg ht, abs_of_nonneg hge]
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
    nlinarith
  · have hle : Real.exp t - 1 ≤ 0 := by
      have := Real.exp_le_one_iff.mpr ht.le; linarith
    rw [abs_of_neg ht, abs_of_nonpos hle]
    have h1 := Real.add_one_le_exp t
    have h2 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    nlinarith

theorem PiW_bounds (w : ℝ) : 0 ≤ PiW w ∧ PiW w ≤ 2 := by
  have hfac : ∀ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      0 ≤ (1 - 1 / ((p : ℝ) - 1) ^ 2) ∧ (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 := by
    intro p hp
    rw [mem_filter] at hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.2
    have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hpos : 0 < ((p : ℝ) - 1) ^ 2 := by linarith
    constructor
    · rw [sub_nonneg, div_le_one hpos]; linarith
    · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
  rw [PiW]
  have h1 := prod_nonneg (fun p hp => (hfac p hp).1)
  have h2 := prod_le_one₀ (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2)
  constructor <;> linarith

theorem gamma_lower (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 ≤ α → α ≤ R → c ≤ Real.Gamma (1 + α) := by
  have hcont : ContinuousOn (fun α : ℝ => Real.Gamma (1 + α)) (Set.Icc 0 R) := by
    intro α hα
    apply ContinuousAt.continuousWithinAt
    have hd : DifferentiableAt ℝ Real.Gamma (1 + α) := by
      apply Real.differentiableAt_Gamma
      intro m h
      have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := hα.1
      linarith
    exact ContinuousAt.comp (f := fun x : ℝ => 1 + x) hd.continuousAt (by fun_prop)
  obtain ⟨α0, hα0, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_refl _, hR⟩⟩ hcont
  refine ⟨Real.Gamma (1 + α0), Real.Gamma_pos_of_pos (by linarith [hα0.1]), ?_⟩
  intro α h0 h1
  exact isMinOn_iff.mp hmin α ⟨h0, h1⟩


/-! ### Assembly -/

/-- REQUIRED INTERMEDIATE (v) of the draft plan, from `BinomDz`, `BwzLocal`, `ArithMaj`. -/
theorem main_of (hB : OmegaSDPlan.BinomDz) (hL : OmegaSDPlan.BwzLocal)
    (hM : OmegaSDPlan.ArithMaj) : OmegaSDPlan.Value := by
  intro R hR0 hR3
  obtain ⟨σ0, M, B, hσ0, hBs, hBb⟩ := hM R hR0 hR3
  obtain ⟨cΓ, hcΓ0, hcΓ⟩ := gamma_lower R hR0.le
  have hM0 : 0 ≤ M := by have := hBs 0; simpa using this
  refine ⟨2 * 80 * Real.exp 20 * M / cΓ, ?_⟩
  intro w hw
  refine ⟨PiW_bounds w, ?_⟩
  intro α hα0 hαR
  have hα3 : α < 3 := lt_of_le_of_lt hαR hR3
  have hw0 : 0 < w := by linarith
  have hnormα : ‖(α : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0]; exact hαR
  obtain ⟨hsum, htsum⟩ := summable_div (bwz w (α : ℂ)) B σ0 M hσ0.le
    (hBb w hw (α : ℂ) hnormα) hBs
  set f : ℕ → ℂ := fun m => bwz w (α : ℂ) m / (m : ℂ) with hf
  have hf1 : f 1 = 1 := by simp [hf, hL.1 w (α : ℂ)]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [hf]
    rw [hL.2.1 w (α : ℂ) m n hmn]
    push_cast
    rw [mul_div_mul_comm]
  have hf0 : f 0 = 0 := by simp [hf]
  have hE := EulerProduct.eulerProduct hf1 hmul hsum hf0
  have hloc : ∀ p : ℕ, p.Prime → ∑' e : ℕ, f (p ^ e) = ((Lr w α p : ℝ) : ℂ) := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2; exact local_two hB hL w α
    · have hp2' : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      apply local_odd' hB hL w α hα0 hα3 p hp hp2'
      exact (hsum.comp_injective (Nat.pow_right_injective hp.two_le)).of_norm
  have hP : ∀ n : ℕ, ∏ p ∈ n.primesBelow, ∑' e : ℕ, f (p ^ e) =
      ((∏ p ∈ n.primesBelow, Lr w α p : ℝ) : ℂ) := by
    intro n
    push_cast
    apply prod_congr rfl
    intro p hp
    exact hloc p (Nat.mem_primesBelow.mp hp).2
  have hbound : ∀ N : ℕ, ⌊w⌋₊ < N →
      ‖((PiW w : ℝ) : ℂ) * ∏ p ∈ N.primesBelow, ∑' e : ℕ, f (p ^ e) - ((Gw w α : ℝ) : ℂ)‖ ≤
        (2 * (80 / w) * Real.exp 20) * ‖∏ p ∈ N.primesBelow, ∑' e : ℕ, f (p ^ e)‖ := by
    intro N hN
    obtain ⟨s, hs, hs1, hs2⟩ := tail_bound w α hw hα0 hα3 N
    have hid := prod_identity w α hw N hN
    rw [hs] at hid
    rw [hP N]
    set PN := ∏ p ∈ N.primesBelow, Lr w α p with hPN
    have hGw : Gw w α = PiW w * PN * Real.exp (-s) := by
      rw [hid, mul_assoc, ← Real.exp_add]; simp
    have hdiff : ((PiW w : ℝ) : ℂ) * (PN : ℂ) - ((Gw w α : ℝ) : ℂ) =
        ((PiW w * PN * (1 - Real.exp (-s)) : ℝ) : ℂ) := by
      rw [hGw]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul]
    have hPi := PiW_bounds w
    have he : |1 - Real.exp (-s)| ≤ (80 / w) * Real.exp 20 := by
      have h1 := abs_exp_sub_one_le' (-s)
      rw [abs_sub_comm, abs_neg] at h1
      refine h1.trans ?_
      exact mul_le_mul hs1 (Real.exp_le_exp.mpr hs2) (Real.exp_pos _).le (by positivity)
    rw [abs_of_nonneg hPi.1]
    calc PiW w * |PN| * |1 - Real.exp (-s)| ≤ 2 * |PN| * ((80 / w) * Real.exp 20) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hPi.2 (abs_nonneg _)) he
            (abs_nonneg _) (by positivity)
      _ = 2 * (80 / w) * Real.exp 20 * |PN| := by ring
  have hlim : ‖((PiW w : ℝ) : ℂ) * F1 (bwz w (α : ℂ)) - ((Gw w α : ℝ) : ℂ)‖ ≤
      (2 * (80 / w) * Real.exp 20) * ‖F1 (bwz w (α : ℂ))‖ := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul hE).sub tendsto_const_nhds).norm
      (hE.norm.const_mul _)
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    exact ⟨⌊w⌋₊ + 1, fun N hN => hbound N (by omega)⟩
  have hF1M : ‖F1 (bwz w (α : ℂ))‖ ≤ M := (norm_tsum_le_tsum_norm hsum).trans htsum
  have hg : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hgc : cΓ ≤ Real.Gamma (1 + α) := hcΓ α hα0 hαR
  have hGam : Complex.Gamma (1 + (α : ℂ)) = ((Real.Gamma (1 + α) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + (α : ℂ) = ((1 + α : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  have hgne : ((Real.Gamma (1 + α) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hrw : ((PiW w : ℝ) : ℂ) * Gfun w (α : ℂ) - ((Gw w α / Real.Gamma (1 + α) : ℝ) : ℂ) =
      (((PiW w : ℝ) : ℂ) * F1 (bwz w (α : ℂ)) - ((Gw w α : ℝ) : ℂ)) *
        (((Real.Gamma (1 + α) : ℝ) : ℂ))⁻¹ := by
    rw [Gfun, hGam]; push_cast; field_simp
  rw [hrw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  have hnum : ‖((PiW w : ℝ) : ℂ) * F1 (bwz w (α : ℂ)) - ((Gw w α : ℝ) : ℂ)‖ ≤
      2 * (80 / w) * Real.exp 20 * M :=
    hlim.trans (mul_le_mul_of_nonneg_left hF1M (by positivity))
  calc ‖((PiW w : ℝ) : ℂ) * F1 (bwz w (α : ℂ)) - ((Gw w α : ℝ) : ℂ)‖ * (Real.Gamma (1 + α))⁻¹
      ≤ (2 * (80 / w) * Real.exp 20 * M) * cΓ⁻¹ := by
        apply mul_le_mul hnum (inv_anti₀ hcΓ0 hgc) (by positivity) (by positivity)
    _ = 2 * 80 * Real.exp 20 * M / cΓ / w := by field_simp

end OmegaSDPf_Value
