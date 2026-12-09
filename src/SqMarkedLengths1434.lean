import SqMarkedParity1434

namespace SqMarked1434
open Finset Classical Filter
open scoped Topology
set_option maxHeartbeats 1000000

lemma linear_bound (θ b : ℝ) (hθ : θ < 1) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, L^θ ≤ b*L := by
  have ht0 := tendsto_rpow_neg_atTop (y := 1-θ) (by linarith : 0 < 1-θ)
  have ht : Tendsto (fun L : ℝ => L^(θ-1)) atTop (𝓝 0) := by
    convert ht0 using 1 <;> congr 1 <;> ring
  filter_upwards [ht.eventually (gt_mem_nhds hb),eventually_gt_atTop (0 : ℝ)] with L h hL
  have hid : L^θ = L^(θ-1)*L := by
    calc L^θ = L^((θ-1)+1) := by congr 1;ring
      _ = _ := by rw [Real.rpow_add hL,Real.rpow_one]
  rw [hid]
  nlinarith

lemma large_lengths (κ θ : ℝ) (ν : ℤ) (hκ : 0 < κ) (hθ : θ < 1) :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ 1 ≤ Real.log x ∧
      Real.log (Real.log x) ≤ Real.log x^(1/2 : ℝ) ∧
      4*((ν.natAbs : ℝ)+1) ≤ x^(1/2 : ℝ) ∧
      8*Real.exp (Real.log x^θ)*x^(1/6 : ℝ) ≤ x^(1/2 : ℝ) ∧
      max (2*(ν.natAbs : ℝ)) 4 < Real.exp (Real.log x^κ) := by
  have hroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually
    (eventually_ge_atTop (4*((ν.natAbs : ℝ)+1)))
  have hprime := (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop)).eventually
    (eventually_gt_atTop (max (2*(ν.natAbs : ℝ)) 4))
  have hθsmall := Real.tendsto_log_atTop.eventually (linear_bound θ (1/6) hθ (by norm_num))
  have hL := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (6*Real.log 8)))
  have hlog := Real.tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).bound (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hroot,hprime,hθsmall,hL,hlog,eventually_gt_atTop (1 : ℝ)] with x hroot hprime hθsmall hL hlog hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := (le_max_left _ _).trans hL
  have hL0 : 0 < Real.log x := by linarith
  refine ⟨hx,hL1,?_,hroot,?_,hprime⟩
  · simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL1),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _),one_mul] using hlog
  · have he : Real.log 8 + Real.log x^θ + Real.log x/6 ≤ Real.log x/2 := by
      have := (le_max_right _ _).trans hL
      linarith
    have hExp := Real.exp_le_exp.mpr he
    have h6 : Real.exp (Real.log x/6) = x^(1/6 : ℝ) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    have h2 : Real.exp (Real.log x/2) = x^(1/2 : ℝ) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    simpa only [Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 8),h6,h2] using hExp

lemma endpoint_lengths (x y θ : ℝ) (ν : ℤ) (a : ℕ) (hx : 0 < x) (ha : 0 < a)
    (hy : x^(1/2 : ℝ)/2 ≤ y)
    (hν : 4*((ν.natAbs : ℝ)+1) ≤ x^(1/2 : ℝ))
    (hsize : 8*Real.exp (Real.log x^θ)*x^(1/6 : ℝ) ≤ x^(1/2 : ℝ))
    (haSize : (a : ℝ) ≤ Real.exp (Real.log x^θ)) :
    0 ≤ (⌊y⌋₊ : ℤ)+ν ∧
      x^(1/6 : ℝ) ≤ ((((⌊y⌋₊ : ℕ) : ℤ)+ν).toNat : ℝ)/(a*d ν : ℕ) ∧
      ((((⌊y⌋₊ : ℕ) : ℤ)+ν).toNat : ℝ) + ((((⌊2*y⌋₊ : ℕ) : ℤ)+ν).toNat : ℝ) ≤ 4*y := by
  have hya : 2*((ν.natAbs : ℝ)+1) ≤ y := by linarith
  have hy0 : 0 < y := by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith
  have hνabs : (ν.natAbs : ℝ) = |(ν : ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs ν)
  have hνlo : -(ν.natAbs : ℝ) ≤ (ν : ℝ) := by rw [hνabs]; exact neg_abs_le _
  have hνhi : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by rw [hνabs]; exact le_abs_self _
  have hfloor : y-1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
  have hlo0 : 0 ≤ (⌊y⌋₊ : ℤ)+ν := by
    have hr : (0 : ℝ) < (⌊y⌋₊ : ℝ)+(ν : ℝ) := by linarith
    have hz : (0 : ℤ) < (⌊y⌋₊ : ℤ)+ν := by exact_mod_cast hr
    omega
  have hhi0 : 0 ≤ (⌊2*y⌋₊ : ℤ)+ν := by
    have hm : ⌊y⌋₊ ≤ ⌊2*y⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hloCast : ((((⌊y⌋₊ : ℕ) : ℤ)+ν).toNat : ℝ) = (⌊y⌋₊ : ℝ)+(ν : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hlo0
  have hhiCast : ((((⌊2*y⌋₊ : ℕ) : ℤ)+ν).toNat : ℝ) = (⌊2*y⌋₊ : ℝ)+(ν : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hhi0
  refine ⟨hlo0,?_,?_⟩
  · have hden : (0 : ℝ) < (a*d ν : ℕ) := by exact_mod_cast Nat.mul_pos ha (d_pos ν)
    rw [le_div_iff₀ hden,hloCast]
    have hd2 : (d ν : ℝ) ≤ 2 := by exact_mod_cast d_le_two ν
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hE0 := Real.exp_nonneg (Real.log x^θ)
    have hprod : (a : ℝ)*(d ν : ℝ) ≤ 2*Real.exp (Real.log x^θ) := by nlinarith
    have hx6 : 0 ≤ x^(1/6 : ℝ) := Real.rpow_nonneg hx.le _
    have := mul_le_mul_of_nonneg_left hprod hx6
    push_cast
    nlinarith
  · rw [hloCast,hhiCast]
    have hfl1 := Nat.floor_le hy0.le
    have hfl2 := Nat.floor_le (by linarith : 0 ≤ 2*y)
    linarith

end SqMarked1434
