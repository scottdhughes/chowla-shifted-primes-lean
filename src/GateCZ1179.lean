import ParPlan

namespace GateCZ1179
open Finset

noncomputable def primes (y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊y⌋₊).filter Nat.Prime

noncomputable def reciprocalSum (y : ℝ) : ℝ :=
  ∑ p ∈ primes y, (1 : ℝ) / p

theorem majorant_identity (a : Real) (hb : a - 1 ≠ 0) :
    a / (a - 1) - 1 = 1 / a + (1 / (a - 1) - 1 / a) := by
  field_simp
  ring
theorem tail_identity (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 2 N, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / n)) + 1 / N = 1 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have he : (n : ℝ) + 1 - 1 = n := by ring
    rw [he]
    linarith

theorem tail_nonneg (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ (1 : ℝ) / ((n : ℝ) - 1) - 1 / n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem prime_tail_le_one {y : ℝ} (hy : 2 ≤ y) :
    (∑ p ∈ primes y, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p)) ≤ 1 := by
  have hsub : primes y ⊆ Icc 2 ⌊y⌋₊ := by
    intro p hp
    obtain ⟨hpI, hprime⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hprime.two_le, (mem_Icc.mp hpI).2⟩
  have hs : (∑ p ∈ primes y, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p)) ≤
      ∑ n ∈ Icc 2 ⌊y⌋₊, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / n) := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    exact tail_nonneg p (mem_Icc.mp hp).1
  have hN : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have ht := tail_identity ⌊y⌋₊ hN
  have hpos : 0 ≤ (1 : ℝ) / ⌊y⌋₊ := by positivity
  linarith

theorem cZ_pos (y : ℝ) : 0 < Rough.cZ y := by
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  exact div_pos (by linarith) (by linarith)

theorem log_cZ_le {y : ℝ} (hy : 2 ≤ y) :
    Real.log (Rough.cZ y) ≤ reciprocalSum y + 1 := by
  have hpos (p : ℕ) (hp : p ∈ primes y) : 0 < (p : ℝ) / ((p : ℝ) - 1) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    exact div_pos (by linarith) (by linarith)
  change Real.log (∏ p ∈ primes y, (p : ℝ) / ((p : ℝ) - 1)) ≤ _
  rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
  calc
    _ ≤ ∑ p ∈ primes y, ((1 : ℝ) / p + (1 / ((p : ℝ) - 1) - 1 / p)) := by
      apply sum_le_sum
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have hb : (p : ℝ) - 1 ≠ 0 := by linarith
      simpa only [majorant_identity _ hb] using Real.log_le_sub_one_of_pos (hpos p hp)
    _ = reciprocalSum y + ∑ p ∈ primes y, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) := by
      rw [sum_add_distrib]
      rfl
    _ ≤ reciprocalSum y + 1 := by linarith [prime_tail_le_one hy]

theorem CZLog (hRecip : ParPlan.MertensRecip) : ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 2 ≤ w →
    Rough.cZ w ≤ C * Real.log w := by
  obtain ⟨A, hA⟩ := hRecip
  refine ⟨Real.exp (A + 1), Real.exp_pos _, ?_⟩
  intro w hw
  have hlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hb : Real.log (Rough.cZ w) ≤ (A + 1) + Real.log (Real.log w) := by
    have h1 := log_cZ_le hw
    have h2 := hA w hw
    change reciprocalSum w ≤ _ at h2
    linarith
  have he := Real.exp_le_exp.mpr hb
  rwa [Real.exp_log (cZ_pos w), Real.exp_add, Real.exp_log hlog] at he

theorem main (hRecip : ParPlan.MertensRecip) : ParPlan.CZLog := by
  obtain ⟨C, _, hC⟩ := CZLog hRecip
  exact ⟨C, hC⟩

end GateCZ1179
