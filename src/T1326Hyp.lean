import TitchPlan

/-! unit, node n21: a proof of `TitchPlan.Hyperbola` (the hyperbola identity with real cutoffs).
The core `hyp_nat` is a statement about natural numbers: with `n = ⌊UV⌋`, `u = ⌊U⌋`, `v = ⌊V⌋`, every
pair `a, b ≥ 1` with `a ≤ u`, `b ≤ v` has `ab ≤ n`, and every pair with `ab ≤ n` has `a ≤ u` or `b ≤ v`;
then all four sums are written over `a ∈ [1, n + u + v]` with weights, and compared weight by weight. -/

namespace T1326Hyp

open Finset Titch

theorem hyp_nat (f : ℕ → ℂ) (n u v : ℕ)
    (h1 : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a ≤ u → b ≤ v → a * b ≤ n)
    (h2 : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a * b ≤ n → a ≤ u ∨ b ≤ v) :
    ∑ N ∈ Icc 1 n, (∑ d ∈ N.divisors, f d) =
      ∑ a ∈ Icc 1 u, f a * ((n / a : ℕ) : ℂ) +
        ∑ b ∈ Icc 1 v, (∑ a ∈ Icc 1 (n / b), f a) -
          (∑ a ∈ Icc 1 u, f a) * (v : ℂ) := by
  set m := n + u + v with hm
  have T0 : ∑ N ∈ Icc 1 n, (∑ d ∈ N.divisors, f d) = ∑ a ∈ Icc 1 m, f a * ((n / a : ℕ) : ℂ) := by
    let F : ArithmeticFunction ℂ := ⟨fun k => if k = 0 then 0 else f k, if_pos rfl⟩
    have hIcc : ∀ t : ℕ, Icc 1 t = Ioc 0 t := fun t => by
      ext x; simp only [mem_Icc, mem_Ioc]; omega
    have e1 : ∀ N ∈ Icc 1 n, (∑ d ∈ N.divisors, f d) =
        (F * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) N := by
      intro N _
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      refine sum_congr rfl fun d hd => ?_
      have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      simp [F, this]
    rw [sum_congr rfl e1, hIcc n, ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, ← hIcc n]
    have e2 : ∑ a ∈ Icc 1 n, F a * ((n / a : ℕ) : ℂ) = ∑ a ∈ Icc 1 n, f a * ((n / a : ℕ) : ℂ) := by
      refine sum_congr rfl fun a ha => ?_
      have : a ≠ 0 := by have := (mem_Icc.mp ha).1; omega
      simp [F, this]
    rw [e2]
    apply sum_subset (Icc_subset_Icc le_rfl (by omega))
    intro a ha hna
    have : n < a := by simp only [mem_Icc] at ha hna; omega
    simp [Nat.div_eq_of_lt this]
  have T1 : ∑ a ∈ Icc 1 u, f a * ((n / a : ℕ) : ℂ) =
      ∑ a ∈ Icc 1 m, f a * (if a ≤ u then ((n / a : ℕ) : ℂ) else 0) := by
    rw [← sum_subset (Icc_subset_Icc le_rfl (by omega : u ≤ m))]
    · refine sum_congr rfl fun a ha => ?_
      rw [if_pos (mem_Icc.mp ha).2]
    · intro a ha hna
      have : ¬ a ≤ u := by simp only [mem_Icc] at ha hna; omega
      rw [if_neg this, mul_zero]
  have T3 : (∑ a ∈ Icc 1 u, f a) * (v : ℂ) =
      ∑ a ∈ Icc 1 m, f a * (if a ≤ u then (v : ℂ) else 0) := by
    rw [sum_mul, ← sum_subset (Icc_subset_Icc le_rfl (by omega : u ≤ m))]
    · refine sum_congr rfl fun a ha => ?_
      rw [if_pos (mem_Icc.mp ha).2]
    · intro a ha hna
      have : ¬ a ≤ u := by simp only [mem_Icc] at ha hna; omega
      rw [if_neg this, mul_zero]
  have T2 : ∑ b ∈ Icc 1 v, (∑ a ∈ Icc 1 (n / b), f a) =
      ∑ a ∈ Icc 1 m, f a * ∑ b ∈ Icc 1 v, (if a * b ≤ n then (1 : ℂ) else 0) := by
    have e : ∀ b ∈ Icc 1 v, (∑ a ∈ Icc 1 (n / b), f a) =
        ∑ a ∈ Icc 1 m, (if a * b ≤ n then f a else 0) := by
      intro b hb
      have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨ha1, ha⟩
        have hab : a * b ≤ n := (Nat.le_div_iff_mul_le hb1).mp ha
        refine ⟨⟨ha1, ?_⟩, hab⟩
        have : a ≤ n := le_trans (Nat.le_mul_of_pos_right a hb1) hab
        omega
      · rintro ⟨⟨ha1, _⟩, hab⟩
        exact ⟨ha1, (Nat.le_div_iff_mul_le hb1).mpr hab⟩
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [T0, T1, T2, T3, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
  by_cases hau : a ≤ u
  · have hc : ∑ b ∈ Icc 1 v, (if a * b ≤ n then (1 : ℂ) else 0) = v := by
      rw [sum_congr rfl (fun b hb => if_pos (h1 a b ha1 (mem_Icc.mp hb).1 hau (mem_Icc.mp hb).2))]
      simp
    rw [hc, if_pos hau, if_pos hau]; ring
  · have hcount : ∑ b ∈ Icc 1 v, (if a * b ≤ n then (1 : ℂ) else 0) = ((n / a : ℕ) : ℂ) := by
      rw [← sum_filter]
      have hfilt : (Icc 1 v).filter (fun b => a * b ≤ n) = Icc 1 (n / a) := by
        ext b
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨hb1, _⟩, hab⟩
          refine ⟨hb1, (Nat.le_div_iff_mul_le ha1).mpr ?_⟩
          rw [mul_comm]; exact hab
        · rintro ⟨hb1, hb⟩
          have hab : a * b ≤ n := by
            have := (Nat.le_div_iff_mul_le ha1).mp hb
            rw [mul_comm]; exact this
          refine ⟨⟨hb1, ?_⟩, hab⟩
          rcases h2 a b ha1 hb1 hab with h | h
          · exact absurd h hau
          · exact h
      rw [hfilt]; simp
    rw [hcount, if_neg hau, if_neg hau]; ring

theorem hyperbola : TitchPlan.Hyperbola := by
  intro f U V hU hV
  have hY0 : 0 ≤ U * V := by positivity
  have hfl : ∀ a : ℕ, ⌊U * V / (a : ℝ)⌋₊ = ⌊U * V⌋₊ / a := fun a => Nat.floor_div_natCast (U * V) a
  simp only [hfl]
  apply hyp_nat f ⌊U * V⌋₊ ⌊U⌋₊ ⌊V⌋₊
  · intro a b _ _ hau hbv
    have haU : (a : ℝ) ≤ U := (Nat.le_floor_iff hU.le).mp hau
    have hbV : (b : ℝ) ≤ V := (Nat.le_floor_iff hV.le).mp hbv
    apply Nat.le_floor
    push_cast
    exact mul_le_mul haU hbV (Nat.cast_nonneg _) hU.le
  · intro a b _ _ hab
    by_contra hcon
    push_neg at hcon
    obtain ⟨hau, hbv⟩ := hcon
    have haU : U < (a : ℝ) := (Nat.floor_lt hU.le).mp hau
    have hbV : V < (b : ℝ) := (Nat.floor_lt hV.le).mp hbv
    have h1 : U * V < ((a * b : ℕ) : ℝ) := by
      push_cast
      exact mul_lt_mul'' haU hbV hU.le hV.le
    have h2 : ((a * b : ℕ) : ℝ) ≤ U * V := (Nat.le_floor_iff hY0).mp hab
    linarith

end T1326Hyp
