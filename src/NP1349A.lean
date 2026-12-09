import DkPlan

/-!
# unit, part A: character partial sums (no stage definitions used)

* `per_shift`, `per_bound`: a `p`-periodic `f : ℕ → ℂ` with `‖f‖ ≤ 1` and period sum `0` has all partial sums
 (from any start) of norm at most `p`.
* `char_psum`: a nonprincipal Dirichlet character mod `e` has `‖∑_{1 ≤ n ≤ L} χ(n)‖ ≤ e`.
* `moeb_cop`: `1[(n, H) = 1] = ∑_{d ∣ H, d ∣ n} μ(d)` for `H ≠ 0`.
* `masked_psum`: `‖∑_{1 ≤ n ≤ M, (n,H)=1} χ(n)‖ ≤ H e` for `χ` nonprincipal mod `e`, `H ≠ 0`.
-/

open Finset

namespace NP1349

theorem per_shift (f : ℕ → ℂ) (p : ℕ) (hper : ∀ n, f (n + p) = f n) :
    ∀ c : ℕ, ∑ k ∈ range p, f (c + k) = ∑ k ∈ range p, f k := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simp
    · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have e1 : ∑ k ∈ range (p' + 1), f (c + 1 + k) =
          ∑ k ∈ range p', f (c + 1 + k) + f (c + 1 + p') := sum_range_succ _ _
      have e2 : ∑ k ∈ range (p' + 1), f (c + k) =
          ∑ k ∈ range p', f (c + (k + 1)) + f (c + 0) := sum_range_succ' (fun k => f (c + k)) p'
      have h1 : f (c + 1 + p') = f (c + 0) := by
        rw [add_zero, show c + 1 + p' = c + (p' + 1) by ring, hper]
      rw [e1, e2, h1]
      congr 1
      apply sum_congr rfl
      intro k _
      congr 1
      ring

theorem per_bound (f : ℕ → ℂ) (p : ℕ) (hp : 0 < p) (hper : ∀ n, f (n + p) = f n)
    (hsum : ∑ k ∈ range p, f k = 0) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∀ M c : ℕ, ‖∑ k ∈ range M, f (c + k)‖ ≤ p := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro c
    by_cases hM : M ≤ p
    · calc ‖∑ k ∈ range M, f (c + k)‖ ≤ ∑ k ∈ range M, ‖f (c + k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ range M, (1 : ℝ) := sum_le_sum (fun k _ => hf _)
        _ = M := by simp
        _ ≤ p := by exact_mod_cast hM
    · obtain ⟨M', rfl⟩ : ∃ M', M = p + M' := ⟨M - p, by omega⟩
      rw [sum_range_add, per_shift f p hper c, hsum, zero_add]
      have := ih M' (by omega) (c + p)
      simpa [add_assoc] using this

theorem sum_range_zmod (e : ℕ) [NeZero e] (g : ZMod e → ℂ) :
    ∑ i ∈ range e, g (i : ZMod e) = ∑ a : ZMod e, g a := by
  refine sum_nbij (fun i : ℕ => (i : ZMod e)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have := congrArg ZMod.val hab
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro a _
    exact ⟨a.val, by simp [ZMod.val_lt], ZMod.natCast_zmod_val a⟩

theorem char_psum (e : ℕ) [NeZero e] (χ : DirichletCharacter ℂ e) (hχ : χ ≠ 1) (L : ℕ) :
    ‖∑ n ∈ Icc 1 L, χ (n : ZMod e)‖ ≤ e := by
  have h1 : ∑ n ∈ Icc 1 L, χ (n : ZMod e) = ∑ k ∈ range L, χ ((1 + k : ℕ) : ZMod e) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp
  rw [h1]
  refine per_bound (fun n => χ (n : ZMod e)) e (Nat.pos_of_ne_zero (NeZero.ne e)) ?_ ?_ ?_ L 1
  · intro n
    simp [Nat.cast_add]
  · rw [sum_range_zmod e (fun a => χ a)]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  · intro n
    exact DirichletCharacter.norm_le_one χ _

theorem moeb_cop (n H : ℕ) (hH : H ≠ 0) :
    (if Nat.Coprime n H then (1 : ℂ) else 0) =
      ∑ d ∈ H.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
  rw [← sum_filter]
  have hfil : H.divisors.filter (· ∣ n) = (Nat.gcd n H).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdH, _⟩, hdn⟩
      exact ⟨⟨hdn, hdH⟩, (Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hH)).ne'⟩
    · rintro ⟨⟨hdn, hdH⟩, _⟩
      exact ⟨⟨hdH, hH⟩, hdn⟩
  rw [hfil]
  have key : ∀ m : ℕ, ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
      if m = 1 then 1 else 0 := by
    intro m
    have := congrArg (fun F : ArithmeticFunction ℂ => F m)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.one_apply] at this
    exact this
  rw [key]

theorem sum_dvd_reindex (d M : ℕ) (hd : 0 < d) (g : ℕ → ℂ) :
    ∑ n ∈ Icc 1 M, (if d ∣ n then g n else 0) = ∑ m ∈ Icc 1 (M / d), g (d * m) := by
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun m => d * m) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_Icc] at hm
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
    · nlinarith
    · have := (Nat.le_div_iff_mul_le hd).mp hm.2
      rw [mul_comm]
      exact this
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, ⟨c, rfl⟩⟩ := hn
    simp only [mem_Icc]
    rw [Nat.mul_div_cancel_left c hd]
    constructor
    · rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc; simp at h1
      · exact hc
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact h2)
  · intro m _
    exact Nat.mul_div_cancel_left m hd
  · intro n hn
    simp only [mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m _
    rfl

theorem masked_psum (e : ℕ) [NeZero e] (χ : DirichletCharacter ℂ e) (hχ : χ ≠ 1) (H : ℕ) (hH : H ≠ 0)
    (M : ℕ) :
    ‖∑ n ∈ Icc 1 M, (if Nat.Coprime n H then χ (n : ZMod e) else 0)‖ ≤ (H : ℝ) * (e : ℝ) := by
  have h1 : ∀ n : ℕ, (if Nat.Coprime n H then χ (n : ZMod e) else 0) =
      ∑ d ∈ H.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * χ (n : ZMod e) else 0 := by
    intro n
    have hm := moeb_cop n H hH
    calc (if Nat.Coprime n H then χ (n : ZMod e) else 0)
        = χ (n : ZMod e) * (if Nat.Coprime n H then (1 : ℂ) else 0) := by
          split_ifs <;> simp
      _ = χ (n : ZMod e) * ∑ d ∈ H.divisors,
            if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by rw [hm]
      _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro d _
          split_ifs <;> simp [mul_comm]
  rw [sum_congr rfl (fun n _ => h1 n), sum_comm]
  have h2 : ∀ d ∈ H.divisors, ∑ n ∈ Icc 1 M,
      (if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * χ (n : ZMod e) else 0) =
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * χ (d : ZMod e) *
          ∑ m ∈ Icc 1 (M / d), χ (m : ZMod e) := by
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [sum_dvd_reindex d M hd0 (fun n => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * χ (n : ZMod e)),
      mul_sum]
    apply sum_congr rfl
    intro m _
    rw [Nat.cast_mul, map_mul]
    ring
  rw [sum_congr rfl h2]
  calc ‖∑ d ∈ H.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * χ (d : ZMod e) *
          ∑ m ∈ Icc 1 (M / d), χ (m : ZMod e)‖
      ≤ ∑ d ∈ H.divisors, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) * χ (d : ZMod e) *
          ∑ m ∈ Icc 1 (M / d), χ (m : ZMod e)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ H.divisors, (e : ℝ) := by
        apply sum_le_sum
        intro d _
        rw [norm_mul, norm_mul]
        have hmu : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hchi : ‖χ (d : ZMod e)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hs := char_psum e χ hχ (M / d)
        calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ‖χ (d : ZMod e)‖ *
              ‖∑ m ∈ Icc 1 (M / d), χ (m : ZMod e)‖
            ≤ 1 * 1 * (e : ℝ) := by
              apply mul_le_mul (mul_le_mul hmu hchi (norm_nonneg _) zero_le_one) hs (norm_nonneg _)
              norm_num
          _ = e := by ring
    _ = (H.divisors.card : ℝ) * e := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (H : ℝ) * e := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg e)
        exact_mod_cast Nat.card_divisors_le_self H

end NP1349
