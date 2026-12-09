import SqTwistPlan

namespace Sol1392
open Finset

private theorem icc_ioc (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext x; simp only [mem_Icc, mem_Ioc]; omega

theorem hyperbola_nat (g h : ℕ → ℂ) (n u v : ℕ)
    (hrect : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a ≤ u → b ≤ v → a * b ≤ n)
    (hcover : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a * b ≤ n → a ≤ u ∨ b ≤ v) :
    ∑ N ∈ Icc 1 n, ∑ z ∈ N.divisorsAntidiagonal, g z.1 * h z.2 =
      ∑ a ∈ Icc 1 u, g a * ∑ b ∈ Icc 1 (n / a), h b +
      ∑ b ∈ Icc 1 v, h b * (∑ a ∈ Icc 1 (n / b), g a - ∑ a ∈ Icc 1 u, g a) := by
  classical
  let m := n + u + v
  have T0 : (∑ N ∈ Icc 1 n, ∑ z ∈ N.divisorsAntidiagonal, g z.1 * h z.2) =
      ∑ a ∈ Icc 1 m, g a * ∑ b ∈ Icc 1 (n / a), h b := by
    let G : ArithmeticFunction ℂ := ⟨fun k => if k = 0 then 0 else g k, ite_eq_left rfl⟩
    let H : ArithmeticFunction ℂ := ⟨fun k => if k = 0 then 0 else h k, ite_eq_left rfl⟩
    have e1 : ∀ N ∈ Icc 1 n, (∑ z ∈ N.divisorsAntidiagonal, g z.1 * h z.2) = (G * H) N := by
      intro N hN
      rw [ArithmeticFunction.mul_apply]
      apply sum_congr rfl
      intro z hz
      have hz0 := Nat.mem_divisorsAntidiagonal.mp hz
      have h1 : z.1 ≠ 0 := by intro e; simp [e] at hz0; omega
      have h2 : z.2 ≠ 0 := by intro e; simp [e] at hz0; omega
      simp [G, H, h1, h2]
    rw [sum_congr rfl e1, icc_ioc n, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ← icc_ioc n]
    have e2 : (∑ a ∈ Icc 1 n, G a * ∑ b ∈ Ioc 0 (n / a), H b) =
        ∑ a ∈ Icc 1 n, g a * ∑ b ∈ Icc 1 (n / a), h b := by
      apply sum_congr rfl
      intro a ha
      have ha0 : a ≠ 0 := by have := (mem_Icc.mp ha).1; omega
      simp only [G, ArithmeticFunction.coe_mk, ite_eq_right ha0, ← icc_ioc]
      congr 1
      apply sum_congr rfl
      intro b hb
      have hb0 : b ≠ 0 := by have := (mem_Icc.mp hb).1; omega
      simp [H, hb0]
    rw [e2]
    apply sum_subset (Icc_subset_Icc le_rfl (by dsimp [m]; omega))
    intro a ha hna
    have : n < a := by simp only [mem_Icc] at ha hna; omega
    simp [Nat.div_eq_of_lt this]
  have T1 : (∑ a ∈ Icc 1 u, g a * ∑ b ∈ Icc 1 (n / a), h b) =
      ∑ a ∈ Icc 1 m, g a * (if a ≤ u then ∑ b ∈ Icc 1 (n / a), h b else 0) := by
    rw [← sum_subset (Icc_subset_Icc le_rfl (by dsimp [m]; omega : u ≤ m))]
    · apply sum_congr rfl
      intro a ha
      rw [ite_eq_left (mem_Icc.mp ha).2]
    · intro a ha hna
      have : ¬ a ≤ u := by simp only [mem_Icc] at ha hna; omega
      rw [ite_eq_right this, mul_zero]
  have T2 : (∑ b ∈ Icc 1 v, h b * ∑ a ∈ Icc 1 (n / b), g a) =
      ∑ a ∈ Icc 1 m, g a * ∑ b ∈ Icc 1 v, if a * b ≤ n then h b else 0 := by
    have e : ∀ b ∈ Icc 1 v, (∑ a ∈ Icc 1 (n / b), g a) =
        ∑ a ∈ Icc 1 m, if a * b ≤ n then g a else 0 := by
      intro b hb
      have hb1 := (mem_Icc.mp hb).1
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨ha1, ha⟩
        have hab := (Nat.le_div_iff_mul_le hb1).mp ha
        have : a ≤ n := le_trans (Nat.le_mul_of_pos_right a hb1) hab
        exact ⟨⟨ha1, by dsimp [m]; omega⟩, hab⟩
      · rintro ⟨⟨ha1, _⟩, hab⟩
        exact ⟨ha1, (Nat.le_div_iff_mul_le hb1).mpr hab⟩
    rw [sum_congr rfl (fun b hb => congrArg (fun z => h b * z) (e b hb))]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    split_ifs <;> simp [mul_comm]
  have T3 : (∑ b ∈ Icc 1 v, h b * ∑ a ∈ Icc 1 u, g a) =
      ∑ a ∈ Icc 1 m, g a * (if a ≤ u then ∑ b ∈ Icc 1 v, h b else 0) := by
    rw [← sum_mul, mul_comm, sum_mul]
    rw [← sum_subset (Icc_subset_Icc le_rfl (by dsimp [m]; omega : u ≤ m))]
    · apply sum_congr rfl
      intro a ha
      rw [ite_eq_left (mem_Icc.mp ha).2]
    · intro a ha hna
      have : ¬ a ≤ u := by simp only [mem_Icc] at ha hna; omega
      rw [ite_eq_right this, mul_zero]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, T0, T1, T2, T3, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have ha1 := (mem_Icc.mp ha).1
  by_cases hau : a ≤ u
  · have e : (∑ b ∈ Icc 1 v, if a * b ≤ n then h b else 0) = ∑ b ∈ Icc 1 v, h b := by
      apply sum_congr rfl
      intro b hb
      exact ite_eq_left (hrect a b ha1 (mem_Icc.mp hb).1 hau (mem_Icc.mp hb).2)
    rw [e]
    simp only [ite_eq_left hau]
    ring
  · have hfilt : (Icc 1 v).filter (fun b => a * b ≤ n) = Icc 1 (n / a) := by
      ext b
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hb1, _⟩, hab⟩
        exact ⟨hb1, (Nat.le_div_iff_mul_le ha1).mpr (by simpa [mul_comm] using hab)⟩
      · rintro ⟨hb1, hb⟩
        have hab : a * b ≤ n := by simpa [mul_comm] using (Nat.le_div_iff_mul_le ha1).mp hb
        exact ⟨⟨hb1, (hcover a b ha1 hb1 hab).resolve_left hau⟩, hab⟩
    rw [← sum_filter, hfilt]
    simp only [ite_eq_right hau]
    ring

theorem hyperbola : SqTwistPlan.Hyperbola := by
  intro g h Y D hD
  have hf : ∀ a : ℕ, ⌊Y / (a : ℝ)⌋₊ = ⌊Y⌋₊ / a := Nat.floor_div_natCast Y
  simp only [hf]
  apply hyperbola_nat g h ⌊Y⌋₊ ⌊D⌋₊ ⌊Y / D⌋₊
  · intro a b ha hb hau hbv
    have haD := (Nat.le_floor_iff hD.le).mp hau
    have hYD : 0 ≤ Y / D := le_trans (by positivity : (0 : ℝ) ≤ b) (by
      exact (Nat.le_floor_iff' (by omega : b ≠ 0)).mp hbv)
    have hbV := (Nat.le_floor_iff hYD).mp hbv
    apply Nat.le_floor
    push_cast
    calc (a : ℝ) * b ≤ D * (Y / D) := mul_le_mul haD hbV (by positivity) hD.le
         _ = Y := mul_div_cancel₀ Y hD.ne'
  · intro a b ha hb hab
    by_cases hau : a ≤ ⌊D⌋₊
    · exact Or.inl hau
    right
    have hYa : ((a * b : ℕ) : ℝ) ≤ Y :=
      (Nat.le_floor_iff' (by positivity : a*b ≠ 0)).mp hab
    have hDa : D < (a : ℝ) := (Nat.floor_lt hD.le).mp (by omega)
    apply Nat.le_floor
    apply (le_div_iff₀ hD).mpr
    push_cast at hYa
    nlinarith [(show (0 : ℝ) < b by exact_mod_cast hb)]

end Sol1392
