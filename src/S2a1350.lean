import DkPlan

/-!
# Proof of `DkPlan.S2a` (node n13 of DkModel)

Route: induction on `k` with a two-weight hyperbola split. For `ψ` completely multiplicative on the
positive integers, `ψ d_{k+1} = (ψ d_k) * ψ` (Dirichlet product). With `F_k(m) = ∑_{N ≤ m} ψ(N) d_k(N)`,
`G(m) = ∑_{b ≤ m} ψ(b)`, `u ≤ n`, `B = n / (u + 1)`:

`F_{k+1}(n) = ∑_{a ≤ u} ψ(a) d_k(a) G(n/a) + ∑_{b ≤ B} ψ(b) F_k(n/b) − F_k(u) G(B)`.

With `u = ⌊n^{1−1/(k+1)}⌋`, `|G| ≤ q`, `∑_{a ≤ u} d_k(a) ≤ u (1 + log u)^{k−1}` and the induction hypothesis,
`|F_{k+1}(n)| ≤ (C_k + 2) q n^{1−1/(k+1)} (1 + log n)^k`.
-/

open Finset

namespace S2a1350

/-- `ψ` on the positive integers, as an arithmetic function. -/
noncomputable def pA (ψ : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else ψ n, by simp⟩

/-- `ψ · d_k` on the positive integers, as an arithmetic function. -/
noncomputable def pD (ψ : ℕ → ℂ) (k : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else ψ n * Titch.dk k n, by simp⟩

lemma pA_apply (ψ : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) : pA ψ n = ψ n := by
  simp [pA, hn]

lemma pD_apply (ψ : ℕ → ℂ) (k : ℕ) {n : ℕ} (hn : n ≠ 0) : pD ψ k n = ψ n * Titch.dk k n := by
  simp [pD, hn]

lemma dk_succ (r N : ℕ) : Titch.dk (r + 1) N = ∑ d ∈ N.divisors, Titch.dk r d := by
  unfold Titch.dk
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
  push_cast
  rfl

lemma dk_one (N : ℕ) (hN : N ≠ 0) : Titch.dk 1 N = 1 := by
  unfold Titch.dk
  simp [ArithmeticFunction.zeta_apply, hN]

/-- `‖d_k(n)‖` is the natural number `(ζ^k)(n)`. -/
lemma norm_dk (k n : ℕ) :
    ‖Titch.dk k n‖ = (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) n : ℕ) : ℝ) := by
  unfold Titch.dk
  rw [Complex.norm_natCast]

/-- The key identity: `ψ d_{k+1} = (ψ d_k) * ψ` for `ψ` completely multiplicative on the positive integers. -/
lemma pD_succ (ψ : ℕ → ℂ) (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ψ (m * n) = ψ m * ψ n) (k : ℕ) :
    pD ψ (k + 1) = pD ψ k * pA ψ := by
  ext n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
    rw [pD_apply ψ (k + 1) hn, ArithmeticFunction.mul_apply, dk_succ, Finset.mul_sum]
    rw [Nat.sum_divisorsAntidiagonal (fun a b => pD ψ k a * pA ψ b)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ∣ n := Nat.dvd_of_mem_divisors hi
    have h1 : i ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hi)
    have hni : i * (n / i) = n := Nat.mul_div_cancel' hi'
    have h2 : n / i ≠ 0 := by
      intro h; rw [h, mul_zero] at hni; exact hn hni.symm
    rw [pD_apply ψ k h1, pA_apply ψ h2]
    have hm : ψ n = ψ i * ψ (n / i) := by
      conv_lhs => rw [← hni]
      exact hmul i (n / i) (Nat.one_le_iff_ne_zero.mpr h1) (Nat.one_le_iff_ne_zero.mpr h2)
    rw [hm]; ring

/-- `F_k(m) = ∑_{0 < N ≤ m} ψ(N) d_k(N)`. -/
noncomputable def F (ψ : ℕ → ℂ) (k m : ℕ) : ℂ := ∑ N ∈ Ioc 0 m, pD ψ k N

/-- `G(m) = ∑_{0 < b ≤ m} ψ(b)`. -/
noncomputable def G (ψ : ℕ → ℂ) (m : ℕ) : ℂ := ∑ b ∈ Ioc 0 m, pA ψ b

/-- `D_k(m) = ∑_{0 < a ≤ m} d_k(a)`, real. -/
noncomputable def D (k m : ℕ) : ℝ :=
  ∑ a ∈ Ioc 0 m, (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) a : ℕ) : ℝ)

/-- The two-weight hyperbola split. -/
lemma hyp_split (f g : ArithmeticFunction ℂ) (n u : ℕ) (hun : u ≤ n) :
    ∑ N ∈ Ioc 0 n, (f * g) N =
      ∑ a ∈ Ioc 0 u, f a * ∑ b ∈ Ioc 0 (n / a), g b +
        ∑ b ∈ Ioc 0 (n / (u + 1)), g b * ∑ a ∈ Ioc 0 (n / b), f a -
          (∑ a ∈ Ioc 0 u, f a) * ∑ b ∈ Ioc 0 (n / (u + 1)), g b := by
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le u) hun]
  rw [add_sub_assoc]
  congr 1
  -- the part `a > u`
  have hswap : ∑ a ∈ Ioc u n, f a * ∑ b ∈ Ioc 0 (n / a), g b =
      ∑ b ∈ Ioc 0 (n / (u + 1)), ∑ a ∈ Ioc u (n / b), f a * g b := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_comm'
    intro a b
    simp only [Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hua, han⟩, hb0, hba⟩
      have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le u) hua
      have hab : b * a ≤ n := (Nat.le_div_iff_mul_le ha0).mp hba
      refine ⟨⟨hua, ?_⟩, hb0, ?_⟩
      · exact (Nat.le_div_iff_mul_le hb0).mpr (by rw [mul_comm]; exact hab)
      · apply (Nat.le_div_iff_mul_le (Nat.succ_pos u)).mpr
        calc b * (u + 1) ≤ b * a := Nat.mul_le_mul_left b hua
          _ ≤ n := hab
    · rintro ⟨⟨hua, hab⟩, hb0, hbu⟩
      have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le u) hua
      have hab' : a * b ≤ n := (Nat.le_div_iff_mul_le hb0).mp hab
      refine ⟨⟨hua, ?_⟩, hb0, ?_⟩
      · calc a = a * 1 := (mul_one a).symm
          _ ≤ a * b := Nat.mul_le_mul_left a hb0
          _ ≤ n := hab'
      · exact (Nat.le_div_iff_mul_le ha0).mpr (by rw [mul_comm]; exact hab')
  rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' := Finset.mem_Ioc.mp hb
  have hub : u ≤ n / b := by
    have h1 : b * (u + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos u)).mp hb'.2
    have h2 : (u + 1) ≤ n / b := (Nat.le_div_iff_mul_le hb'.1).mpr (by rw [mul_comm]; exact h1)
    omega
  rw [← Finset.sum_Ioc_consecutive (fun a => f a) (Nat.zero_le u) hub, ← Finset.sum_mul]
  ring

/-- `∑_{0 < b ≤ m} 1/b ≤ 1 + log m`. -/
lemma harm_le (m : ℕ) : ∑ b ∈ Ioc 0 m, (1 : ℝ) / (b : ℝ) ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  have hI : Icc 1 m = Ioc 0 m := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI] at h
  push_cast at h
  simpa [one_div] using h

lemma one_add_log_nonneg (m : ℕ) : 0 ≤ 1 + Real.log m := by
  have := Real.log_natCast_nonneg m
  linarith

lemma one_add_log_mono {m n : ℕ} (hmn : m ≤ n) : 1 + Real.log m ≤ 1 + Real.log n := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp only [Nat.cast_zero, Real.log_zero, add_zero]
    linarith [Real.log_natCast_nonneg n]
  · have : Real.log m ≤ Real.log n := by
      apply Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmn)
    linarith

/-- `D_j(m) ≤ m (1 + log m)^{j−1}` for `j ≥ 1`. -/
lemma D_le (j : ℕ) (hj : 1 ≤ j) : ∀ m : ℕ, D j m ≤ (m : ℝ) * (1 + Real.log m) ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro m
    simp only [D, pow_one, Nat.sub_self, pow_zero, mul_one]
    have : ∀ a ∈ Ioc 0 m, (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) a : ℕ) : ℝ) = 1 := by
      intro a ha
      have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Ioc.mp ha).1
      simp [ArithmeticFunction.zeta_apply, ha0]
    rw [Finset.sum_congr rfl this]
    simp
  | succ j hj ih =>
    intro m
    have hsplit : D (j + 1) m = ∑ b ∈ Ioc 0 m, D j (m / b) := by
      unfold D
      rw [pow_succ']
      have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
        (ArithmeticFunction.zeta : ArithmeticFunction ℕ) (ArithmeticFunction.zeta ^ j) m
      have h' := congrArg (fun t : ℕ => (t : ℝ)) h
      simp only [Nat.cast_sum, Nat.cast_mul] at h'
      rw [h']
      apply Finset.sum_congr rfl
      intro b hb
      have hb0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Ioc.mp hb).1
      simp [ArithmeticFunction.zeta_apply, hb0]
    rw [hsplit]
    have hj1 : j + 1 - 1 = (j - 1) + 1 := by omega
    rw [hj1, pow_succ]
    calc ∑ b ∈ Ioc 0 m, D j (m / b)
        ≤ ∑ b ∈ Ioc 0 m, ((m : ℝ) / (b : ℝ)) * (1 + Real.log m) ^ (j - 1) := by
          apply Finset.sum_le_sum
          intro b hb
          have hb' := Finset.mem_Ioc.mp hb
          calc D j (m / b) ≤ ((m / b : ℕ) : ℝ) * (1 + Real.log ((m / b : ℕ) : ℝ)) ^ (j - 1) := ih (m / b)
            _ ≤ ((m : ℝ) / (b : ℝ)) * (1 + Real.log m) ^ (j - 1) := by
              apply mul_le_mul Nat.cast_div_le
              · apply pow_le_pow_left₀ (one_add_log_nonneg _)
                exact one_add_log_mono (Nat.div_le_self m b)
              · exact pow_nonneg (one_add_log_nonneg _) _
              · positivity
      _ = (m : ℝ) * (1 + Real.log m) ^ (j - 1) * ∑ b ∈ Ioc 0 m, (1 : ℝ) / (b : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
      _ ≤ (m : ℝ) * (1 + Real.log m) ^ (j - 1) * (1 + Real.log m) := by
          apply mul_le_mul_of_nonneg_left (harm_le m)
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (one_add_log_nonneg _) _)
      _ = (m : ℝ) * ((1 + Real.log m) ^ (j - 1) * (1 + Real.log m)) := by ring

/-- `‖F_k(m)‖ ≤ D_k(m)` (as `|ψ| ≤ 1`). -/
lemma sum_norm_pD_le (ψ : ℕ → ℂ) (hψ : ∀ n : ℕ, ‖ψ n‖ ≤ 1) (k m : ℕ) :
    ∑ a ∈ Ioc 0 m, ‖pD ψ k a‖ ≤ D k m := by
  unfold D
  apply Finset.sum_le_sum
  intro a ha
  have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Ioc.mp ha).1
  rw [pD_apply ψ k ha0, norm_mul, norm_dk]
  have h0 : (0 : ℝ) ≤ (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) a : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ‖ψ a‖ * (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) a : ℕ) : ℝ)
      ≤ 1 * (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) a : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (hψ a) h0
    _ = _ := one_mul _

/-- The exponent comparison of the induction step: for `1 ≤ b`, `b n^{1−1/(k+1)} ≤ n`,
`(n/b)^{1−1/k} ≤ n^{1−1/(k+1)}/b`. -/
lemma rpow_step (k : ℕ) (hk : 1 ≤ k) (n b : ℝ) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hbn : b * n ^ (1 - 1 / ((k : ℝ) + 1)) ≤ n) :
    (n / b) ^ (1 - 1 / (k : ℝ)) ≤ n ^ (1 - 1 / ((k : ℝ) + 1)) / b := by
  have hb0 : 0 < b := by linarith
  have hn0 : 0 < n := by linarith
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnb : 0 < n / b := div_pos hn0 hb0
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hnb _) (div_pos (Real.rpow_pos_of_pos hn0 _) hb0)]
  rw [Real.log_rpow hnb, Real.log_div (ne_of_gt hn0) (ne_of_gt hb0), Real.log_div
    (ne_of_gt (Real.rpow_pos_of_pos hn0 _)) (ne_of_gt hb0), Real.log_rpow hn0]
  -- from the hypothesis: `log b + (1 − 1/(k+1)) log n ≤ log n`
  have hlog : Real.log b + (1 - 1 / ((k : ℝ) + 1)) * Real.log n ≤ Real.log n := by
    have h1 := Real.log_le_log (mul_pos hb0 (Real.rpow_pos_of_pos hn0 _)) hbn
    rw [Real.log_mul (ne_of_gt hb0) (ne_of_gt (Real.rpow_pos_of_pos hn0 _)), Real.log_rpow hn0] at h1
    exact h1
  have hLb : 0 ≤ Real.log b := Real.log_nonneg hb
  set L := Real.log n
  set β := Real.log b
  set c := (k : ℝ)
  have hc : 0 < c := by linarith
  -- goal: (1 - 1/c) (L - β) ≤ (1 - 1/(c+1)) L - β
  have e1 : 1 - 1 / c = (c - 1) / c := by field_simp
  have e2 : 1 - 1 / (c + 1) = c / (c + 1) := by field_simp; ring
  rw [e1, e2]
  rw [e2] at hlog
  -- hlog: β + c/(c+1) L ≤ L, i.e. (c+1) β ≤ L
  have hlog' : (c + 1) * β ≤ L := by
    have hc1 : 0 < c + 1 := by linarith
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hc1)
    have e3 : (c + 1) * (β + c / (c + 1) * L) = (c + 1) * β + c * L := by field_simp
    rw [e3] at this
    nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub' (ne_of_gt (by linarith : (0:ℝ) < c + 1))]
  rw [div_le_div_iff₀ hc (by linarith : (0:ℝ) < c + 1)]
  nlinarith [hlog', hLb, hc]

/-- The statement proved by induction. -/
def Bound (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : ℕ → ℂ) (q : ℝ),
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ψ (m * n) = ψ m * ψ n) → (∀ n : ℕ, ‖ψ n‖ ≤ 1) → 1 ≤ q →
    (∀ m : ℕ, ‖G ψ m‖ ≤ q) →
    ∀ n : ℕ, 1 ≤ n → ‖F ψ k n‖ ≤ C * q * (n : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log n) ^ (k - 1)

lemma bound_one : Bound 1 := by
  refine ⟨1, zero_le_one, ?_⟩
  intro ψ q _ _ _ hG n _
  have hF : F ψ 1 n = G ψ n := by
    unfold F G
    apply Finset.sum_congr rfl
    intro a ha
    have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Ioc.mp ha).1
    rw [pD_apply ψ 1 ha0, pA_apply ψ ha0, dk_one a ha0, mul_one]
  rw [hF]
  simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, Nat.sub_self, pow_zero, mul_one, one_mul]
  exact hG n

lemma bound_succ (k : ℕ) (hk : 1 ≤ k) (hB : Bound k) : Bound (k + 1) := by
  obtain ⟨C, hC0, hC⟩ := hB
  refine ⟨C + 2, by linarith, ?_⟩
  intro ψ q hmul hψ hq hG n hn
  -- notation
  set θ : ℝ := 1 - 1 / ((k : ℝ) + 1) with hθ
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast, Nat.add_sub_cancel]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    have : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  set Y : ℝ := (n : ℝ) ^ θ with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hn1 hθ0
  have hYn : Y ≤ n := by
    calc Y = (n : ℝ) ^ θ := rfl
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hθ1
      _ = n := Real.rpow_one _
  set u : ℕ := ⌊Y⌋₊ with hu
  have hu_le : (u : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hu_lt : Y < (u : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hu1 : 1 ≤ u := Nat.le_floor (by simpa using hY1)
  have hun : u ≤ n := by
    have : u ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_le_floor hYn
    simpa using this
  -- the split
  have hsplit := hyp_split (pD ψ k) (pA ψ) n u hun
  rw [← pD_succ ψ hmul k] at hsplit
  have hFeq : F ψ (k + 1) n = _ := hsplit
  rw [hFeq]
  set B : ℕ := n / (u + 1) with hBdef
  -- bounds on the three pieces
  have hL1 : 1 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
  have hDu : D k u ≤ Y * (1 + Real.log n) ^ k := by
    calc D k u ≤ (u : ℝ) * (1 + Real.log u) ^ (k - 1) := D_le k hk u
      _ ≤ Y * (1 + Real.log n) ^ (k - 1) := by
          apply mul_le_mul hu_le
          · exact pow_le_pow_left₀ (one_add_log_nonneg _) (one_add_log_mono hun) _
          · exact pow_nonneg (one_add_log_nonneg _) _
          · linarith
      _ ≤ Y * (1 + Real.log n) ^ k := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact pow_le_pow_right₀ hL1 (Nat.sub_le k 1)
  -- piece 1
  have hT1 : ‖∑ a ∈ Ioc 0 u, pD ψ k a * ∑ b ∈ Ioc 0 (n / a), pA ψ b‖ ≤ q * D k u := by
    calc ‖∑ a ∈ Ioc 0 u, pD ψ k a * ∑ b ∈ Ioc 0 (n / a), pA ψ b‖
        ≤ ∑ a ∈ Ioc 0 u, ‖pD ψ k a * ∑ b ∈ Ioc 0 (n / a), pA ψ b‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Ioc 0 u, ‖pD ψ k a‖ * q := by
          apply Finset.sum_le_sum
          intro a _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hG (n / a)) (norm_nonneg _)
      _ = q * ∑ a ∈ Ioc 0 u, ‖pD ψ k a‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ q * D k u := mul_le_mul_of_nonneg_left (sum_norm_pD_le ψ hψ k u) (by linarith)
  -- piece 3
  have hT3 : ‖(∑ a ∈ Ioc 0 u, pD ψ k a) * ∑ b ∈ Ioc 0 B, pA ψ b‖ ≤ q * D k u := by
    rw [norm_mul]
    have h1 : ‖∑ a ∈ Ioc 0 u, pD ψ k a‖ ≤ D k u :=
      le_trans (norm_sum_le _ _) (sum_norm_pD_le ψ hψ k u)
    have h2 : ‖∑ b ∈ Ioc 0 B, pA ψ b‖ ≤ q := hG B
    calc ‖∑ a ∈ Ioc 0 u, pD ψ k a‖ * ‖∑ b ∈ Ioc 0 B, pA ψ b‖ ≤ D k u * q :=
          mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
      _ = q * D k u := mul_comm _ _
  -- piece 2
  have hT2 : ‖∑ b ∈ Ioc 0 B, pA ψ b * ∑ a ∈ Ioc 0 (n / b), pD ψ k a‖ ≤
      C * q * Y * (1 + Real.log n) ^ k := by
    calc ‖∑ b ∈ Ioc 0 B, pA ψ b * ∑ a ∈ Ioc 0 (n / b), pD ψ k a‖
        ≤ ∑ b ∈ Ioc 0 B, ‖pA ψ b * ∑ a ∈ Ioc 0 (n / b), pD ψ k a‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ Ioc 0 B, C * q * (Y / (b : ℝ)) * (1 + Real.log n) ^ (k - 1) := by
          apply Finset.sum_le_sum
          intro b hb
          have hb' := Finset.mem_Ioc.mp hb
          have hb0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb'.1
          have hbu : b * (u + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos u)).mp hb'.2
          have hnb1 : 1 ≤ n / b := by
            apply (Nat.le_div_iff_mul_le hb'.1).mpr
            calc 1 * b = b := one_mul b
              _ ≤ b * (u + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos u)
              _ ≤ n := hbu
          rw [norm_mul, pA_apply ψ hb0]
          have hFb : ‖∑ a ∈ Ioc 0 (n / b), pD ψ k a‖ ≤
              C * q * ((n / b : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log ((n / b : ℕ) : ℝ)) ^ (k - 1) :=
            hC ψ q hmul hψ hq hG (n / b) hnb1
          have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb'.1
          have hbY : (b : ℝ) * Y ≤ n := by
            have h1 : (b : ℝ) * ((u : ℝ) + 1) ≤ n := by exact_mod_cast hbu
            have h2 : (b : ℝ) * Y ≤ (b : ℝ) * ((u : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (le_of_lt hu_lt) (by linarith)
            linarith
          have hpow : ((n / b : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ Y / (b : ℝ) := by
            have hk0 : 0 ≤ 1 - 1 / (k : ℝ) := by
              have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
              linarith
            calc ((n / b : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ ((n : ℝ) / (b : ℝ)) ^ (1 - 1 / (k : ℝ)) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le hk0
              _ ≤ (n : ℝ) ^ θ / (b : ℝ) := rpow_step k hk n b hb1 hn1 hbY
          have hlogb : (1 + Real.log ((n / b : ℕ) : ℝ)) ^ (k - 1) ≤ (1 + Real.log n) ^ (k - 1) :=
            pow_le_pow_left₀ (one_add_log_nonneg _) (one_add_log_mono (Nat.div_le_self n b)) _
          have hCq : 0 ≤ C * q := mul_nonneg hC0 (by linarith)
          calc ‖ψ b‖ * ‖∑ a ∈ Ioc 0 (n / b), pD ψ k a‖ ≤ 1 * ‖∑ a ∈ Ioc 0 (n / b), pD ψ k a‖ :=
                mul_le_mul_of_nonneg_right (hψ b) (norm_nonneg _)
            _ = ‖∑ a ∈ Ioc 0 (n / b), pD ψ k a‖ := one_mul _
            _ ≤ C * q * ((n / b : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) *
                  (1 + Real.log ((n / b : ℕ) : ℝ)) ^ (k - 1) := hFb
            _ ≤ C * q * (Y / (b : ℝ)) * (1 + Real.log n) ^ (k - 1) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hpow hCq
                · exact hlogb
                · exact pow_nonneg (one_add_log_nonneg _) _
                · exact mul_nonneg hCq (div_nonneg (by linarith) (by linarith))
      _ = C * q * Y * (1 + Real.log n) ^ (k - 1) * ∑ b ∈ Ioc 0 B, (1 : ℝ) / (b : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
      _ ≤ C * q * Y * (1 + Real.log n) ^ (k - 1) * (1 + Real.log n) := by
          apply mul_le_mul_of_nonneg_left
          · exact le_trans (harm_le B) (one_add_log_mono (Nat.div_le_self n (u + 1)))
          · exact mul_nonneg (mul_nonneg (mul_nonneg hC0 (by linarith)) (by linarith))
              (pow_nonneg (one_add_log_nonneg _) _)
      _ = C * q * Y * (1 + Real.log n) ^ k := by
          have hk' : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hk', pow_succ]
          ring
  -- combine
  have hq0 : 0 ≤ q := by linarith
  calc ‖∑ a ∈ Ioc 0 u, pD ψ k a * ∑ b ∈ Ioc 0 (n / a), pA ψ b +
        ∑ b ∈ Ioc 0 B, pA ψ b * ∑ a ∈ Ioc 0 (n / b), pD ψ k a -
          (∑ a ∈ Ioc 0 u, pD ψ k a) * ∑ b ∈ Ioc 0 B, pA ψ b‖
      ≤ ‖∑ a ∈ Ioc 0 u, pD ψ k a * ∑ b ∈ Ioc 0 (n / a), pA ψ b‖ +
        ‖∑ b ∈ Ioc 0 B, pA ψ b * ∑ a ∈ Ioc 0 (n / b), pD ψ k a‖ +
          ‖(∑ a ∈ Ioc 0 u, pD ψ k a) * ∑ b ∈ Ioc 0 B, pA ψ b‖ := by
        exact le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ q * D k u + C * q * Y * (1 + Real.log n) ^ k + q * D k u := by
        linarith [hT1, hT2, hT3]
    _ ≤ q * (Y * (1 + Real.log n) ^ k) + C * q * Y * (1 + Real.log n) ^ k +
          q * (Y * (1 + Real.log n) ^ k) := by
        have := mul_le_mul_of_nonneg_left hDu hq0
        linarith
    _ = (C + 2) * q * Y * (1 + Real.log n) ^ k := by ring

lemma bound_all (k : ℕ) (hk : 1 ≤ k) : Bound k := by
  induction k, hk using Nat.le_induction with
  | base => exact bound_one
  | succ k hk ih => exact bound_succ k hk ih

theorem s2a : DkPlan.S2a := by
  intro k hk
  obtain ⟨C, hC0, hC⟩ := bound_all k hk
  refine ⟨C, ?_⟩
  intro ψ q X hmul hψ hq hpart hX
  have hI : ∀ m : ℕ, Icc 1 m = Ioc 0 m := by
    intro m; ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hG : ∀ m : ℕ, ‖G ψ m‖ ≤ q := by
    intro m
    have h := hpart (m : ℝ)
    rw [Nat.floor_natCast, hI] at h
    have hG' : G ψ m = ∑ n ∈ Ioc 0 m, ψ n := by
      unfold G
      apply Finset.sum_congr rfl
      intro a ha
      exact pA_apply ψ (Nat.pos_iff_ne_zero.mp (Finset.mem_Ioc.mp ha).1)
    rw [hG']; exact h
  set n : ℕ := ⌊X⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hX)
  have hnX : (n : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hsum : ∑ N ∈ Icc 1 n, ψ N * Titch.dk k N = F ψ k n := by
    rw [hI]
    unfold F
    apply Finset.sum_congr rfl
    intro a ha
    exact (pD_apply ψ k (Nat.pos_iff_ne_zero.mp (Finset.mem_Ioc.mp ha).1)).symm
  rw [hsum]
  have hb := hC ψ q hmul hψ hq hG n hn1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
    linarith
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpow : (n : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ X ^ (1 - 1 / (k : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hnX hk0
  have hlog : (1 + Real.log n) ^ (k - 1) ≤ (1 + Real.log X) ^ (k - 1) := by
    apply pow_le_pow_left₀ (one_add_log_nonneg _)
    have : Real.log n ≤ Real.log X := Real.log_le_log (by linarith) hnX
    linarith
  have hCq : 0 ≤ C * q := mul_nonneg hC0 (by linarith)
  calc ‖F ψ k n‖ ≤ C * q * (n : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log n) ^ (k - 1) := hb
    _ ≤ C * q * X ^ (1 - 1 / (k : ℝ)) * (1 + Real.log X) ^ (k - 1) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hpow hCq
        · exact hlog
        · exact pow_nonneg (one_add_log_nonneg _) _
        · exact mul_nonneg hCq (Real.rpow_nonneg (by linarith) _)

end S2a1350
