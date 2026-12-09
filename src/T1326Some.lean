import T1326Poly

/-! unit, node n17: `TitchPlan.SomePoly` from `Hyperbola` (n21), `LogSum` (n22), `PartialSum` (n23).
Induction on `k`. Step `r → r+1`, for `Y ≥ 1`: `U = Y^θ`, `V = Y^η`, `θ = 1 − 1/(r+1)`, `η = 1/(r+1)`;
the hyperbola identity with `f = d_r` splits `D_{r+1}(Y)` into `S1 + S2 − S3`; the main parts are `Y` times
a polynomial in `L = log Y` of degree `≤ r+1` (`Qf`), and the four errors are each `O(U W^{r+1})`,
`W = 1 + L`, `U = Y^{1−1/(r+1)}`. -/

namespace T1326Some

open Finset Titch T1326Poly

lemma IsPolyN.congr' {d : ℕ} {g h : ℝ → ℂ} (hg : IsPolyN d g) (e : ∀ L, g L = h L) : IsPolyN d h := by
  obtain ⟨p, hp, hpg⟩ := hg
  exact ⟨p, hp, fun L => by rw [← e L, hpg L]⟩

lemma poly_norm_le (r : ℕ) (c : ℕ → ℂ) (z W : ℝ) (hz : 0 ≤ z) (hzW : z ≤ W) (hW : 1 ≤ W) :
    ‖∑ i ∈ range (r + 1), c i * ((z : ℝ) : ℂ) ^ i‖ ≤ (∑ i ∈ range (r + 1), ‖c i‖) * W ^ r := by
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hir : i ≤ r := by simp at hi; omega
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
  gcongr
  calc z ^ i ≤ W ^ i := pow_le_pow_left₀ hz hzW i
    _ ≤ W ^ r := pow_le_pow_right₀ hW hir

lemma rp_I2 (r : ℕ) (hr : 1 ≤ r) (Y : ℝ) (hY : 0 < Y) :
    Y * (Y ^ (1 - 1 / ((r : ℝ) + 1))) ^ (-(1 / (r : ℝ))) = Y ^ (1 - 1 / ((r : ℝ) + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.rpow_mul hY.le]
  have : Y * Y ^ ((1 - 1 / ((r : ℝ) + 1)) * -(1 / (r : ℝ))) =
      Y ^ (1 + (1 - 1 / ((r : ℝ) + 1)) * -(1 / (r : ℝ))) := by
    rw [Real.rpow_add hY, Real.rpow_one]
  rw [this]
  congr 1
  field_simp
  ring

lemma rp_I3 (r : ℕ) (hr : 1 ≤ r) (Y : ℝ) (hY : 0 < Y) :
    Y ^ (1 - 1 / (r : ℝ)) * (Y ^ (1 / ((r : ℝ) + 1))) ^ (1 / (r : ℝ)) = Y ^ (1 - 1 / ((r : ℝ) + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.rpow_mul hY.le, ← Real.rpow_add hY]
  congr 1
  field_simp
  ring

lemma rp_I4 (r : ℕ) (hr : 1 ≤ r) (Y : ℝ) (hY : 0 < Y) :
    (Y ^ (1 - 1 / ((r : ℝ) + 1))) ^ (1 - 1 / (r : ℝ)) * Y ^ (1 / ((r : ℝ) + 1)) =
      Y ^ (1 - 1 / ((r : ℝ) + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.rpow_mul hY.le, ← Real.rpow_add hY]
  congr 1
  field_simp
  ring

/-- `∑_{b ≤ V} 1/b ≤ (1 + |γ₀| + |C₀|)(1 + log V)`, from `LogSum` at `j = 0`. -/
lemma harmonic_le (γ0 C0 : ℝ)
    (h : ∀ V : ℝ, 1 ≤ V →
      |∑ b ∈ Icc 1 ⌊V⌋₊, Real.log b ^ 0 / b - Real.log V ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) - γ0| ≤
        C0 * (1 + Real.log V) ^ 0 / V)
    (V : ℝ) (hV : 1 ≤ V) :
    ∑ b ∈ Icc 1 ⌊V⌋₊, (1 : ℝ) / b ≤ (1 + |γ0| + |C0|) * (1 + Real.log V) := by
  have h0 := h V hV
  simp only [pow_zero, zero_add, pow_one, Nat.cast_zero, div_one, mul_one] at h0
  have hlog : 0 ≤ Real.log V := Real.log_nonneg hV
  have hCV : C0 / V ≤ |C0| := by
    calc C0 / V ≤ |C0| / V := by gcongr; exact le_abs_self C0
      _ ≤ |C0| := div_le_self (abs_nonneg _) hV
  have hS := (abs_le.mp h0).2
  have hg := le_abs_self γ0
  have ha := abs_nonneg γ0
  have hc := abs_nonneg C0
  nlinarith

lemma expand_S2 (r : ℕ) (c : ℕ → ℂ) (Y : ℝ) (hY : 0 < Y) (n : ℕ) :
    ∑ b ∈ Icc 1 n, ((Y / (b : ℝ) : ℝ) : ℂ) *
        ∑ i ∈ range (r + 1), c i * ((Real.log (Y / (b : ℝ)) : ℝ) : ℂ) ^ i =
      (Y : ℂ) * ∑ i ∈ range (r + 1), c i * ∑ m ∈ range (i + 1),
        ((Real.log Y : ℝ) : ℂ) ^ m * (i.choose m : ℂ) * (-1) ^ (i - m) *
          ((∑ b ∈ Icc 1 n, Real.log b ^ (i - m) / b : ℝ) : ℂ) := by
  have hb : ∀ b ∈ Icc 1 n, ((Y / (b : ℝ) : ℝ) : ℂ) *
      ∑ i ∈ range (r + 1), c i * ((Real.log (Y / (b : ℝ)) : ℝ) : ℂ) ^ i =
      ∑ i ∈ range (r + 1), ∑ m ∈ range (i + 1), (Y : ℂ) * (c i * (((Real.log Y : ℝ) : ℂ) ^ m *
        (i.choose m : ℂ) * (-1) ^ (i - m) * (((Real.log b ^ (i - m) / b : ℝ)) : ℂ))) := by
    intro b hb
    have hb0 : (b : ℝ) ≠ 0 := by have := (mem_Icc.mp hb).1; positivity
    have hb0' : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
    rw [Real.log_div hY.ne' hb0, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show ((Real.log Y - Real.log b : ℝ) : ℂ) = ((Real.log Y : ℝ) : ℂ) + (-((Real.log b : ℝ) : ℂ)) by
      push_cast; ring, add_pow, mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [neg_pow]
    push_cast
    field_simp
  rw [sum_congr rfl hb, sum_comm]
  simp only [mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

set_option maxHeartbeats 1000000 in
theorem step (hH : TitchPlan.Hyperbola) (hL : TitchPlan.LogSum) (hP : TitchPlan.PartialSum)
    (r : ℕ) (hr : 1 ≤ r) (c : ℕ → ℂ) (K : ℝ) (hcK : TitchPlan.PolyApprox r c K) :
    ∃ (c' : ℕ → ℂ) (K' : ℝ), TitchPlan.PolyApprox (r + 1) c' K' := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨b, C, hb⟩ := hP r (1 / (r : ℝ)) (dk r) c K (by positivity) hcK
  choose γ Cj hLS using hL
  set θ : ℝ := 1 - 1 / ((r : ℝ) + 1) with hθ
  set η : ℝ := 1 / ((r : ℝ) + 1) with hη
  have hθη : θ + η = 1 := by rw [hθ, hη]; ring
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  -- the polynomial
  set Qf : ℝ → ℂ := fun L =>
    ∑ j ∈ range (r + 1 + 1), b j * (((θ * L : ℝ) : ℂ)) ^ j +
    ∑ i ∈ range (r + 1), c i * ∑ m ∈ range (i + 1), ((L : ℂ) ^ m * (i.choose m : ℂ) * (-1) ^ (i - m) *
        ((((η * L) ^ (i - m + 1) / ((i - m : ℕ) + 1 : ℝ) + γ (i - m)) : ℝ) : ℂ)) -
    ∑ i ∈ range (r + 1), c i * (((θ * L : ℝ) : ℂ)) ^ i with hQf
  have hQpoly : IsPolyN (r + 1) Qf := by
    refine ((isPolyN_scaled (r + 1) b θ).add ?_).sub ((isPolyN_scaled r c θ).mono (by omega))
    apply isPolyN_sum
    intro i hi
    have hir : i ≤ r := by simp at hi; omega
    apply IsPolyN.const_mul
    apply isPolyN_sum
    intro m hm
    have hmi : m ≤ i := by simp at hm; omega
    have h1 : IsPolyN (i - m + 1) (fun L : ℝ =>
        ((((η * L) ^ (i - m + 1) / ((i - m : ℕ) + 1 : ℝ) + γ (i - m)) : ℝ) : ℂ)) := by
      refine IsPolyN.congr' (((isPolyN_X_pow (i - m + 1)).const_mul
        ((η : ℂ) ^ (i - m + 1) / (((i - m : ℕ) : ℂ) + 1))).add (isPolyN_const (i - m + 1) (γ (i - m) : ℂ))) ?_
      intro L; push_cast; ring
    have h2 := ((isPolyN_X_pow m).mul h1).const_mul ((i.choose m : ℂ) * (-1) ^ (i - m))
    refine IsPolyN.congr' (h2.mono (show m + (i - m + 1) ≤ r + 1 by omega)) ?_
    intro L; ring
  obtain ⟨c', hc'⟩ := hQpoly.coeffs
  -- constants
  set Kc : ℝ := ∑ i ∈ range (r + 1), ‖c i‖ with hKc
  set K0 : ℝ := max K 0 with hK0
  set C0 : ℝ := max C 0 with hC0
  set Hc : ℝ := 1 + |γ 0| + |Cj 0| with hHc
  set A2 : ℝ := ∑ i ∈ range (r + 1), ‖c i‖ * ∑ m ∈ range (i + 1), (i.choose m : ℝ) * |Cj (i - m)| with hA2
  have hKc0 : 0 ≤ Kc := sum_nonneg fun i _ => norm_nonneg _
  have hK00 : 0 ≤ K0 := le_max_right _ _
  have hC00 : 0 ≤ C0 := le_max_right _ _
  have hHc0 : 0 ≤ Hc := by positivity
  have hA20 : 0 ≤ A2 := sum_nonneg fun i _ => mul_nonneg (norm_nonneg _)
    (sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  refine ⟨c', C0 + Kc + K0 + A2 + K0 * Hc + Kc + K0, ?_⟩
  intro Y hY
  rw [← hc' (Real.log Y)]
  have hexp : Y ^ (1 - 1 / (((r + 1 : ℕ) : ℝ))) = Y ^ θ := by
    simp only [hθ, hη, Nat.cast_add, Nat.cast_one]
  rw [hexp]
  rw [show r + 2 = r + 1 + 1 from rfl] at hb
  have hY0 : 0 < Y := by linarith
  set L := Real.log Y with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg hY
  set W : ℝ := 1 + L with hW
  have hW1 : 1 ≤ W := by linarith
  set U := Y ^ θ with hU
  set V := Y ^ η with hV
  have hU1 : 1 ≤ U := Real.one_le_rpow hY hθ0
  have hV1 : 1 ≤ V := Real.one_le_rpow hY hη0
  have hU0 : 0 < U := by linarith
  have hV0 : 0 < V := by linarith
  have hUV : U * V = Y := by rw [hU, hV, ← Real.rpow_add hY0, hθη, Real.rpow_one]
  have hYV : Y / V = U := by rw [← hUV, mul_div_assoc, div_self hV0.ne', mul_one]
  have hlogU : Real.log U = θ * L := by rw [hU, Real.log_rpow hY0]
  have hlogV : Real.log V = η * L := by rw [hV, Real.log_rpow hY0]
  have hθL : θ * L ≤ L := by nlinarith
  have hηL : η * L ≤ L := by nlinarith
  have hθL0 : 0 ≤ θ * L := mul_nonneg hθ0 hL0
  have hηL0 : 0 ≤ η * L := mul_nonneg hη0 hL0
  have hVY : V ≤ Y := by
    calc V = Y ^ η := rfl
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY hη1
      _ = Y := Real.rpow_one Y
  have I2 : Y * U ^ (-(1 / (r : ℝ))) = U := by
    have := rp_I2 r hr Y hY0; rw [← hη, ← hθ] at this; exact this
  have I3 : Y ^ (1 - 1 / (r : ℝ)) * V ^ (1 / (r : ℝ)) = U := by
    have := rp_I3 r hr Y hY0; rw [← hη, ← hθ] at this; exact this
  have I4 : U ^ (1 - 1 / (r : ℝ)) * V = U := by
    have := rp_I4 r hr Y hY0; rw [← hη, ← hθ] at this; exact this
  have hUr : U ^ (1 - 1 / (r : ℝ)) ≤ U := by
    calc U ^ (1 - 1 / (r : ℝ)) ≤ U ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hU1 (by have h1r : 0 ≤ 1 / (r : ℝ) := (by positivity); linarith)
      _ = U := Real.rpow_one U
  -- opaque notation
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, ∀ x, D x = ∑ N ∈ Icc 1 ⌊x⌋₊, dk r N := ⟨_, fun x => rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ Pc : ℝ → ℂ, ∀ x, Pc x = ∑ j ∈ range (r + 1), c j * ((x : ℝ) : ℂ) ^ j :=
    ⟨_, fun x => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ, ∀ x, E x = D x - (x : ℂ) * Pc (Real.log x) := ⟨_, fun x => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ j, e j = ∑ b ∈ Icc 1 ⌊V⌋₊, Real.log b ^ j / b -
      Real.log V ^ (j + 1) / ((j : ℝ) + 1) - γ j := ⟨_, fun j => rfl⟩
  have hEb : ∀ x : ℝ, 1 ≤ x → ‖E x‖ ≤ K * x ^ (1 - 1 / (r : ℝ)) * (1 + Real.log x) ^ r := by
    intro x hx; rw [hE, hD, hPc]; exact hcK x hx
  have hPcb : ‖Pc (θ * L)‖ ≤ Kc * W ^ r := by
    rw [hPc]; exact poly_norm_le r c (θ * L) W hθL0 (by linarith) hW1
  have hEU : ‖E U‖ ≤ K0 * U * W ^ r := by
    have h1 := hEb U hU1
    have h2 : 0 ≤ 1 + Real.log U := by rw [hlogU]; linarith
    have h3 : (1 + Real.log U) ^ r ≤ W ^ r := pow_le_pow_left₀ h2 (by rw [hlogU]; linarith) r
    have h4 : 0 ≤ U ^ (1 - 1 / (r : ℝ)) := Real.rpow_nonneg hU0.le _
    calc ‖E U‖ ≤ K * U ^ (1 - 1 / (r : ℝ)) * (1 + Real.log U) ^ r := h1
      _ ≤ K0 * U ^ (1 - 1 / (r : ℝ)) * (1 + Real.log U) ^ r := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg h2 r)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) h4
      _ ≤ K0 * U * W ^ r := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hUr hK00) h3 (pow_nonneg h2 r)
          positivity
  -- the hyperbola identity
  have hHyp := hH (dk r) U V hU0 hV0
  rw [hUV] at hHyp
  simp only [← dk_succ] at hHyp
  rw [hHyp]
  -- S1
  have hS1 : ∑ a ∈ Icc 1 ⌊U⌋₊, dk r a * ((⌊Y / (a : ℝ)⌋₊ : ℕ) : ℂ) =
      (Y : ℂ) * ∑ j ∈ range (r + 1 + 1), b j * ((θ * L : ℝ) : ℂ) ^ j +
        ((Y : ℂ) * (∑ a ∈ Icc 1 ⌊U⌋₊, dk r a / (a : ℂ) -
            ∑ j ∈ range (r + 1 + 1), b j * ((Real.log U : ℝ) : ℂ) ^ j) -
          ∑ a ∈ Icc 1 ⌊U⌋₊, dk r a * (((Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ) : ℝ)) : ℂ)) := by
    rw [hlogU]
    have : ∑ a ∈ Icc 1 ⌊U⌋₊, dk r a * ((⌊Y / (a : ℝ)⌋₊ : ℕ) : ℂ) =
        (Y : ℂ) * ∑ a ∈ Icc 1 ⌊U⌋₊, dk r a / (a : ℂ) -
          ∑ a ∈ Icc 1 ⌊U⌋₊, dk r a * (((Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ) : ℝ)) : ℂ) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      push_cast; ring
    rw [this]; ring
  -- S2
  have hS2 : ∑ b ∈ Icc 1 ⌊V⌋₊, ∑ a ∈ Icc 1 ⌊Y / (b : ℝ)⌋₊, dk r a =
      (Y : ℂ) * ∑ i ∈ range (r + 1), c i * ∑ m ∈ range (i + 1), ((L : ℂ) ^ m * (i.choose m : ℂ) *
        (-1) ^ (i - m) * ((((η * L) ^ (i - m + 1) / ((i - m : ℕ) + 1 : ℝ) + γ (i - m)) : ℝ) : ℂ)) +
      (Y : ℂ) * ∑ i ∈ range (r + 1), c i * ∑ m ∈ range (i + 1), ((L : ℂ) ^ m * (i.choose m : ℂ) *
        (-1) ^ (i - m) * ((e (i - m) : ℝ) : ℂ)) +
      ∑ b ∈ Icc 1 ⌊V⌋₊, E (Y / (b : ℝ)) := by
    have h1 : ∀ b ∈ Icc 1 ⌊V⌋₊, ∑ a ∈ Icc 1 ⌊Y / (b : ℝ)⌋₊, dk r a =
        ((Y / (b : ℝ) : ℝ) : ℂ) * ∑ i ∈ range (r + 1), c i * ((Real.log (Y / (b : ℝ)) : ℝ) : ℂ) ^ i +
          E (Y / (b : ℝ)) := by
      intro b _
      rw [hE, hD, hPc]; ring
    rw [sum_congr rfl h1, sum_add_distrib, expand_S2 r c Y hY0 ⌊V⌋₊, ← hLdef]
    have h2 : ∀ j : ℕ, ((∑ b ∈ Icc 1 ⌊V⌋₊, Real.log b ^ j / b : ℝ) : ℂ) =
        ((((η * L) ^ (j + 1) / ((j : ℕ) + 1 : ℝ) + γ j) : ℝ) : ℂ) + ((e j : ℝ) : ℂ) := by
      intro j
      rw [he j, hlogV]
      push_cast; ring
    simp only [h2, mul_add, sum_add_distrib]
  -- S3
  have hS3 : (∑ a ∈ Icc 1 ⌊U⌋₊, dk r a) * ((⌊V⌋₊ : ℕ) : ℂ) =
      (Y : ℂ) * ∑ i ∈ range (r + 1), c i * (((θ * L : ℝ) : ℂ)) ^ i +
        ((U : ℂ) * Pc (θ * L) * (((⌊V⌋₊ : ℕ) : ℂ) - (V : ℂ)) + E U * ((⌊V⌋₊ : ℕ) : ℂ)) := by
    have hDU : (∑ a ∈ Icc 1 ⌊U⌋₊, dk r a) = (U : ℂ) * Pc (θ * L) + E U := by
      rw [hE, ← hD, hlogU]; ring
    have hYc : (Y : ℂ) = (U : ℂ) * (V : ℂ) := by rw [← hUV]; push_cast; ring
    rw [hDU, hYc, ← hPc]
    ring
  have hEU' : ‖E U‖ ≤ K0 * U ^ (1 - 1 / (r : ℝ)) * W ^ r := by
    have h1 := hEb U hU1
    have h2 : 0 ≤ 1 + Real.log U := by rw [hlogU]; linarith
    have h3 : (1 + Real.log U) ^ r ≤ W ^ r := pow_le_pow_left₀ h2 (by rw [hlogU]; linarith) r
    have h4 : 0 ≤ U ^ (1 - 1 / (r : ℝ)) := Real.rpow_nonneg hU0.le _
    calc ‖E U‖ ≤ K * U ^ (1 - 1 / (r : ℝ)) * (1 + Real.log U) ^ r := h1
      _ ≤ K0 * U ^ (1 - 1 / (r : ℝ)) * (1 + Real.log U) ^ r := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg h2 r)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) h4
      _ ≤ K0 * U ^ (1 - 1 / (r : ℝ)) * W ^ r :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hK00 h4)
  rw [hS1, hS2, hS3]
  set R1 : ℂ := (Y : ℂ) * (∑ a ∈ Icc 1 ⌊U⌋₊, dk r a / (a : ℂ) -
            ∑ j ∈ range (r + 1 + 1), b j * ((Real.log U : ℝ) : ℂ) ^ j) -
          ∑ a ∈ Icc 1 ⌊U⌋₊, dk r a * (((Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ) : ℝ)) : ℂ) with hR1
  set R2a : ℂ := (Y : ℂ) * ∑ i ∈ range (r + 1), c i * ∑ m ∈ range (i + 1), ((L : ℂ) ^ m * (i.choose m : ℂ) *
        (-1) ^ (i - m) * ((e (i - m) : ℝ) : ℂ)) with hR2a
  set R2b : ℂ := ∑ b ∈ Icc 1 ⌊V⌋₊, E (Y / (b : ℝ)) with hR2b
  set R3 : ℂ := (U : ℂ) * Pc (θ * L) * (((⌊V⌋₊ : ℕ) : ℂ) - (V : ℂ)) + E U * ((⌊V⌋₊ : ℕ) : ℂ) with hR3
  -- B1
  have B1 : ‖R1‖ ≤ (C0 + Kc + K0) * U * W ^ r := by
    have hX1 := hb U hU1
    have h2 : 0 ≤ 1 + Real.log U := by rw [hlogU]; linarith
    have h3 : (1 + Real.log U) ^ r ≤ W ^ r := pow_le_pow_left₀ h2 (by rw [hlogU]; linarith) r
    have hUr' : 0 ≤ U ^ (-(1 / (r : ℝ))) := Real.rpow_nonneg hU0.le _
    have hA : ‖(Y : ℂ) * (∑ a ∈ Icc 1 ⌊U⌋₊, dk r a / (a : ℂ) -
        ∑ j ∈ range (r + 1 + 1), b j * ((Real.log U : ℝ) : ℂ) ^ j)‖ ≤ C0 * U * W ^ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
      calc Y * ‖∑ a ∈ Icc 1 ⌊U⌋₊, dk r a / (a : ℂ) -
            ∑ j ∈ range (r + 1 + 1), b j * ((Real.log U : ℝ) : ℂ) ^ j‖
          ≤ Y * (C * U ^ (-(1 / (r : ℝ))) * (1 + Real.log U) ^ r) :=
            mul_le_mul_of_nonneg_left hX1 hY0.le
        _ ≤ Y * (C0 * U ^ (-(1 / (r : ℝ))) * W ^ r) := by
          apply mul_le_mul_of_nonneg_left _ hY0.le
          apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hUr') h3 (pow_nonneg h2 r)
          exact mul_nonneg hC00 hUr'
        _ = C0 * (Y * U ^ (-(1 / (r : ℝ)))) * W ^ r := by ring
        _ = C0 * U * W ^ r := by rw [I2]
    have hB : ‖∑ a ∈ Icc 1 ⌊U⌋₊, dk r a * (((Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ) : ℝ)) : ℂ)‖ ≤
        (Kc + K0) * U * W ^ r := by
      have hfr : ∀ a ∈ Icc 1 ⌊U⌋₊,
          ‖dk r a * (((Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ) : ℝ)) : ℂ)‖ ≤ ‖dk r a‖ := by
        intro a _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hYa : 0 ≤ Y / (a : ℝ) := by positivity
        have f1 := Nat.floor_le hYa
        have f2 := Nat.lt_floor_add_one (Y / (a : ℝ))
        have : |Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        calc ‖dk r a‖ * |Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ)| ≤ ‖dk r a‖ * 1 :=
              mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ = ‖dk r a‖ := mul_one _
      calc ‖∑ a ∈ Icc 1 ⌊U⌋₊, dk r a * (((Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ) : ℝ)) : ℂ)‖
          ≤ ∑ a ∈ Icc 1 ⌊U⌋₊, ‖dk r a * (((Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ) : ℝ)) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a ∈ Icc 1 ⌊U⌋₊, ‖dk r a‖ := sum_le_sum hfr
        _ = ‖∑ a ∈ Icc 1 ⌊U⌋₊, dk r a‖ := sum_norm_dk r _
        _ = ‖(U : ℂ) * Pc (θ * L) + E U‖ := by
          rw [hE, ← hD, hlogU]; congr 1; ring
        _ ≤ U * (Kc * W ^ r) + K0 * U * W ^ r := by
          refine (norm_add_le _ _).trans (add_le_add ?_ hEU)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU0]
          exact mul_le_mul_of_nonneg_left hPcb hU0.le
        _ = (Kc + K0) * U * W ^ r := by ring
    calc ‖R1‖ ≤ ‖(Y : ℂ) * (∑ a ∈ Icc 1 ⌊U⌋₊, dk r a / (a : ℂ) -
            ∑ j ∈ range (r + 1 + 1), b j * ((Real.log U : ℝ) : ℂ) ^ j)‖ +
          ‖∑ a ∈ Icc 1 ⌊U⌋₊, dk r a * (((Y / (a : ℝ) - (⌊Y / (a : ℝ)⌋₊ : ℝ) : ℝ)) : ℂ)‖ :=
            norm_sub_le _ _
      _ ≤ C0 * U * W ^ r + (Kc + K0) * U * W ^ r := add_le_add hA hB
      _ = (C0 + Kc + K0) * U * W ^ r := by ring
  -- B2
  have B2 : ‖R2a‖ ≤ A2 * U * W ^ r := by
    have hej : ∀ j : ℕ, |e j| ≤ |Cj j| * W ^ j / V := by
      intro j
      have h1 := hLS j V hV1
      rw [← he j] at h1
      have h2 : 0 ≤ 1 + Real.log V := by rw [hlogV]; linarith
      have h3 : (1 + Real.log V) ^ j ≤ W ^ j := pow_le_pow_left₀ h2 (by rw [hlogV]; linarith) j
      calc |e j| ≤ Cj j * (1 + Real.log V) ^ j / V := h1
        _ ≤ |Cj j| * W ^ j / V := by
          apply div_le_div_of_nonneg_right _ hV0.le
          exact mul_le_mul (le_abs_self _) h3 (pow_nonneg h2 j) (abs_nonneg _)
    rw [hR2a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
    have hin : ‖∑ i ∈ range (r + 1), c i * ∑ m ∈ range (i + 1), ((L : ℂ) ^ m * (i.choose m : ℂ) *
        (-1) ^ (i - m) * ((e (i - m) : ℝ) : ℂ))‖ ≤ A2 * W ^ r / V := by
      rw [hA2, sum_mul, sum_div]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      have hir : i ≤ r := by simp at hi; omega
      rw [norm_mul]
      have hm : ‖∑ m ∈ range (i + 1), ((L : ℂ) ^ m * (i.choose m : ℂ) * (-1) ^ (i - m) *
          ((e (i - m) : ℝ) : ℂ))‖ ≤ (∑ m ∈ range (i + 1), (i.choose m : ℝ) * |Cj (i - m)|) * W ^ r / V := by
        rw [sum_mul, sum_div]
        refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
        have hmi : m ≤ i := by simp at hm; omega
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hL0, Complex.norm_natCast]
        have hLm : L ^ m ≤ W ^ m := pow_le_pow_left₀ hL0 (by linarith) m
        calc L ^ m * (i.choose m : ℝ) * |e (i - m)|
            ≤ W ^ m * (i.choose m : ℝ) * (|Cj (i - m)| * W ^ (i - m) / V) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hLm (Nat.cast_nonneg _)) (hej (i - m))
                (abs_nonneg _)
              positivity
          _ = (i.choose m : ℝ) * |Cj (i - m)| * (W ^ m * W ^ (i - m)) / V := by ring
          _ = (i.choose m : ℝ) * |Cj (i - m)| * W ^ i / V := by
              rw [← pow_add, Nat.add_sub_cancel' hmi]
          _ ≤ (i.choose m : ℝ) * |Cj (i - m)| * W ^ r / V := by
              apply div_le_div_of_nonneg_right _ hV0.le
              apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 hir)
              positivity
      calc ‖c i‖ * ‖∑ m ∈ range (i + 1), ((L : ℂ) ^ m * (i.choose m : ℂ) * (-1) ^ (i - m) *
            ((e (i - m) : ℝ) : ℂ))‖
          ≤ ‖c i‖ * ((∑ m ∈ range (i + 1), (i.choose m : ℝ) * |Cj (i - m)|) * W ^ r / V) :=
            mul_le_mul_of_nonneg_left hm (norm_nonneg _)
        _ = ‖c i‖ * (∑ m ∈ range (i + 1), (i.choose m : ℝ) * |Cj (i - m)|) * W ^ r / V := by ring
    calc Y * ‖∑ i ∈ range (r + 1), c i * ∑ m ∈ range (i + 1), ((L : ℂ) ^ m * (i.choose m : ℂ) *
          (-1) ^ (i - m) * ((e (i - m) : ℝ) : ℂ))‖ ≤ Y * (A2 * W ^ r / V) :=
          mul_le_mul_of_nonneg_left hin hY0.le
      _ = A2 * (Y / V) * W ^ r := by ring
      _ = A2 * U * W ^ r := by rw [hYV]
  -- B2b
  have B2b : ‖R2b‖ ≤ K0 * Hc * U * W ^ (r + 1) := by
    have hterm : ∀ b ∈ Icc 1 ⌊V⌋₊, ‖E (Y / (b : ℝ))‖ ≤ K0 * W ^ r * U * (1 / (b : ℝ)) := by
      intro b hb
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (mem_Icc.mp hb).1
      have hbV : (b : ℝ) ≤ V := (Nat.le_floor_iff hV0.le).mp (mem_Icc.mp hb).2
      have hb0 : (0 : ℝ) < b := by linarith
      have hYb : 1 ≤ Y / b := by rw [le_div_iff₀ hb0]; linarith
      have hlogYb : Real.log (Y / b) ≤ L := by
        rw [Real.log_div hY0.ne' hb0.ne']; have := Real.log_nonneg hb1; linarith
      have hlogYb0 : 0 ≤ Real.log (Y / b) := Real.log_nonneg hYb
      have h1 := hEb (Y / b) hYb
      have h2 : (Y / b) ^ (1 - 1 / (r : ℝ)) ≤ U * (1 / b) := by
        rw [Real.div_rpow hY0.le hb0.le]
        have hbsplit : (b : ℝ) ^ (1 - 1 / (r : ℝ)) = b / b ^ (1 / (r : ℝ)) := by
          rw [Real.rpow_sub hb0, Real.rpow_one]
        rw [hbsplit, div_div_eq_mul_div]
        have hbr : (b : ℝ) ^ (1 / (r : ℝ)) ≤ V ^ (1 / (r : ℝ)) :=
          Real.rpow_le_rpow hb0.le hbV (by positivity)
        calc Y ^ (1 - 1 / (r : ℝ)) * (b : ℝ) ^ (1 / (r : ℝ)) / b
            ≤ Y ^ (1 - 1 / (r : ℝ)) * V ^ (1 / (r : ℝ)) / b := by
              apply div_le_div_of_nonneg_right _ hb0.le
              exact mul_le_mul_of_nonneg_left hbr (Real.rpow_nonneg hY0.le _)
          _ = U * (1 / b) := by rw [I3]; ring
      have h5 : 0 ≤ (Y / b) ^ (1 - 1 / (r : ℝ)) := Real.rpow_nonneg (by positivity) _
      have h6 : (1 + Real.log (Y / b)) ^ r ≤ W ^ r := pow_le_pow_left₀ (by linarith) (by linarith) r
      calc ‖E (Y / b)‖ ≤ K * (Y / b) ^ (1 - 1 / (r : ℝ)) * (1 + Real.log (Y / b)) ^ r := h1
        _ ≤ K0 * (Y / b) ^ (1 - 1 / (r : ℝ)) * (1 + Real.log (Y / b)) ^ r := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) r)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) h5
        _ ≤ K0 * (U * (1 / b)) * W ^ r := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hK00) h6 (pow_nonneg (by linarith) r)
          positivity
        _ = K0 * W ^ r * U * (1 / (b : ℝ)) := by ring
    have hH0 := harmonic_le (γ 0) (Cj 0) (hLS 0) V hV1
    have hlV : 1 + Real.log V ≤ W := by rw [hlogV]; linarith
    calc ‖R2b‖ ≤ ∑ b ∈ Icc 1 ⌊V⌋₊, ‖E (Y / (b : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ Icc 1 ⌊V⌋₊, K0 * W ^ r * U * (1 / (b : ℝ)) := sum_le_sum hterm
      _ = K0 * W ^ r * U * ∑ b ∈ Icc 1 ⌊V⌋₊, (1 : ℝ) / b := by rw [mul_sum]
      _ ≤ K0 * W ^ r * U * (Hc * (1 + Real.log V)) := by
          apply mul_le_mul_of_nonneg_left hH0; positivity
      _ ≤ K0 * W ^ r * U * (Hc * W) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlV hHc0); positivity
      _ = K0 * Hc * U * W ^ (r + 1) := by ring
  -- B3
  have B3 : ‖R3‖ ≤ (Kc + K0) * U * W ^ r := by
    have hfl1 : ‖((⌊V⌋₊ : ℕ) : ℂ) - (V : ℂ)‖ ≤ 1 := by
      have : ((⌊V⌋₊ : ℕ) : ℂ) - (V : ℂ) = (((⌊V⌋₊ : ℝ) - V : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have f1 := Nat.floor_le hV0.le
      have f2 := Nat.lt_floor_add_one V
      constructor <;> linarith
    have hfl2 : ‖((⌊V⌋₊ : ℕ) : ℂ)‖ ≤ V := by
      rw [Complex.norm_natCast]; exact Nat.floor_le hV0.le
    calc ‖R3‖ ≤ ‖(U : ℂ) * Pc (θ * L) * (((⌊V⌋₊ : ℕ) : ℂ) - (V : ℂ))‖ + ‖E U * ((⌊V⌋₊ : ℕ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ U * (Kc * W ^ r) * 1 + (K0 * U ^ (1 - 1 / (r : ℝ)) * W ^ r) * V := by
        apply add_le_add
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU0]
          apply mul_le_mul (mul_le_mul_of_nonneg_left hPcb hU0.le) hfl1 (norm_nonneg _)
          exact mul_nonneg hU0.le (mul_nonneg hKc0 (by positivity))
        · rw [norm_mul]
          apply mul_le_mul hEU' hfl2 (norm_nonneg _)
          exact mul_nonneg (mul_nonneg hK00 (Real.rpow_nonneg hU0.le _)) (by positivity)
      _ = U * Kc * W ^ r + K0 * W ^ r * (U ^ (1 - 1 / (r : ℝ)) * V) := by ring
      _ = (Kc + K0) * U * W ^ r := by rw [I4]; ring
  -- assembly
  have hid : (Y : ℂ) * ∑ j ∈ range (r + 1 + 1), b j * ((θ * L : ℝ) : ℂ) ^ j + R1 +
      ((Y : ℂ) * ∑ i ∈ range (r + 1), c i * ∑ m ∈ range (i + 1), ((L : ℂ) ^ m * (i.choose m : ℂ) *
        (-1) ^ (i - m) * ((((η * L) ^ (i - m + 1) / ((i - m : ℕ) + 1 : ℝ) + γ (i - m)) : ℝ) : ℂ)) +
        R2a + R2b) -
      ((Y : ℂ) * ∑ i ∈ range (r + 1), c i * (((θ * L : ℝ) : ℂ)) ^ i + R3) - (Y : ℂ) * Qf L =
      R1 + R2a + R2b - R3 := by
    simp only [hQf]; ring
  rw [hid]
  have hWr : W ^ r ≤ W ^ (r + 1) := pow_le_pow_right₀ hW1 (Nat.le_succ r)
  have hUW : U * W ^ r ≤ U * W ^ (r + 1) := mul_le_mul_of_nonneg_left hWr hU0.le
  have e1 : (C0 + Kc + K0) * U * W ^ r ≤ (C0 + Kc + K0) * U * W ^ (r + 1) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hUW (by linarith)
  have e2 : A2 * U * W ^ r ≤ A2 * U * W ^ (r + 1) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hUW hA20
  have e3 : (Kc + K0) * U * W ^ r ≤ (Kc + K0) * U * W ^ (r + 1) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hUW (by linarith)
  have n1 := norm_sub_le (R1 + R2a + R2b) R3
  have n2 := norm_add_le (R1 + R2a) R2b
  have n3 := norm_add_le R1 R2a
  nlinarith [B1, B2, B2b, B3, e1, e2, e3, n1, n2, n3]

theorem base : ∃ (c : ℕ → ℂ) (K : ℝ), TitchPlan.PolyApprox 1 c K := by
  obtain ⟨c, hc0, hc1⟩ : ∃ c : ℕ → ℂ, c 0 = 1 ∧ c 1 = 0 := ⟨fun j => if j = 0 then 1 else 0, rfl, rfl⟩
  refine ⟨c, 1, ?_⟩
  intro Y hY
  have hs : ∑ N ∈ Icc 1 ⌊Y⌋₊, dk 1 N = ((⌊Y⌋₊ : ℕ) : ℂ) := by
    rw [sum_congr rfl (fun N hN => dk_one N (by have := (mem_Icc.mp hN).1; omega))]
    simp
  have hcs : ∑ j ∈ range (1 + 1), c j * ((Real.log Y : ℝ) : ℂ) ^ j = 1 := by
    simp [Finset.sum_range_succ, hc0, hc1]
  rw [hs, hcs, mul_one]
  have hexp : Y ^ (1 - 1 / ((1 : ℕ) : ℝ)) = 1 := by norm_num
  rw [hexp, pow_one, one_mul, one_mul]
  have : ((⌊Y⌋₊ : ℕ) : ℂ) - (Y : ℂ) = (((⌊Y⌋₊ : ℝ) - Y : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have f1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ Y)
  have f2 := Nat.lt_floor_add_one Y
  have f3 := Real.log_nonneg hY
  constructor <;> linarith

/-- Node n17: `TitchPlan.SomePoly` from n21 (`Hyperbola`), n22 (`LogSum`), n23 (`PartialSum`). -/
theorem somePoly_of (hH : TitchPlan.Hyperbola) (hL : TitchPlan.LogSum) (hP : TitchPlan.PartialSum) :
    TitchPlan.SomePoly := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ r hr ih =>
    obtain ⟨c, K, hcK⟩ := ih
    exact step hH hL hP r hr c K hcK

end T1326Some
