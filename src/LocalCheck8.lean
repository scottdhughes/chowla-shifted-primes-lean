import MobPins
/-! Local check (not a submission): MobPins.LiveBands. -/
namespace LocalLB

theorem ev (a M : ℝ) (ha : 0 < a) : ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → M ≤ L ^ a := by
  refine ⟨max 1 (|M| ^ a⁻¹), le_max_left _ _, fun L hL => ?_⟩
  have h1 : |M| ^ a⁻¹ ≤ L := le_trans (le_max_right _ _) hL
  have h2 := Real.rpow_le_rpow (by positivity) h1 ha.le
  rw [Real.rpow_inv_rpow (abs_nonneg M) ha.ne'] at h2
  exact le_trans (le_abs_self M) h2

theorem bertrand (c w : ℝ) (hc : 2 ≤ c) (hw : 1 ≤ w) :
    ∃ p : ℕ, p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w) := by
  have he : 2 ≤ Real.exp w := by
    have := Real.add_one_le_exp w; linarith
  set n := ⌊Real.exp w⌋₊ with hn
  have hn2 : 2 ≤ n := by
    rw [hn]; exact Nat.le_floor (by exact_mod_cast he)
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, ?_, ?_⟩
  · have := (Nat.floor_lt (Real.exp_pos w).le).1 hnp
    exact this
  · have hfl : (n : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
    have hp2' : (p : ℝ) ≤ 2 * Real.exp w := by
      have : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp2
      linarith
    have h2w : Real.exp (2 * w) = Real.exp w * Real.exp w := by rw [two_mul, Real.exp_add]
    have hcw : Real.exp (2 * w) ≤ Real.exp (c * w) := Real.exp_le_exp.2 (by nlinarith)
    have : 2 * Real.exp w ≤ Real.exp w * Real.exp w := by nlinarith
    linarith

theorem liveBands : MobPins.LiveBands := by
  intro c κ θ θ' hc hκ hκθ hθθ' K0 Cflat δ B hδ
  have h8c : 1 ≤ 8 * c := by linarith
  obtain ⟨LA, hLA1, hA⟩ := ev (θ - κ) (c * (8 * c) ^ K0) (by linarith)
  obtain ⟨LB, hLB1, hB⟩ := ev (θ' - θ) (δ ^ (-θ')) (by linarith)
  obtain ⟨LC, hLC1, hC⟩ := ev (κ / 2) (|Cflat| * |Real.log B| + 2 * |Cflat| / κ + 1) (by linarith)
  set L1 := max (max LA LB) (max LC (max 1 (1 / δ))) with hL1
  refine ⟨Real.exp L1, fun x hx => ?_⟩
  have hLx : L1 ≤ Real.log x := by
    rw [← Real.log_exp L1]; exact Real.log_le_log (Real.exp_pos _) hx
  set L := Real.log x with hLdef
  have hLA : LA ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLx
  have hLB : LB ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLx
  have hLC : LC ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLx
  have hL1' : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLx
  have hLd : 1 / δ ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLx
  have hL0 : 0 < L := by linarith
  have hδL : 1 ≤ δ * L := by
    have := mul_le_mul_of_nonneg_left hLd hδ.le
    rwa [mul_one_div_cancel hδ.ne'] at this
  have hLk1 : 1 ≤ L ^ κ := Real.one_le_rpow hL1' hκ.le
  -- (A): c (8c)^K0 L^κ ≤ L^θ
  have hAθ : c * (8 * c) ^ K0 * L ^ κ ≤ L ^ θ := by
    have h := mul_le_mul_of_nonneg_right (hA L hLA) (Real.rpow_nonneg hL0.le κ)
    rwa [← Real.rpow_add hL0, sub_add_cancel] at h
  -- (B): L^θ ≤ (δ L)^θ'
  have hBθ : L ^ θ ≤ (δ * L) ^ θ' := by
    have h := mul_le_mul_of_nonneg_left (hB L hLB) (Real.rpow_nonneg hL0.le θ)
    rw [← Real.rpow_add hL0, add_sub_cancel] at h
    rw [Real.mul_rpow hδ.le hL0.le]
    have hone : δ ^ θ' * δ ^ (-θ') = 1 := by rw [← Real.rpow_add hδ]; simp
    calc L ^ θ = δ ^ θ' * (L ^ θ * δ ^ (-θ')) := by
          rw [mul_comm (L ^ θ), ← mul_assoc, hone, one_mul]
      _ ≤ δ ^ θ' * L ^ θ' := by gcongr
  refine ⟨fun i hi => ?_, fun t ht hfit x' hx'1 hx'2 => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hpow : (8 * c) ^ i ≤ (8 * c) ^ K0 := pow_le_pow_right₀ h8c hi.le
    calc c * (L ^ κ * (8 * c) ^ i) = c * (8 * c) ^ i * L ^ κ := by ring
      _ ≤ c * (8 * c) ^ K0 * L ^ κ := by gcongr
      _ ≤ L ^ θ := hAθ
  · intro i j hij
    have hlt : t i < t j := ht (by rw [Fin.lt_def]; omega)
    have hpow : (8 * c) ^ (t i + 1) ≤ (8 * c) ^ t j := pow_le_pow_right₀ h8c hlt
    calc 8 * c * (L ^ κ * (8 * c) ^ t i) = L ^ κ * (8 * c) ^ (t i + 1) := by ring
      _ ≤ L ^ κ * (8 * c) ^ t j := by gcongr
  · intro i
    have hw : L ^ κ ≤ L ^ κ * (8 * c) ^ t i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ h8c)
    refine le_trans ?_ hw
    have hlx' : 1 ≤ Real.log x' := le_trans hδL hx'1
    have hll0 : 0 ≤ Real.log (Real.log x') := Real.log_nonneg hlx'
    have hBpos : 0 < B * L := lt_of_lt_of_le (by linarith) hx'2
    have hll : Real.log (Real.log x') ≤ Real.log B + Real.log L := by
      have hB0 : 0 < B := by
        by_contra hneg; push_neg at hneg; nlinarith
      rw [← Real.log_mul hB0.ne' hL0.ne']
      exact Real.log_le_log (by linarith) hx'2
    have hlogL : Real.log L ≤ L ^ (κ / 2) / (κ / 2) := Real.log_le_rpow_div hL0.le (by linarith)
    set u := L ^ (κ / 2) with hu
    have hu1 : |Cflat| * |Real.log B| + 2 * |Cflat| / κ + 1 ≤ u := hC L hLC
    have hsq : L ^ κ = u * u := by rw [hu, ← Real.rpow_add hL0]; ring_nf
    have hupos : 1 ≤ u := by
      have : 0 ≤ |Cflat| * |Real.log B| + 2 * |Cflat| / κ := by positivity
      linarith
    have hc1 : Cflat * Real.log (Real.log x') ≤ |Cflat| * (|Real.log B| + u / (κ / 2)) := by
      calc Cflat * Real.log (Real.log x') ≤ |Cflat| * Real.log (Real.log x') :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hll0
        _ ≤ |Cflat| * (|Real.log B| + u / (κ / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have := le_abs_self (Real.log B)
            linarith
    rw [hsq]
    have hk : |Cflat| * (|Real.log B| + u / (κ / 2)) = |Cflat| * |Real.log B| + (2 * |Cflat| / κ) * u := by
      field_simp
    rw [hk] at hc1
    have h2 : |Cflat| * |Real.log B| + (2 * |Cflat| / κ) * u ≤ (|Cflat| * |Real.log B| + 2 * |Cflat| / κ) * u := by
      have : 0 ≤ |Cflat| * |Real.log B| := by positivity
      nlinarith
    nlinarith
  · intro i
    have hlx' : δ * L ≤ Real.log x' := hx'1
    calc c * (L ^ κ * (8 * c) ^ t i) ≤ L ^ θ := hfit i
      _ ≤ (δ * L) ^ θ' := hBθ
      _ ≤ Real.log x' ^ θ' := Real.rpow_le_rpow (by positivity) hlx' (by linarith)
  · intro i
    apply bertrand c _ hc
    exact le_trans hLk1 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ h8c))

end LocalLB
