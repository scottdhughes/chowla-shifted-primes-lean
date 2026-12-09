import NP1349A

/-!
# unit: `DkPlan.NonPrinc` from `DkPlan.S2a`

* `orth`: orthogonality of the Dirichlet characters mod `e` at `h` (a unit mod `e`), with the congruence written
 as `(e : ℤ) ∣ N − h`.
* `De_expand`: `φ(e) D(e) = ∑_{χ ≠ 1} conj χ(h) ∑_{N ∈ I} 1[(N,|h|)=1] χ(N) d_k(N)` for `(e, |h|) = 1`.
* `ival_bound`: S2a's bound at the two ends of `I = (h⁺, ⌊x⌋ + h]` gives the bound for the sum over `I`.
* `nonPrinc`: `DkPlan.S2a → DkPlan.NonPrinc`, with `C = 4 max(C_k, 0) |h|` and `x0 = |h| + 1`.
-/

open Finset

namespace NP1349

theorem unit_of_cop (e : ℕ) [NeZero e] (h : ℤ) (hcop : Nat.Coprime e h.natAbs) :
    IsUnit (h : ZMod e) := by
  have hn : IsUnit ((h.natAbs : ℕ) : ZMod e) := (ZMod.isUnit_iff_coprime h.natAbs e).mpr hcop.symm
  rcases Int.natAbs_eq h with hpos | hneg
  · rw [hpos]; simpa using hn
  · rw [hneg]; simpa using hn.neg

theorem orth (e : ℕ) [NeZero e] (h : ℤ) (hcop : Nat.Coprime e h.natAbs) (N : ℕ) :
    ∑ χ : DirichletCharacter ℂ e, star (χ (h : ZMod e)) * χ (N : ZMod e) =
      if (e : ℤ) ∣ (N : ℤ) - h then (e.totient : ℂ) else 0 := by
  obtain ⟨u, hu⟩ := unit_of_cop e h hcop
  have hcong : ((h : ZMod e) = (N : ZMod e)) ↔ (e : ℤ) ∣ (N : ℤ) - h := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast]
  rw [← hu]
  have hi (χ : DirichletCharacter ℂ e) : star (χ (u : ZMod e)) = χ (u : ZMod e)⁻¹ := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [hi]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit, hu]
  by_cases hc : (e : ℤ) ∣ (N : ℤ) - h
  · rw [if_pos hc, if_pos (hcong.mpr hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (hcong.mp h'))]

open Classical in
theorem De_expand (k : ℕ) (h : ℤ) (x : ℝ) (e : ℕ) [NeZero e] (hcop : Nat.Coprime e h.natAbs) :
    (e.totient : ℂ) * DkPlan.De k h x e =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ e)).erase 1, star (χ (h : ZMod e)) *
        ∑ N ∈ DkPlan.Ival x h, (if Nat.Coprime N h.natAbs then χ (N : ZMod e) else 0) * Titch.dk k N := by
  have hphi : (e.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne e))).ne'
  have hA : (e.totient : ℂ) * DkPlan.Ae k h x e =
      ∑ χ : DirichletCharacter ℂ e, star (χ (h : ZMod e)) *
        ∑ N ∈ DkPlan.Ival x h, (if Nat.Coprime N h.natAbs then χ (N : ZMod e) else 0) * Titch.dk k N := by
    have rhs : ∑ χ : DirichletCharacter ℂ e, star (χ (h : ZMod e)) *
          ∑ N ∈ DkPlan.Ival x h, (if Nat.Coprime N h.natAbs then χ (N : ZMod e) else 0) * Titch.dk k N =
        ∑ N ∈ DkPlan.Ival x h, ∑ χ : DirichletCharacter ℂ e, star (χ (h : ZMod e)) *
          ((if Nat.Coprime N h.natAbs then χ (N : ZMod e) else 0) * Titch.dk k N) := by
      simp_rw [mul_sum]
      exact sum_comm
    rw [rhs]
    unfold DkPlan.Ae
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro N _
    by_cases hc : Nat.Coprime N h.natAbs
    · have ho := orth e h hcop N
      calc (e.totient : ℂ) *
            (if Nat.Coprime N h.natAbs ∧ (e : ℤ) ∣ (N : ℤ) - h then Titch.dk k N else 0)
          = (if (e : ℤ) ∣ (N : ℤ) - h then (e.totient : ℂ) else 0) * Titch.dk k N := by
            by_cases hd : (e : ℤ) ∣ (N : ℤ) - h
            · rw [if_pos ⟨hc, hd⟩, if_pos hd, mul_comm]
            · rw [if_neg (fun h' => hd h'.2), if_neg hd]
              ring
        _ = (∑ χ : DirichletCharacter ℂ e, star (χ (h : ZMod e)) * χ (N : ZMod e)) * Titch.dk k N := by
            rw [ho]
        _ = _ := by
            rw [sum_mul]
            apply sum_congr rfl
            intro χ _
            rw [if_pos hc]
            ring
    · rw [if_neg (fun h' => hc h'.1), mul_zero]
      symm
      apply sum_eq_zero
      intro χ _
      rw [if_neg hc]
      ring
  have hu := unit_of_cop e h hcop
  have h1 : star ((1 : DirichletCharacter ℂ e) (h : ZMod e)) *
        ∑ N ∈ DkPlan.Ival x h,
          (if Nat.Coprime N h.natAbs then (1 : DirichletCharacter ℂ e) (N : ZMod e) else 0) * Titch.dk k N =
      DkPlan.Be k h x e := by
    rw [MulChar.one_apply hu, star_one, one_mul]
    unfold DkPlan.Be
    rw [sum_filter]
    apply sum_congr rfl
    intro N _
    by_cases hc : Nat.Coprime N h.natAbs
    · by_cases hce : Nat.Coprime N e
      · have hNu : IsUnit (N : ZMod e) := (ZMod.isUnit_iff_coprime N e).mpr hce
        rw [if_pos hc, MulChar.one_apply hNu, one_mul, if_pos (Nat.Coprime.mul_right hc hce)]
      · have hNu : ¬ IsUnit (N : ZMod e) := fun h' => hce ((ZMod.isUnit_iff_coprime N e).mp h')
        rw [if_pos hc, MulChar.map_nonunit _ hNu, zero_mul,
          if_neg (fun h' => hce (Nat.coprime_mul_iff_right.mp h').2)]
    · rw [if_neg hc, zero_mul, if_neg (fun h' => hc (Nat.coprime_mul_iff_right.mp h').1)]
  have hsplit := add_sum_erase (univ : Finset (DirichletCharacter ℂ e))
    (fun χ : DirichletCharacter ℂ e => star (χ (h : ZMod e)) *
      ∑ N ∈ DkPlan.Ival x h, (if Nat.Coprime N h.natAbs then χ (N : ZMod e) else 0) * Titch.dk k N)
    (mem_univ (1 : DirichletCharacter ℂ e))
  beta_reduce at hsplit
  have hB : (e.totient : ℂ) * (DkPlan.Be k h x e / (e.totient : ℂ)) = DkPlan.Be k h x e := by
    field_simp
  unfold DkPlan.De
  rw [mul_sub, hA, ← hsplit, h1, hB]
  ring

theorem ival_bound (k : ℕ) (hk : 1 ≤ k) (h : ℤ) (C : ℝ)
    (hC : ∀ (ψ : ℕ → ℂ) (q X : ℝ),
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ψ (m * n) = ψ m * ψ n) → (∀ n : ℕ, ‖ψ n‖ ≤ 1) → 1 ≤ q →
      (∀ Y : ℝ, ‖∑ n ∈ Icc 1 ⌊Y⌋₊, ψ n‖ ≤ q) → 1 ≤ X →
      ‖∑ N ∈ Icc 1 ⌊X⌋₊, ψ N * Titch.dk k N‖ ≤
        C * q * X ^ (1 - 1 / (k : ℝ)) * (1 + Real.log X) ^ (k - 1))
    (ψ : ℕ → ℂ) (q : ℝ) (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ψ (m * n) = ψ m * ψ n)
    (hn : ∀ n : ℕ, ‖ψ n‖ ≤ 1) (hq : 1 ≤ q) (hps : ∀ Y : ℝ, ‖∑ n ∈ Icc 1 ⌊Y⌋₊, ψ n‖ ≤ q)
    (x : ℝ) (hx : (h.natAbs : ℝ) + 1 ≤ x) :
    ‖∑ N ∈ DkPlan.Ival x h, ψ N * Titch.dk k N‖ ≤
      2 * max C 0 * q * (2 * x) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log (2 * x)) ^ (k - 1) := by
  have hH0 : (0 : ℝ) ≤ h.natAbs := Nat.cast_nonneg _
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hk1
  have hL2 : 0 ≤ 1 + Real.log (2 * x) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * x)
    linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hq0 : 0 ≤ q := by linarith
  set G : ℝ := max C 0 * q * (2 * x) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log (2 * x)) ^ (k - 1) with hG
  have hG0 : 0 ≤ G := by
    have : 0 ≤ (2 * x) ^ (1 - 1 / (k : ℝ)) := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ (1 + Real.log (2 * x)) ^ (k - 1) := pow_nonneg hL2 _
    positivity
  have hpart : ∀ Y : ℕ, (Y : ℝ) ≤ 2 * x → ‖∑ N ∈ Icc 1 Y, ψ N * Titch.dk k N‖ ≤ G := by
    intro Y hY
    rcases Nat.eq_zero_or_pos Y with h0 | hpos
    · subst h0
      simpa using hG0
    · have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hpos
      have hb := hC ψ q Y hmul hn hq hps hY1
      rw [Nat.floor_natCast] at hb
      refine hb.trans ?_
      have hlogY : 0 ≤ 1 + Real.log Y := by
        have := Real.log_nonneg hY1
        linarith
      have h1 : (Y : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ (2 * x) ^ (1 - 1 / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hY ha
      have h2 : (1 + Real.log Y) ^ (k - 1) ≤ (1 + Real.log (2 * x)) ^ (k - 1) := by
        apply pow_le_pow_left₀ hlogY
        have := Real.log_le_log (by positivity) hY
        linarith
      have hYa : 0 ≤ (Y : ℝ) ^ (1 - 1 / (k : ℝ)) := Real.rpow_nonneg (by positivity) _
      have hlY : 0 ≤ (1 + Real.log Y) ^ (k - 1) := pow_nonneg hlogY _
      calc C * q * (Y : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log Y) ^ (k - 1)
          ≤ max C 0 * q * (Y : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log Y) ^ (k - 1) := by
            have h3 := le_max_left C 0
            have h4 : 0 ≤ q * (Y : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log Y) ^ (k - 1) := by positivity
            have := mul_le_mul_of_nonneg_right h3 h4
            calc C * q * (Y : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log Y) ^ (k - 1)
                = C * (q * (Y : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log Y) ^ (k - 1)) := by ring
              _ ≤ max C 0 * (q * (Y : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log Y) ^ (k - 1)) := this
              _ = max C 0 * q * (Y : ℝ) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log Y) ^ (k - 1) := by ring
        _ ≤ G := by
            rw [hG]
            apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 hlY (by positivity)
  have hfl : h.natAbs + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hx)
  have hJ : (((⌊x⌋₊ : ℤ) + h).toNat : ℤ) = (⌊x⌋₊ : ℤ) + h := Int.toNat_of_nonneg (by omega)
  have haJ : h.toNat ≤ ((⌊x⌋₊ : ℤ) + h).toNat := by omega
  have hJ2x : ((((⌊x⌋₊ : ℤ) + h).toNat : ℕ) : ℝ) ≤ 2 * x := by
    have e1 : ((((⌊x⌋₊ : ℤ) + h).toNat : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) + (h : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hJ
      push_cast at this
      exact this
    rw [e1]
    have : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have : (h : ℝ) ≤ (h.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact le_abs_self _
    linarith
  have ha2x : ((h.toNat : ℕ) : ℝ) ≤ 2 * x := by
    have : h.toNat ≤ h.natAbs := by omega
    have : ((h.toNat : ℕ) : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast this
    linarith
  have e0 : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n => by
    rw [← Icc_add_one_left_eq_Ioc, zero_add]
  have hsplit : ∑ N ∈ DkPlan.Ival x h, ψ N * Titch.dk k N =
      ∑ N ∈ Icc 1 (((⌊x⌋₊ : ℤ) + h).toNat), ψ N * Titch.dk k N -
        ∑ N ∈ Icc 1 h.toNat, ψ N * Titch.dk k N := by
    unfold DkPlan.Ival
    have hc := sum_Ioc_consecutive (fun N => ψ N * Titch.dk k N) (Nat.zero_le h.toNat) haJ
    rw [e0, e0, ← hc]
    ring
  rw [hsplit]
  calc ‖∑ N ∈ Icc 1 (((⌊x⌋₊ : ℤ) + h).toNat), ψ N * Titch.dk k N -
        ∑ N ∈ Icc 1 h.toNat, ψ N * Titch.dk k N‖
      ≤ ‖∑ N ∈ Icc 1 (((⌊x⌋₊ : ℤ) + h).toNat), ψ N * Titch.dk k N‖ +
        ‖∑ N ∈ Icc 1 h.toNat, ψ N * Titch.dk k N‖ := norm_sub_le _ _
    _ ≤ G + G := add_le_add (hpart _ hJ2x) (hpart _ ha2x)
    _ = 2 * max C 0 * q * (2 * x) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log (2 * x)) ^ (k - 1) := by
        rw [hG]
        ring

theorem nonPrinc (hS : DkPlan.S2a) : DkPlan.NonPrinc := by
  classical
  intro k h hk hh
  obtain ⟨C, hC⟩ := hS k hk
  have hH : 0 < h.natAbs := Int.natAbs_pos.mpr hh
  refine ⟨4 * max C 0 * h.natAbs, h.natAbs + 1, ?_⟩
  intro x w hx _hw _hhw
  have hH0 : (0 : ℝ) ≤ h.natAbs := Nat.cast_nonneg _
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hL2 : 0 ≤ 1 + Real.log (2 * x) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * x)
    linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  set B : ℝ := 2 * max C 0 * h.natAbs * (2 * x) ^ (1 - 1 / (k : ℝ)) * (1 + Real.log (2 * x)) ^ (k - 1)
    with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ (2 * x) ^ (1 - 1 / (k : ℝ)) := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ (1 + Real.log (2 * x)) ^ (k - 1) := pow_nonneg hL2 _
    positivity
  have hPprime : ∀ q ∈ DkPlan.PP w h, Nat.Prime q ∧ ¬ ((q : ℤ) ∣ h) := by
    intro q hq
    unfold DkPlan.PP at hq
    simp only [mem_filter] at hq
    exact ⟨hq.1.2, hq.2⟩
  have hcopP : Nat.Coprime (DkPlan.Pw w h) h.natAbs := by
    unfold DkPlan.Pw
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨hqp, hqh⟩ := hPprime q hq
    rw [Nat.Prime.coprime_iff_not_dvd hqp]
    intro hd
    exact hqh (Int.natCast_dvd.mpr hd)
  -- the bound for one `e ∣ P`
  have hDe : ∀ e ∈ (DkPlan.Pw w h).divisors, ‖DkPlan.De k h x e‖ ≤ B * e := by
    intro e he
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    have : NeZero e := ⟨he0⟩
    have hcop : Nat.Coprime e h.natAbs :=
      Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors he) hcopP
    have hexp := De_expand k h x e hcop
    have hSchi : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ e)).erase 1,
        ‖star (χ (h : ZMod e)) * ∑ N ∈ DkPlan.Ival x h,
          (if Nat.Coprime N h.natAbs then χ (N : ZMod e) else 0) * Titch.dk k N‖ ≤ B * e := by
      intro χ hχ
      have hχ1 : χ ≠ 1 := (mem_erase.mp hχ).1
      rw [norm_mul, norm_star]
      have hc1 : ‖χ (h : ZMod e)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hq1 : (1 : ℝ) ≤ (h.natAbs : ℝ) * (e : ℝ) := by
        have h1 : (1 : ℝ) ≤ h.natAbs := by exact_mod_cast hH
        have h2 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.pos_of_ne_zero he0
        nlinarith
      have hb := ival_bound k hk h C hC
        (fun n => if Nat.Coprime n h.natAbs then χ (n : ZMod e) else 0)
        ((h.natAbs : ℝ) * (e : ℝ))
        (by
          intro m n _ _
          by_cases hm : Nat.Coprime m h.natAbs
          · by_cases hn : Nat.Coprime n h.natAbs
            · simp only [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩), if_pos hm, if_pos hn, Nat.cast_mul, map_mul]
            · simp only [if_neg (fun h' => hn (Nat.coprime_mul_iff_left.mp h').2), if_neg hn, mul_zero]
          · simp only [if_neg (fun h' => hm (Nat.coprime_mul_iff_left.mp h').1), if_neg hm, zero_mul])
        (by
          intro n
          by_cases hn : Nat.Coprime n h.natAbs
          · simp only [if_pos hn]
            exact DirichletCharacter.norm_le_one χ _
          · simp only [if_neg hn, norm_zero]
            exact zero_le_one)
        hq1
        (fun Y => masked_psum e χ hχ1 h.natAbs hH.ne' ⌊Y⌋₊)
        x hx
      calc ‖χ (h : ZMod e)‖ * ‖∑ N ∈ DkPlan.Ival x h,
            (if Nat.Coprime N h.natAbs then χ (N : ZMod e) else 0) * Titch.dk k N‖
          ≤ 1 * (2 * max C 0 * ((h.natAbs : ℝ) * (e : ℝ)) * (2 * x) ^ (1 - 1 / (k : ℝ)) *
              (1 + Real.log (2 * x)) ^ (k - 1)) := mul_le_mul hc1 hb (norm_nonneg _) zero_le_one
        _ = B * e := by
            rw [hB]
            ring
    have hphi_pos : (0 : ℝ) < e.totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero he0)
    have hcard : (((univ : Finset (DirichletCharacter ℂ e)).erase 1).card : ℝ) ≤ e.totient := by
      have h1 : ((univ : Finset (DirichletCharacter ℂ e)).erase 1).card ≤
          (univ : Finset (DirichletCharacter ℂ e)).card := card_erase_le
      have h2 : (univ : Finset (DirichletCharacter ℂ e)).card = e.totient := by
        rw [card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ e]
      rw [h2] at h1
      exact_mod_cast h1
    have hnorm : (e.totient : ℝ) * ‖DkPlan.De k h x e‖ ≤ (e.totient : ℝ) * (B * e) := by
      have hn1 : ‖(e.totient : ℂ) * DkPlan.De k h x e‖ = (e.totient : ℝ) * ‖DkPlan.De k h x e‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [← hn1, hexp]
      calc _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ e)).erase 1,
              ‖star (χ (h : ZMod e)) * ∑ N ∈ DkPlan.Ival x h,
                (if Nat.Coprime N h.natAbs then χ (N : ZMod e) else 0) * Titch.dk k N‖ :=
            norm_sum_le _ _
        _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ e)).erase 1, B * e := sum_le_sum hSchi
        _ = (((univ : Finset (DirichletCharacter ℂ e)).erase 1).card : ℝ) * (B * e) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (e.totient : ℝ) * (B * e) := by
            apply mul_le_mul_of_nonneg_right hcard
            positivity
    exact le_of_mul_le_mul_left hnorm hphi_pos
  -- the sum over `e ≤ E0`
  have hE0 : 0 ≤ DkPlan.E0 k x := Real.rpow_nonneg hx0.le _
  have hsumF : ∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x), (e : ℝ) ≤
      DkPlan.E0 k x * DkPlan.E0 k x := by
    calc ∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x), (e : ℝ)
        ≤ ∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x),
            DkPlan.E0 k x := sum_le_sum (fun e he => (mem_filter.mp he).2)
      _ = (((DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x)).card : ℝ) *
            DkPlan.E0 k x := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ DkPlan.E0 k x * DkPlan.E0 k x := by
          apply mul_le_mul_of_nonneg_right _ hE0
          have hsub : (DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x) ⊆
              Icc 1 ⌊DkPlan.E0 k x⌋₊ := by
            intro e he
            rw [mem_filter] at he
            rw [mem_Icc]
            exact ⟨Nat.pos_of_mem_divisors he.1, Nat.le_floor he.2⟩
          have hc := card_le_card hsub
          rw [Nat.card_Icc] at hc
          have hc' : ((DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x)).card ≤
              ⌊DkPlan.E0 k x⌋₊ := by omega
          calc (((DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x)).card : ℝ)
              ≤ (⌊DkPlan.E0 k x⌋₊ : ℝ) := by exact_mod_cast hc'
            _ ≤ DkPlan.E0 k x := Nat.floor_le hE0
  have hE0sq : DkPlan.E0 k x * DkPlan.E0 k x = x ^ (1 / (2 * (k : ℝ))) := by
    unfold DkPlan.E0
    rw [← Real.rpow_add hx0]
    congr 1
    field_simp
    ring
  calc ‖∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x),
          ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.De k h x e‖
      ≤ ∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x),
          ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.De k h x e‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x), B * e := by
        apply sum_le_sum
        intro e he
        rw [norm_mul]
        have hmu : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        calc ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ * ‖DkPlan.De k h x e‖ ≤ 1 * (B * e) :=
              mul_le_mul hmu (hDe e (mem_filter.mp he).1) (norm_nonneg _) zero_le_one
          _ = B * e := one_mul _
    _ = B * ∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => (e : ℝ) ≤ DkPlan.E0 k x), (e : ℝ) := by
        rw [mul_sum]
    _ ≤ B * x ^ (1 / (2 * (k : ℝ))) := by
        rw [← hE0sq]
        exact mul_le_mul_of_nonneg_left hsumF hB0
    _ ≤ 4 * max C 0 * h.natAbs * x ^ (1 - 1 / (2 * (k : ℝ))) * (1 + Real.log (2 * x)) ^ (k - 1) := by
        have h2a : (2 : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ 2 := by
          calc (2 : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ 2 ^ (1 : ℝ) := by
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                have : 0 ≤ 1 / (k : ℝ) := by positivity
                linarith
            _ = 2 := Real.rpow_one 2
        have hxe : x ^ (1 - 1 / (k : ℝ)) * x ^ (1 / (2 * (k : ℝ))) = x ^ (1 - 1 / (2 * (k : ℝ))) := by
          rw [← Real.rpow_add hx0]
          congr 1
          field_simp
          ring
        have hmr : (2 * x) ^ (1 - 1 / (k : ℝ)) = (2 : ℝ) ^ (1 - 1 / (k : ℝ)) * x ^ (1 - 1 / (k : ℝ)) :=
          Real.mul_rpow (by norm_num) hx0.le
        rw [hB, hmr]
        have hxa : 0 ≤ x ^ (1 - 1 / (2 * (k : ℝ))) := Real.rpow_nonneg hx0.le _
        have hLk : 0 ≤ (1 + Real.log (2 * x)) ^ (k - 1) := pow_nonneg hL2 _
        calc 2 * max C 0 * (h.natAbs : ℝ) * ((2 : ℝ) ^ (1 - 1 / (k : ℝ)) * x ^ (1 - 1 / (k : ℝ))) *
              (1 + Real.log (2 * x)) ^ (k - 1) * x ^ (1 / (2 * (k : ℝ)))
            = 2 * max C 0 * (h.natAbs : ℝ) * (2 : ℝ) ^ (1 - 1 / (k : ℝ)) *
                (x ^ (1 - 1 / (k : ℝ)) * x ^ (1 / (2 * (k : ℝ)))) *
                (1 + Real.log (2 * x)) ^ (k - 1) := by ring
          _ = 2 * max C 0 * (h.natAbs : ℝ) * (2 : ℝ) ^ (1 - 1 / (k : ℝ)) *
                x ^ (1 - 1 / (2 * (k : ℝ))) * (1 + Real.log (2 * x)) ^ (k - 1) := by rw [hxe]
          _ ≤ 2 * max C 0 * (h.natAbs : ℝ) * 2 * x ^ (1 - 1 / (2 * (k : ℝ))) *
                (1 + Real.log (2 * x)) ^ (k - 1) := by
              have h5 : 0 ≤ 2 * max C 0 * (h.natAbs : ℝ) := by positivity
              have h6 := mul_le_mul_of_nonneg_left h2a h5
              have h7 := mul_le_mul_of_nonneg_right h6 hxa
              exact mul_le_mul_of_nonneg_right h7 hLk
          _ = 4 * max C 0 * (h.natAbs : ℝ) * x ^ (1 - 1 / (2 * (k : ℝ))) *
                (1 + Real.log (2 * x)) ^ (k - 1) := by ring

end NP1349
