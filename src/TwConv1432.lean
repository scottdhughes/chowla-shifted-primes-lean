import SqModelPlan

/-! Gate proof of `SqPlan.TwistConv` (node n77). No `--uses`.

n81's argument (api-sol, verified by proof module), with two simplifications: `C0` is replaced by `C0' = |C0| + 1 > 0`
(the moment bound `C0 L^{C0} ≤ C0' L^{C0'}` for `L ≥ 1`), and the split at `Y^{1/2}` is done pointwise: for every
`1 ≤ d ≤ ⌊Y⌋`, `‖S0(Y/d)‖ ≤ Kc r Y L^{−B} d^{ε−1}` with `B = A + C0'`, `Kc = |K_B| 12^B + 1`. For `d² ≤ Y` this is
`Sq.BTwistBody` at `B` (`log(Y/d) ≥ L/12 ≥ 1`); for `d² > Y` it is the trivial bound `‖S0(Z)‖ ≤ Z` with
`d^{−ε} ≤ exp(−L^{1−θ}/24) ≤ L^{−B}` (absorption by `isLittleO_log_rpow_atTop`). Then
`∑_{h ≤ Y} (c ⋆ bψ)(h) = ∑_{d ≤ Y} c(d) S0(Y/d)` (exact reindexing, `⌊Y/d⌋ = ⌊Y⌋/d`), and the moment gives
`C = C0' Kc`. -/

namespace TwConv1432

open Finset

lemma norm_f_le {r : ℕ} (ψ : DirichletCharacter ℂ r) (m : ℕ) : ‖((Sq.b m : ℝ) : ℂ) * ψ m‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖((Sq.b m : ℝ) : ℂ)‖ ≤ 1 := by
    unfold Sq.b; split_ifs <;> simp
  have h2 : ‖ψ m‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
  calc ‖((Sq.b m : ℝ) : ℂ)‖ * ‖ψ m‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma trivial_bound {r : ℕ} (ψ : DirichletCharacter ℂ r) (Z : ℝ) (hZ : 0 ≤ Z) :
    ‖∑ m ∈ Icc 1 ⌊Z⌋₊, ((Sq.b m : ℝ) : ℂ) * ψ m‖ ≤ Z := by
  calc ‖∑ m ∈ Icc 1 ⌊Z⌋₊, ((Sq.b m : ℝ) : ℂ) * ψ m‖
        ≤ ∑ m ∈ Icc 1 ⌊Z⌋₊, ‖((Sq.b m : ℝ) : ℂ) * ψ m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Icc 1 ⌊Z⌋₊, (1 : ℝ) := Finset.sum_le_sum (fun m _ => norm_f_le ψ m)
    _ = (⌊Z⌋₊ : ℝ) := by simp
    _ ≤ Z := Nat.floor_le hZ

/-- Exact reindexing `(h, d) ↦ (d, h/d)`. -/
lemma rearrange (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ h ∈ Icc 1 N, ∑ d ∈ h.divisors, F d (h / d) = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), F d m := by
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun d => (Icc 1 N).filter (fun h => d ∣ h))]
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Finset.mem_Icc] at hd
    refine Finset.sum_nbij' (fun h => h / d) (fun m => d * m) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_filter, Finset.mem_Icc] at hh
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hh
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; omega
        · exact h0
      rw [Finset.mem_Icc, Nat.mul_div_cancel_left k (by omega)]
      exact ⟨hk, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h2)⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, Dvd.intro m rfl⟩
      · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      · have := (Nat.le_div_iff_mul_le (by omega)).1 hm.2
        rw [mul_comm]; exact this
    · intro h hh
      rw [Finset.mem_filter] at hh
      exact Nat.mul_div_cancel' hh.2
    · intro m _
      exact Nat.mul_div_cancel_left m (by omega)
    · intro h _
      rfl
  · intro h d
    simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdvd, -⟩
      exact ⟨⟨⟨h1, h2⟩, hdvd⟩, Nat.pos_of_dvd_of_pos hdvd h1, le_trans (Nat.le_of_dvd h1 hdvd) h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hdvd⟩, -, -⟩
      exact ⟨⟨h1, h2⟩, hdvd, by omega⟩

/-- `B log L ≤ L^δ / 24` for all large `L`. -/
lemma absorb (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ L1 : ℝ, ∀ L : ℝ, L1 ≤ L → B * Real.log L ≤ L ^ δ / 24 := by
  have h := (isLittleO_log_rpow_atTop hδ).bound (c := 1 / (24 * B)) (by positivity)
  obtain ⟨L1, hL1⟩ := Filter.eventually_atTop.1 h
  refine ⟨max L1 1, fun L hL => ?_⟩
  have hL1' := hL1 L (le_trans (le_max_left _ _) hL)
  have hLge : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hLge
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hLge),
    abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hL1'
  have h2 : B * Real.log L ≤ B * (1 / (24 * B) * L ^ δ) := mul_le_mul_of_nonneg_left hL1' hB.le
  have h3 : B * (1 / (24 * B) * L ^ δ) = L ^ δ / 24 := by field_simp
  linarith

theorem twist_conv : SqPlan.TwistConv := by
  intro hB A hA θ C0 hθ hθ1
  set C0' := |C0| + 1 with hC0'
  have hC0'pos : 0 < C0' := by positivity
  set B := A + C0' with hBdef
  have hBpos : 0 < B := by linarith
  obtain ⟨KB, hKB⟩ := hB B hBpos
  have hδ : 0 < 1 - θ := by linarith
  obtain ⟨L1, hL1⟩ := absorb B (1 - θ) hBpos hδ
  set Kc := |KB| * 12 ^ B + 1 with hKc
  have hKc1 : 1 ≤ Kc := by
    have : 0 ≤ |KB| * 12 ^ B := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    linarith
  refine ⟨C0' * Kc, Real.exp (max 12 L1), ?_⟩
  intro x hx r ψ hr hψ c Y hY hmom
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLge : max 12 L1 ≤ Real.log x := by
    rw [← Real.log_exp (max 12 L1)]; exact Real.log_le_log (Real.exp_pos _) hx
  set L := Real.log x with hLdef
  have hL12 : 12 ≤ L := le_trans (le_max_left _ _) hLge
  have hLL1 : L1 ≤ L := le_trans (le_max_right _ _) hLge
  have hL0 : 0 < L := by linarith
  have hL1' : 1 ≤ L := by linarith
  set ε := L ^ (-θ) / 2 with hεdef
  have hε0 : 0 ≤ ε := by have := Real.rpow_pos_of_pos hL0 (-θ); rw [hεdef]; linarith
  -- `log Y ≥ L/6`
  have hY6 : Real.exp (L / 6) ≤ Y := by
    have : x ^ (1 / 6 : ℝ) = Real.exp (L / 6) := by
      rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
    rw [← this]; exact hY
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY6
  have hlogY : L / 6 ≤ Real.log Y := by
    rw [← Real.log_exp (L / 6)]; exact Real.log_le_log (Real.exp_pos _) hY6
  -- the absorption at `L`
  have habs : Real.exp (-(L ^ (1 - θ) / 24)) ≤ L ^ (-B) := by
    rw [Real.rpow_def_of_pos hL0 (-B)]
    apply Real.exp_le_exp.2
    have := hL1 L hLL1
    linarith
  have hLθ : L ^ (-θ) * L = L ^ (1 - θ) := by
    rw [show (1 - θ) = -θ + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
  have hLB0 : 0 ≤ L ^ (-B) := Real.rpow_nonneg hL0.le _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  -- the pointwise bound
  have hpt : ∀ d ∈ Icc 1 ⌊Y⌋₊,
      ‖∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, ((Sq.b m : ℝ) : ℂ) * ψ m‖ ≤
        Kc * (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
    have hd0 : (0 : ℝ) < d := by linarith
    have hdY : (d : ℝ) ≤ Y := le_trans (Nat.cast_le.2 hd.2) (Nat.floor_le hYpos.le)
    have hinv : 1 / (d : ℝ) ≤ (d : ℝ) ^ (ε - 1) := by
      rw [Real.rpow_sub hd0, Real.rpow_one]
      exact div_le_div_of_nonneg_right (Real.one_le_rpow hd1 hε0) hd0.le
    have hdpow0 : 0 ≤ (d : ℝ) ^ (ε - 1) := Real.rpow_nonneg hd0.le _
    have hZpos : 0 < Y / (d : ℝ) := div_pos hYpos hd0
    have hlogZ : Real.log (Y / (d : ℝ)) = Real.log Y - Real.log d :=
      Real.log_div (ne_of_gt hYpos) (ne_of_gt hd0)
    by_cases hsm : (d : ℝ) * d ≤ Y
    · -- small divisors: `Sq.BTwistBody` at `B`
      have h2d : 2 * Real.log d ≤ Real.log Y := by
        have := Real.log_le_log (mul_pos hd0 hd0) hsm
        rw [Real.log_mul (ne_of_gt hd0) (ne_of_gt hd0)] at this; linarith
      have hlZ : L / 12 ≤ Real.log (Y / (d : ℝ)) := by rw [hlogZ]; linarith
      have hZ2 : 2 ≤ Y / (d : ℝ) := by
        have h1 : 1 ≤ Real.log (Y / (d : ℝ)) := by linarith
        have h2 : Real.exp 1 ≤ Y / (d : ℝ) := by
          rw [← Real.exp_log hZpos]; exact Real.exp_le_exp.2 h1
        have h3 := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hK := hKB r ψ hr hψ (Y / (d : ℝ)) hZ2
      have hl12 : 0 < L / 12 := by linarith
      have hpowle : Real.log (Y / (d : ℝ)) ^ (-B) ≤ L ^ (-B) * 12 ^ B := by
        have h1 := Real.rpow_le_rpow_of_nonpos hl12 hlZ (by linarith : -B ≤ 0)
        rw [Real.div_rpow hL0.le (by norm_num : (0 : ℝ) ≤ 12), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 12),
          div_inv_eq_mul] at h1
        exact h1
      have hlogZpos : 0 < Real.log (Y / (d : ℝ)) := by linarith
      have hpow0 : 0 ≤ Real.log (Y / (d : ℝ)) ^ (-B) := Real.rpow_nonneg hlogZpos.le _
      have hrZ : 0 ≤ (r : ℝ) * (Y / (d : ℝ)) := mul_nonneg (by linarith) hZpos.le
      calc ‖∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, ((Sq.b m : ℝ) : ℂ) * ψ m‖
          ≤ KB * (r : ℝ) * (Y / (d : ℝ)) * Real.log (Y / (d : ℝ)) ^ (-B) := hK
        _ ≤ |KB| * (r : ℝ) * (Y / (d : ℝ)) * Real.log (Y / (d : ℝ)) ^ (-B) := by
            have := mul_nonneg hrZ hpow0
            have h := le_abs_self KB
            calc KB * (r : ℝ) * (Y / (d : ℝ)) * Real.log (Y / (d : ℝ)) ^ (-B)
                = KB * ((r : ℝ) * (Y / (d : ℝ)) * Real.log (Y / (d : ℝ)) ^ (-B)) := by ring
              _ ≤ |KB| * ((r : ℝ) * (Y / (d : ℝ)) * Real.log (Y / (d : ℝ)) ^ (-B)) :=
                  mul_le_mul_of_nonneg_right h this
              _ = |KB| * (r : ℝ) * (Y / (d : ℝ)) * Real.log (Y / (d : ℝ)) ^ (-B) := by ring
        _ ≤ |KB| * (r : ℝ) * (Y / (d : ℝ)) * (L ^ (-B) * 12 ^ B) :=
            mul_le_mul_of_nonneg_left hpowle (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hZpos.le)
        _ = (|KB| * 12 ^ B) * (r : ℝ) * Y * L ^ (-B) * (1 / (d : ℝ)) := by ring
        _ ≤ (|KB| * 12 ^ B) * (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := by
            apply mul_le_mul_of_nonneg_left hinv
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
              (Real.rpow_nonneg (by norm_num) _)) (by linarith)) hYpos.le) hLB0
        _ ≤ Kc * (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := by
            have h0 : 0 ≤ (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hYpos.le) hLB0) hdpow0
            have h1 : |KB| * 12 ^ B ≤ Kc := by rw [hKc]; linarith
            calc (|KB| * 12 ^ B) * (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)
                = (|KB| * 12 ^ B) * ((r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)) := by ring
              _ ≤ Kc * ((r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)) := mul_le_mul_of_nonneg_right h1 h0
              _ = Kc * (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := by ring
    · -- large divisors: trivial bound and Rankin
      rw [not_le] at hsm
      have h2d : Real.log Y < 2 * Real.log d := by
        have := Real.log_lt_log hYpos hsm
        rw [Real.log_mul (ne_of_gt hd0) (ne_of_gt hd0)] at this; linarith
      have hdeps : (d : ℝ) ^ (-ε) ≤ L ^ (-B) := by
        refine le_trans ?_ habs
        rw [Real.rpow_def_of_pos hd0]
        apply Real.exp_le_exp.2
        -- `log d * (-ε) ≤ -(ε log Y / 2) ≤ -(ε L / 12) = -(L^{1-θ}/24)`
        have h1 : ε * (L / 6) ≤ ε * Real.log Y := mul_le_mul_of_nonneg_left hlogY hε0
        have h2 : ε * Real.log Y ≤ ε * (2 * Real.log d) := mul_le_mul_of_nonneg_left h2d.le hε0
        have h3 : ε * (L / 6) = L ^ (1 - θ) / 12 := by rw [hεdef, ← hLθ]; ring
        nlinarith
      have hsplit : 1 / (d : ℝ) = (d : ℝ) ^ (ε - 1) * (d : ℝ) ^ (-ε) := by
        rw [← Real.rpow_add hd0, show ε - 1 + -ε = -1 by ring, Real.rpow_neg_one, one_div]
      have hT := trivial_bound ψ (Y / (d : ℝ)) hZpos.le
      calc ‖∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, ((Sq.b m : ℝ) : ℂ) * ψ m‖ ≤ Y / (d : ℝ) := hT
        _ = Y * ((d : ℝ) ^ (ε - 1) * (d : ℝ) ^ (-ε)) := by rw [← hsplit]; ring
        _ ≤ Y * ((d : ℝ) ^ (ε - 1) * L ^ (-B)) := by
            apply mul_le_mul_of_nonneg_left _ hYpos.le
            exact mul_le_mul_of_nonneg_left hdeps hdpow0
        _ = 1 * (1 * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)) := by ring
        _ ≤ Kc * ((r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)) := by
            have h0 : 0 ≤ Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) :=
              mul_nonneg (mul_nonneg hYpos.le hLB0) hdpow0
            have h1 : 1 * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) ≤ (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := by
              have : 1 * (Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)) ≤ (r : ℝ) * (Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)) :=
                mul_le_mul_of_nonneg_right hr1 h0
              linarith
            have h2 : 0 ≤ 1 * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := by linarith
            exact mul_le_mul hKc1 h1 h2 (by linarith)
        _ = Kc * (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := by ring
  -- the convolution identity
  have hconv : ∑ h ∈ Icc 1 ⌊Y⌋₊, ∑ d ∈ h.divisors, c d * (((Sq.b (h / d) : ℝ) : ℂ) * ψ (h / d)) =
      ∑ d ∈ Icc 1 ⌊Y⌋₊, c d * ∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, ((Sq.b m : ℝ) : ℂ) * ψ m := by
    rw [rearrange ⌊Y⌋₊ (fun d m => c d * (((Sq.b m : ℝ) : ℂ) * ψ m))]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Nat.floor_div_natCast, Finset.mul_sum]
  -- the moment
  have hmom' : ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (d : ℝ) ^ (ε - 1) ≤ C0' * L ^ C0' := by
    refine le_trans hmom ?_
    have h1 : C0 * L ^ C0 ≤ |C0| * L ^ C0 := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hL0.le _)
    have h2 : L ^ C0 ≤ L ^ C0' := Real.rpow_le_rpow_of_exponent_le hL1' (by rw [hC0']; linarith [le_abs_self C0])
    have h3 : |C0| * L ^ C0 ≤ |C0| * L ^ C0' := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h4 : |C0| * L ^ C0' ≤ C0' * L ^ C0' :=
      mul_le_mul_of_nonneg_right (by rw [hC0']; linarith) (Real.rpow_nonneg hL0.le _)
    linarith
  have hLA : L ^ (-B) * L ^ C0' = L ^ (-A) := by
    rw [← Real.rpow_add hL0]; congr 1; rw [hBdef]; ring
  rw [hconv]
  calc ‖∑ d ∈ Icc 1 ⌊Y⌋₊, c d * ∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, ((Sq.b m : ℝ) : ℂ) * ψ m‖
      ≤ ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d * ∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, ((Sq.b m : ℝ) : ℂ) * ψ m‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (Kc * (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpt d hd) (norm_nonneg _)
    _ = (Kc * (r : ℝ) * Y * L ^ (-B)) * ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (d : ℝ) ^ (ε - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_); ring
    _ ≤ (Kc * (r : ℝ) * Y * L ^ (-B)) * (C0' * L ^ C0') := by
        apply mul_le_mul_of_nonneg_left hmom'
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hYpos.le) hLB0
    _ = C0' * Kc * (r : ℝ) * Y * (L ^ (-B) * L ^ C0') := by ring
    _ = C0' * Kc * (r : ℝ) * Y * L ^ (-A) := by rw [hLA]

end TwConv1432
