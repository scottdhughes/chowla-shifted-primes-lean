import OmModelPlan

/-! Local Lean prework: a proof of the DRAFT statement `OmPlan.OmTwistConv`, step (C3a) of
node n27 (plan file OmModelPlan.lean, sha256 12bf376c...). NOT a gate submission: the statement is not frozen.

Adapted from TwConv1432 (pack sqmodel, proof of `SqPlan.TwistConv`): `b ψ` becomes `z^Ω ψ` and `Sq.BTwistBody`
becomes `OmModel.OmTwistBody`. The analytic step is the generic lemma `pointwise`, for any `f` with `|f| ≤ 1`
whose partial sums satisfy `|∑_{m ≤ Z} f(m)| ≤ K r Z (log Z)^{-B}` for every real `Z ≥ 2`; `OmTwistBody` at `B`
gives this for `f = z^Ω ψ` with one `K` for all `r, ψ, z`. With `L = log x ≥ 12`, `log Y ≥ L/6`, `1 ≤ d ≤ Y`:
* `d² ≤ Y`: `log(Y/d) ≥ (log Y)/2 ≥ L/12 ≥ 1`, so `Y/d ≥ e ≥ 2` and `OmTwistBody` applies at `Y/d`;
* `d² > Y` (every `d` with `Y/d < 2` is here): the trivial bound `Y/d`, and `d^{−ε} ≤ exp(−ε (log Y)/2)
 ≤ exp(−εL/12) = exp(−L^{1−θ}/24) ≤ L^{−B}`, `ε = L^{−θ}/2`.
Then `∑_{h ≤ Y} (c ⋆ f)(h) = ∑_{d ≤ Y} c(d) ∑_{m ≤ Y/d} f(m)` and the moment hypothesis. Constants:
`C0' = |C0| + 1`, `B = A + C0'`, `K_B` of `OmTwistBody` at `B`, `C = C0' (|K_B| 12^B + 1)`, `x0 = exp(max 12 L1)`
with `B log L ≤ L^{1−θ}/24` for `L ≥ L1`; all chosen before `x, r, ψ, z, c, Y`. -/

namespace OmTwConv1604

open Finset

/-- `|z^{Ω(m)} ψ(m)| ≤ 1` for `|z| = 1`. -/
lemma norm_term_le {r : ℕ} (ψ : DirichletCharacter ℂ r) {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖OmModel.zOm z m * ψ m‖ ≤ 1 := by
  rw [norm_mul, OmModel.zOm, norm_pow, hz, one_pow, one_mul]
  exact DirichletCharacter.norm_le_one ψ _

/-- The trivial bound for a function bounded by `1`. -/
lemma norm_sum_floor_le (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) (Z : ℝ) (hZ : 0 ≤ Z) :
    ‖∑ m ∈ Icc 1 ⌊Z⌋₊, f m‖ ≤ Z :=
  calc ‖∑ m ∈ Icc 1 ⌊Z⌋₊, f m‖ ≤ ∑ m ∈ Icc 1 ⌊Z⌋₊, ‖f m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Icc 1 ⌊Z⌋₊, (1 : ℝ) := sum_le_sum (fun m _ => hf m)
    _ = (⌊Z⌋₊ : ℝ) := by simp
    _ ≤ Z := Nat.floor_le hZ

/-- The multiples of `d ≥ 1` in `[1, N]` are the `d m`, `1 ≤ m ≤ N / d`. -/
lemma filter_dvd_eq_image (N d : ℕ) (hd : 1 ≤ d) :
    (Icc 1 N).filter (fun h => d ∣ h) = (Icc 1 (N / d)).image (fun m => d * m) := by
  ext h
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, m, rfl⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; omega
      · exact hm
    · exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h2)
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩, Dvd.intro m rfl⟩
    have := (Nat.le_div_iff_mul_le (by omega)).1 hm2
    rw [mul_comm]; exact this

/-- Exchange of the divisor sum: `∑_{h ≤ N} ∑_{d ∣ h} F(d, h/d) = ∑_{d ≤ N} ∑_{m ≤ N/d} F(d, m)`. -/
lemma divisor_swap (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ h ∈ Icc 1 N, ∑ d ∈ h.divisors, F d (h / d) = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), F d m := by
  rw [sum_comm' (t' := Icc 1 N) (s' := fun d => (Icc 1 N).filter (fun h => d ∣ h))]
  · refine sum_congr rfl (fun d hd => ?_)
    have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
    rw [filter_dvd_eq_image N d hd1, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd1 hab)]
    refine sum_congr rfl (fun m _ => ?_)
    rw [Nat.mul_div_cancel_left m hd1]
  · intro h d
    simp only [mem_Icc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdvd, -⟩
      exact ⟨⟨⟨h1, h2⟩, hdvd⟩, Nat.pos_of_dvd_of_pos hdvd h1, le_trans (Nat.le_of_dvd h1 hdvd) h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hdvd⟩, -, -⟩
      exact ⟨⟨h1, h2⟩, hdvd, by omega⟩

/-- `B log L ≤ L^δ / 24` for all large `L`. -/
lemma log_absorb (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ L1 : ℝ, ∀ L : ℝ, L1 ≤ L → B * Real.log L ≤ L ^ δ / 24 := by
  obtain ⟨L1, hL1⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_atTop hδ).bound (c := 1 / (24 * B)) (by positivity))
  refine ⟨max L1 1, fun L hL => ?_⟩
  have h1 := hL1 L (le_trans (le_max_left _ _) hL)
  have hL1' : 1 ≤ L := le_trans (le_max_right _ _) hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1'),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  have h2 : B * Real.log L ≤ B * (1 / (24 * B) * L ^ δ) := mul_le_mul_of_nonneg_left h1 hB.le
  have h3 : B * (1 / (24 * B) * L ^ δ) = L ^ δ / 24 := by field_simp
  linarith

/-- The pointwise bound for a function `f` with `|f| ≤ 1` and `|∑_{m ≤ Z} f(m)| ≤ K r Z (log Z)^{−B}` for
`Z ≥ 2`: if `12 ≤ L`, `B log L ≤ L^{1−θ}/24`, `L/6 ≤ log Y` and `1 ≤ d ≤ Y`, then
`|∑_{m ≤ Y/d} f(m)| ≤ (|K| 12^B + 1) r Y L^{−B} d^{ε−1}` with `ε = L^{−θ}/2`. -/
lemma pointwise (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) (K B r θ L Y : ℝ) (hB : 0 < B) (hr : 1 ≤ r)
    (hS : ∀ Z : ℝ, 2 ≤ Z → ‖∑ m ∈ Icc 1 ⌊Z⌋₊, f m‖ ≤ K * r * Z * Real.log Z ^ (-B))
    (hL12 : 12 ≤ L) (habs : B * Real.log L ≤ L ^ (1 - θ) / 24) (hlogY : L / 6 ≤ Real.log Y)
    (hYpos : 0 < Y) (d : ℕ) (hd1 : 1 ≤ d) :
    ‖∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, f m‖ ≤
      (|K| * 12 ^ B + 1) * r * Y * L ^ (-B) * (d : ℝ) ^ (L ^ (-θ) / 2 - 1) := by
  have hL0 : 0 < L := by linarith
  set ε := L ^ (-θ) / 2 with hεdef
  have hε0 : 0 ≤ ε := by have := Real.rpow_pos_of_pos hL0 (-θ); linarith
  set Kc := |K| * 12 ^ B + 1 with hKc
  have hK12 : 0 ≤ |K| * 12 ^ B := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  have hKc1 : 1 ≤ Kc := by linarith
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < d := by linarith
  have hinv : 1 / (d : ℝ) ≤ (d : ℝ) ^ (ε - 1) := by
    rw [Real.rpow_sub hd0, Real.rpow_one]
    exact div_le_div_of_nonneg_right (Real.one_le_rpow hd1' hε0) hd0.le
  have hdpow0 : 0 ≤ (d : ℝ) ^ (ε - 1) := Real.rpow_nonneg hd0.le _
  have hLB0 : 0 ≤ L ^ (-B) := Real.rpow_nonneg hL0.le _
  have hZpos : 0 < Y / (d : ℝ) := div_pos hYpos hd0
  have hlogZ : Real.log (Y / (d : ℝ)) = Real.log Y - Real.log d :=
    Real.log_div (ne_of_gt hYpos) (ne_of_gt hd0)
  have hbase : 0 ≤ r * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hYpos.le) hLB0) hdpow0
  by_cases hsm : (d : ℝ) * d ≤ Y
  · -- `d ≤ Y^{1/2}`: the twisted bound at `Y/d`, with `log(Y/d) ≥ L/12 ≥ 1`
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
    have hl12 : 0 < L / 12 := by linarith
    have hpowle : Real.log (Y / (d : ℝ)) ^ (-B) ≤ L ^ (-B) * 12 ^ B := by
      have h1 := Real.rpow_le_rpow_of_nonpos hl12 hlZ (by linarith : -B ≤ 0)
      rw [Real.div_rpow hL0.le (by norm_num : (0 : ℝ) ≤ 12), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 12),
        div_inv_eq_mul] at h1
      exact h1
    have hpow0 : 0 ≤ Real.log (Y / (d : ℝ)) ^ (-B) := Real.rpow_nonneg (by linarith) _
    have hrZ : 0 ≤ r * (Y / (d : ℝ)) := mul_nonneg (by linarith) hZpos.le
    calc ‖∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, f m‖
        ≤ K * r * (Y / (d : ℝ)) * Real.log (Y / (d : ℝ)) ^ (-B) := hS _ hZ2
      _ = K * (r * (Y / (d : ℝ)) * Real.log (Y / (d : ℝ)) ^ (-B)) := by ring
      _ ≤ |K| * (r * (Y / (d : ℝ)) * Real.log (Y / (d : ℝ)) ^ (-B)) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg hrZ hpow0)
      _ ≤ |K| * (r * (Y / (d : ℝ)) * (L ^ (-B) * 12 ^ B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowle hrZ) (abs_nonneg _)
      _ = (|K| * 12 ^ B) * (r * Y * L ^ (-B)) * (1 / (d : ℝ)) := by ring
      _ ≤ (|K| * 12 ^ B) * (r * Y * L ^ (-B)) * (d : ℝ) ^ (ε - 1) :=
          mul_le_mul_of_nonneg_left hinv
            (mul_nonneg hK12 (mul_nonneg (mul_nonneg (by linarith) hYpos.le) hLB0))
      _ = (|K| * 12 ^ B) * (r * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)) := by ring
      _ ≤ Kc * (r * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hbase
      _ = Kc * r * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := by ring
  · -- `d > Y^{1/2}` (this covers `Y/d < 2`): trivial bound, and `d^{−ε} ≤ L^{−B}`
    rw [not_le] at hsm
    have h2d : Real.log Y < 2 * Real.log d := by
      have := Real.log_lt_log hYpos hsm
      rw [Real.log_mul (ne_of_gt hd0) (ne_of_gt hd0)] at this; linarith
    have hLθ : L ^ (-θ) * L = L ^ (1 - θ) := by
      rw [show (1 - θ) = -θ + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
    have hdeps : (d : ℝ) ^ (-ε) ≤ L ^ (-B) := by
      rw [Real.rpow_def_of_pos hd0, Real.rpow_def_of_pos hL0 (-B)]
      apply Real.exp_le_exp.2
      have h1 : ε * (L / 6) ≤ ε * Real.log Y := mul_le_mul_of_nonneg_left hlogY hε0
      have h2 : ε * Real.log Y ≤ ε * (2 * Real.log d) := mul_le_mul_of_nonneg_left h2d.le hε0
      have h3 : ε * (L / 6) = L ^ (1 - θ) / 12 := by rw [hεdef, ← hLθ]; ring
      nlinarith
    have hsplit : 1 / (d : ℝ) = (d : ℝ) ^ (ε - 1) * (d : ℝ) ^ (-ε) := by
      rw [← Real.rpow_add hd0, show ε - 1 + -ε = -1 by ring, Real.rpow_neg_one, one_div]
    calc ‖∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, f m‖ ≤ Y / (d : ℝ) := norm_sum_floor_le f hf _ hZpos.le
      _ = Y * ((d : ℝ) ^ (ε - 1) * (d : ℝ) ^ (-ε)) := by rw [← hsplit]; ring
      _ ≤ Y * ((d : ℝ) ^ (ε - 1) * L ^ (-B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdeps hdpow0) hYpos.le
      _ = 1 * (1 * (Y * L ^ (-B) * (d : ℝ) ^ (ε - 1))) := by ring
      _ ≤ Kc * (r * (Y * L ^ (-B) * (d : ℝ) ^ (ε - 1))) := by
          have h0 : 0 ≤ Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := mul_nonneg (mul_nonneg hYpos.le hLB0) hdpow0
          exact mul_le_mul hKc1 (mul_le_mul_of_nonneg_right hr h0) (by linarith) (by linarith)
      _ = Kc * r * Y * L ^ (-B) * (d : ℝ) ^ (ε - 1) := by ring

/-- (C3a) of n27, DRAFT statement `OmPlan.OmTwistConv`. -/
theorem omTwistConv : OmPlan.OmTwistConv := by
  intro hOm A hA θ C0 hθ hθ1
  set C0' : ℝ := |C0| + 1 with hC0'
  have hC0'pos : 0 < C0' := by positivity
  set B : ℝ := A + C0' with hBdef
  have hBpos : 0 < B := by linarith
  obtain ⟨K, hK⟩ := hOm B hBpos
  obtain ⟨L1, hL1⟩ := log_absorb B (1 - θ) hBpos (by linarith)
  set Kc : ℝ := |K| * 12 ^ B + 1 with hKc
  have hKc0 : 0 ≤ Kc := by
    have : 0 ≤ |K| * 12 ^ B := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    linarith
  refine ⟨C0' * Kc, Real.exp (max 12 L1), ?_⟩
  intro x hx r ψ hr hψ z hz c Y hY hmom
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLge : max 12 L1 ≤ Real.log x := by
    rw [← Real.log_exp (max 12 L1)]; exact Real.log_le_log (Real.exp_pos _) hx
  set L := Real.log x with hLdef
  have hL12 : 12 ≤ L := le_trans (le_max_left _ _) hLge
  have hL0 : 0 < L := by linarith
  have hL1' : 1 ≤ L := by linarith
  have hY6 : Real.exp (L / 6) ≤ Y := by
    have : x ^ (1 / 6 : ℝ) = Real.exp (L / 6) := by
      rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
    rw [← this]; exact hY
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY6
  have hlogY : L / 6 ≤ Real.log Y := by
    rw [← Real.log_exp (L / 6)]; exact Real.log_le_log (Real.exp_pos _) hY6
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hLB0 : 0 ≤ L ^ (-B) := Real.rpow_nonneg hL0.le _
  -- the pointwise bound for `f = z^Ω ψ`, from `OmTwistBody` at `B` (constant `K`, the same for all `r, ψ, z`)
  have hpt : ∀ d ∈ Icc 1 ⌊Y⌋₊,
      ‖∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, OmModel.zOm z m * ψ m‖ ≤
        Kc * (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (L ^ (-θ) / 2 - 1) := fun d hd =>
    pointwise (fun m => OmModel.zOm z m * ψ m) (norm_term_le ψ hz) K B r θ L Y hBpos hr1
      (fun Z hZ => hK r ψ hr hψ z hz Z hZ) hL12 (hL1 L (le_trans (le_max_right _ _) hLge)) hlogY hYpos d
      (mem_Icc.1 hd).1
  -- the convolution identity
  have hconv : ∑ h ∈ Icc 1 ⌊Y⌋₊, ∑ d ∈ h.divisors, c d * (OmModel.zOm z (h / d) * ψ ↑(h / d)) =
      ∑ d ∈ Icc 1 ⌊Y⌋₊, c d * ∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, OmModel.zOm z m * ψ m := by
    rw [divisor_swap ⌊Y⌋₊ (fun d m => c d * (OmModel.zOm z m * ψ m))]
    refine sum_congr rfl (fun d _ => ?_)
    rw [Nat.floor_div_natCast, mul_sum]
  -- the moment, with `C0 L^{C0} ≤ C0' L^{C0'}`
  have hmom' : ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (d : ℝ) ^ (L ^ (-θ) / 2 - 1) ≤ C0' * L ^ C0' := by
    refine le_trans hmom ?_
    have h1 : C0 * L ^ C0 ≤ |C0| * L ^ C0 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hL0.le _)
    have h2 : L ^ C0 ≤ L ^ C0' :=
      Real.rpow_le_rpow_of_exponent_le hL1' (by rw [hC0']; linarith [le_abs_self C0])
    have h3 : |C0| * L ^ C0 ≤ |C0| * L ^ C0' := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h4 : |C0| * L ^ C0' ≤ C0' * L ^ C0' :=
      mul_le_mul_of_nonneg_right (by rw [hC0']; linarith) (Real.rpow_nonneg hL0.le _)
    linarith
  have hLA : L ^ (-B) * L ^ C0' = L ^ (-A) := by
    rw [← Real.rpow_add hL0]; congr 1; rw [hBdef]; ring
  rw [hconv]
  calc ‖∑ d ∈ Icc 1 ⌊Y⌋₊, c d * ∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, OmModel.zOm z m * ψ m‖
      ≤ ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d * ∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, OmModel.zOm z m * ψ m‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (Kc * (r : ℝ) * Y * L ^ (-B) * (d : ℝ) ^ (L ^ (-θ) / 2 - 1)) := by
        refine sum_le_sum (fun d hd => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpt d hd) (norm_nonneg _)
    _ = (Kc * (r : ℝ) * Y * L ^ (-B)) * ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (d : ℝ) ^ (L ^ (-θ) / 2 - 1) := by
        rw [mul_sum]; refine sum_congr rfl (fun d _ => ?_); ring
    _ ≤ (Kc * (r : ℝ) * Y * L ^ (-B)) * (C0' * L ^ C0') := by
        apply mul_le_mul_of_nonneg_left hmom'
        exact mul_nonneg (mul_nonneg (mul_nonneg hKc0 (by linarith)) hYpos.le) hLB0
    _ = C0' * Kc * (r : ℝ) * Y * (L ^ (-B) * L ^ C0') := by ring
    _ = C0' * Kc * (r : ℝ) * Y * L ^ (-A) := by rw [hLA]

end OmTwConv1604
