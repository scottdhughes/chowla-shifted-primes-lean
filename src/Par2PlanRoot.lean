import Par2Plan

/-!
# Root of Parity2: `Par2.Main` from the intermediates of `Par2Plan`

`main : RoughCount → VBounds → NonSq → Ident → PrimeLower → Par2.Main`. `Par2.MuRoughIn` is the sixth hypothesis of
`Par2.Main` itself. Steps (9) and (10) of the route:
* lower bound: `cntSq ≥ Sq = R - NSq ≥ b N V - E` with `b = (1 - e^{-2}) - (5/12)(1 + e^{-2}) = 7/12 - (17/12) e^{-2}`
 and `E = C1 x/L^3 + C3 x/L^2 ≤ (b/2) N V`, because `N V ≥ (c2/2) π(X)/log Z ≥ (c2 c5/2) x/(L √L)`;
* upper bound: `cntSq ≤ Sq + |ν| ≤ R + |ν| ≤ (1 + e^{-2}) N V + C1 x/L^3 + |ν|`;
* balance: `|cnt 1 - cnt (-1)| ≤ C6 x L^{-3/2+η} ≤ (|C6|/(c c5)) L^{-η} cntSq`.
`core` is the real-number algebra with every fact at one `x` and one `Z` as a hypothesis; `main` collects the
thresholds (Mathlib asymptotics: `Real.tendsto_pow_log_div_mul_add_atTop`, `tendsto_rpow_neg_atTop`,
`Real.tendsto_sqrt_atTop`). No analytic input is added here.
-/

namespace Par2PlanRoot

open Finset Filter Topology Par2Plan

theorem exp_neg_two_le : Real.exp (-2) ≤ 1 / 3 := by
  have h := Real.add_one_le_exp 2
  have h2 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  have hp : 0 < Real.exp (-2) := Real.exp_pos _
  nlinarith

theorem sfacts {L s : ℝ} (hL : 1 ≤ L) (hs0 : 0 ≤ s) (hss : s * s = L) : 1 ≤ s ∧ s ≤ L := by
  have h1 : 1 ≤ s := by
    by_contra h
    push_neg at h
    have : s * s < 1 := by
      calc s * s ≤ s * 1 := mul_le_mul_of_nonneg_left h.le hs0
        _ < 1 := by linarith
    linarith
  refine ⟨h1, ?_⟩
  calc s = s * 1 := (mul_one s).symm
    _ ≤ s * s := mul_le_mul_of_nonneg_left h1 hs0
    _ = L := hss

/-- `c5 x/(L s) ≤ π/log Z` from `π ≥ c5 x/L` and `log Z ≤ s`. -/
theorem unitQ {x L s lz P c5 : ℝ} (hL0 : 0 < L) (hs0 : 0 < s) (hlz : 0 < lz) (hlzs : lz ≤ s)
    (hP0 : 0 ≤ P) (hP : c5 * x / L ≤ P) : c5 * (x / (L * s)) ≤ P / lz := by
  have h1 : P / s ≤ P / lz := div_le_div_of_nonneg_left hP0 hlz hlzs
  have h2 : c5 * (x / (L * s)) * s = c5 * x / L := by
    field_simp
  have h3 : c5 * (x / (L * s)) ≤ P / s := by
    rw [le_div_iff₀ hs0, h2]; exact hP
  linarith

/-- `x/L^3 ≤ Q/s` and `x/L^2 = Q/s`, `Q = x/(L s)`, `s^2 = L ≥ 1`. -/
theorem errs {x L s : ℝ} (hL : 1 ≤ L) (hs1 : 1 ≤ s) (hss : s * s = L) (hx0 : 0 < x) :
    x / L ^ 3 ≤ x / (L * s) / s ∧ x / L ^ 2 = x / (L * s) / s := by
  have hL0 : 0 < L := by linarith
  have hs0 : 0 < s := by linarith
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : L * s * s = L * L := by rw [mul_assoc, hss]
    have h2 : L * L ≤ L ^ 3 := by
      have : L * L * 1 ≤ L * L * L := mul_le_mul_of_nonneg_left hL (by positivity)
      calc L * L = L * L * 1 := (mul_one _).symm
        _ ≤ L * L * L := this
        _ = L ^ 3 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 hx0.le
  · rw [div_div]; congr 1; rw [← hss]; ring

/-- The lower bound of step (9). -/
theorem lower_part {x L s lz e2 b P N Vz R Sq NSq cS C1 c2 C3 c5 : ℝ}
    (hL : 1 ≤ L) (hs1 : 1 ≤ s) (hss : s * s = L) (hlz : 0 < lz) (hlzs : lz ≤ s) (hx0 : 0 < x)
    (hb : b = 7 / 12 - 17 / 12 * e2) (hb0 : 0 < b) (hc2 : 0 < c2) (hc5 : 0 < c5)
    (hP0 : 0 ≤ P) (hP : c5 * x / L ≤ P) (hN2 : P / 2 ≤ N) (hV1 : c2 / lz ≤ Vz)
    (hR1 : N * Vz * (1 - e2) - C1 * x / L ^ 3 ≤ R)
    (hNS : NSq ≤ 5 / 12 * (1 + e2) * N * Vz + C3 * x / L ^ 2)
    (hsplit : R = Sq + NSq) (hSq1 : Sq ≤ cS)
    (hg2 : 4 * (|C1| + |C3|) ≤ b * c2 * c5 * s) :
    c2 / 2 * (P / lz) ≤ N * Vz ∧ b * c2 / 4 * P / lz ≤ cS := by
  have hL0 : 0 < L := by linarith
  have hs0 : 0 < s := by linarith
  have hQ0 : 0 < x / (L * s) := by positivity
  have hF1 := unitQ hL0 hs0 hlz hlzs hP0 hP
  obtain ⟨hxL3, hxL2⟩ := errs hL hs1 hss hx0
  have hF2 : c2 / 2 * (P / lz) ≤ N * Vz := by
    have h1 : P / 2 * (c2 / lz) ≤ N * Vz :=
      mul_le_mul hN2 hV1 (div_pos hc2 hlz).le (by linarith)
    have h2 : c2 / 2 * (P / lz) = P / 2 * (c2 / lz) := by ring
    linarith
  have hE1 : C1 * x / L ^ 3 ≤ |C1| * (x / (L * s) / s) := by
    have h1 : C1 * x / L ^ 3 = C1 * (x / L ^ 3) := by ring
    rw [h1]
    calc C1 * (x / L ^ 3) ≤ |C1| * (x / L ^ 3) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C1| * (x / (L * s) / s) := mul_le_mul_of_nonneg_left hxL3 (abs_nonneg _)
  have hE3 : C3 * x / L ^ 2 ≤ |C3| * (x / (L * s) / s) := by
    have h1 : C3 * x / L ^ 2 = C3 * (x / L ^ 2) := by ring
    rw [h1, hxL2]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hF4 : (|C1| + |C3|) * (x / (L * s) / s) ≤ b * c2 * c5 / 4 * (x / (L * s)) := by
    have h1 : (|C1| + |C3|) * (x / (L * s) / s) = (|C1| + |C3|) * (x / (L * s)) / s := by ring
    rw [h1, div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_right hg2 hQ0.le
    linarith
  have h1 : c2 / 2 * (c5 * (x / (L * s))) ≤ N * Vz :=
    le_trans (mul_le_mul_of_nonneg_left hF1 (by positivity)) hF2
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ b / 2)
  have h3 : b * (N * Vz) = N * Vz * (1 - e2) - 5 / 12 * (1 + e2) * N * Vz := by rw [hb]; ring
  have h4 : b / 2 * (c2 / 2 * (c5 * (x / (L * s)))) = b * c2 * c5 / 4 * (x / (L * s)) := by ring
  have hSqL : b / 2 * (N * Vz) ≤ Sq := by linarith
  have h5 : b * c2 / 4 * P / lz = b / 2 * (c2 / 2 * (P / lz)) := by ring
  have h6 := mul_le_mul_of_nonneg_left hF2 (by positivity : (0 : ℝ) ≤ b / 2)
  exact ⟨hF2, by linarith⟩

/-- The upper bound of step (9). -/
theorem upper_part {x L s lz e2 P N Vz R Sq NSq cS nu C1 C2 c5 K : ℝ}
    (hL : 1 ≤ L) (hs1 : 1 ≤ s) (hss : s * s = L) (hlz : 0 < lz) (hlzs : lz ≤ s) (hx0 : 0 < x)
    (he0 : 0 < e2) (hc5 : 0 < c5) (hP0 : 0 ≤ P) (hP : c5 * x / L ≤ P) (hNP : N ≤ P)
    (hVz0 : 0 ≤ Vz) (hV2 : Vz ≤ C2 / lz)
    (hR2 : R ≤ N * Vz * (1 + e2) + C1 * x / L ^ 3)
    (hsplit : R = Sq + NSq) (hNS0 : 0 ≤ NSq) (hSq2 : cS ≤ Sq + nu)
    (hg3 : nu * (L * s) ≤ x) (hK : 0 ≤ K) :
    cS ≤ (((1 + e2) * |C2| + (|C1| + 1) / c5) + K) * P / lz := by
  have hL0 : 0 < L := by linarith
  have hs0 : 0 < s := by linarith
  have hQ0 : 0 < x / (L * s) := by positivity
  have hA0 : 0 ≤ P / lz := div_nonneg hP0 hlz.le
  have hF1 := unitQ hL0 hs0 hlz hlzs hP0 hP
  obtain ⟨hxL3, _⟩ := errs hL hs1 hss hx0
  have h1 : cS ≤ N * Vz * (1 + e2) + C1 * x / L ^ 3 + nu := by linarith
  have h2 : N * Vz ≤ |C2| * (P / lz) := by
    have ha : N * Vz ≤ P * Vz := mul_le_mul_of_nonneg_right hNP hVz0
    have hb' : P * Vz ≤ P * (C2 / lz) := mul_le_mul_of_nonneg_left hV2 hP0
    have hc' : P * (C2 / lz) = C2 * (P / lz) := by ring
    have hd : C2 * (P / lz) ≤ |C2| * (P / lz) := mul_le_mul_of_nonneg_right (le_abs_self _) hA0
    linarith
  have h3 : C1 * x / L ^ 3 ≤ |C1| * (x / (L * s)) := by
    have hE1 : C1 * x / L ^ 3 ≤ |C1| * (x / L ^ 3) := by
      have : C1 * x / L ^ 3 = C1 * (x / L ^ 3) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have ha : x / L ^ 3 ≤ x / (L * s) := le_trans hxL3 (div_le_self hQ0.le hs1)
    have := mul_le_mul_of_nonneg_left ha (abs_nonneg C1)
    linarith
  have h4 : nu ≤ x / (L * s) := by
    rw [le_div_iff₀ (by positivity)]; exact hg3
  have h5 : (|C1| + 1) * (x / (L * s)) ≤ (|C1| + 1) / c5 * (P / lz) := by
    have ha : x / (L * s) ≤ (P / lz) / c5 := by
      rw [le_div_iff₀ hc5]; linarith [hF1]
    have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ |C1| + 1)
    calc (|C1| + 1) * (x / (L * s)) ≤ (|C1| + 1) * ((P / lz) / c5) := this
      _ = (|C1| + 1) / c5 * (P / lz) := by ring
  have h6 : N * Vz * (1 + e2) ≤ (1 + e2) * |C2| * (P / lz) := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 + e2)
    linarith
  have h7 : 0 ≤ K * (P / lz) := mul_nonneg hK hA0
  have h8 : (((1 + e2) * |C2| + (|C1| + 1) / c5) + K) * P / lz =
      (1 + e2) * |C2| * (P / lz) + (|C1| + 1) / c5 * (P / lz) + K * (P / lz) := by ring
  rw [h8]
  have h9 : (|C1| + 1) * (x / (L * s)) = |C1| * (x / (L * s)) + x / (L * s) := by ring
  linarith

/-- `c c5 x/(L T) ≤ cntSq` from the lower bound `c π/log Z ≤ cntSq`, `log Z ≤ T`. -/
theorem balance_unit {x L T lz P c5 c cS : ℝ} (hL0 : 0 < L) (hT0 : 0 < T) (hlz : 0 < lz) (hlzT : lz ≤ T)
    (hP0 : 0 ≤ P) (hP : c5 * x / L ≤ P) (hc0 : 0 < c) (hlow : c * P / lz ≤ cS) :
    c * c5 * (x / (L * T)) ≤ cS := by
  have h1 : P / T ≤ P / lz := div_le_div_of_nonneg_left hP0 hlz hlzT
  have h2 : c5 * (x / (L * T)) ≤ P / T := by
    rw [le_div_iff₀ hT0]
    have : c5 * (x / (L * T)) * T = c5 * x / L := by field_simp
    rw [this]; exact hP
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hc0.le
  have h4 : c * (P / lz) = c * P / lz := by ring
  have h5 : c * (c5 * (x / (L * T))) = c * c5 * (x / (L * T)) := by ring
  linarith

/-- `|cnt 1 - cnt (-1)| ≤ |C6| L^{-η} x/(L T)` from `MuRoughIn` and `L^{-3/2+η} (L T) = L^{-η}`. -/
theorem balance_sig {x L T Lm δ Sig S1 Sm C6 : ℝ} (hL0 : 0 < L) (hT0 : 0 < T) (hx0 : 0 < x)
    (hSig : Sig = S1 - Sm) (hSigb : |Sig| ≤ C6 * x * Lm) (hLm0 : 0 ≤ Lm) (hLm : Lm * (L * T) = δ) :
    |S1 - Sm| ≤ |C6| * δ * (x / (L * T)) := by
  rw [← hSig]
  have hLne : L ≠ 0 := hL0.ne'
  have hTne : T ≠ 0 := hT0.ne'
  have h1 : C6 * x * Lm ≤ |C6| * x * Lm := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C6) (mul_nonneg hx0.le hLm0)
    linarith
  have h2 : |C6| * x * Lm = |C6| * δ * (x / (L * T)) := by
    rw [← hLm]; field_simp
  linarith

/-- The balance of step (10) from `|S1 - Sm| ≤ D cS`, `D ≤ 1/2`, `4 D ≤ K`. -/
theorem balance_final {S1 Sm cS D K : ℝ} (hcS : cS = S1 + Sm) (hS1 : 0 ≤ S1) (hSm : 0 ≤ Sm)
    (h : |S1 - Sm| ≤ D * cS) (hD0 : 0 ≤ D) (hD2 : D ≤ 1 / 2) (hDK : 4 * D ≤ K) :
    S1 ≤ (1 + K) * Sm ∧ Sm ≤ (1 + K) * S1 := by
  have hab := abs_le.mp h
  have hcS0 : 0 ≤ cS := by linarith
  have hhalf : D * cS ≤ 1 / 2 * cS := mul_le_mul_of_nonneg_right hD2 hcS0
  have hSm4 : cS ≤ 4 * Sm := by linarith [hab.1, hab.2]
  have hS14 : cS ≤ 4 * S1 := by linarith [hab.1, hab.2]
  constructor
  · have h2 : D * cS ≤ D * (4 * Sm) := mul_le_mul_of_nonneg_left hSm4 hD0
    have h3 : 4 * D * Sm ≤ K * Sm := mul_le_mul_of_nonneg_right hDK hSm
    have h4 : (1 + K) * Sm = Sm + K * Sm := by ring
    have h5 : D * (4 * Sm) = 4 * D * Sm := by ring
    linarith [hab.2]
  · have h2 : D * cS ≤ D * (4 * S1) := mul_le_mul_of_nonneg_left hS14 hD0
    have h3 : 4 * D * S1 ≤ K * S1 := mul_le_mul_of_nonneg_right hDK hS1
    have h4 : (1 + K) * S1 = S1 + K * S1 := by ring
    have h5 : D * (4 * S1) = 4 * D * S1 := by ring
    linarith [hab.1]

/-- The algebra of steps (9)-(10) at one `x` and one `Z`. -/
theorem core {x L s T lz e2 δ Lm P N Vz R Sq NSq cS S1 Sm Sig nu C1 c2 C2 C3 c5 C6 c C : ℝ}
    (hL : 1 ≤ L) (hs0 : 0 ≤ s) (hss : s * s = L)
    (hT0 : 0 < T) (hlz : 0 < lz) (hlzT : lz ≤ T) (hTs : T ≤ s) (hx0 : 0 < x)
    (he0 : 0 < e2) (he3 : e2 ≤ 1 / 3) (hc2 : 0 < c2) (hc5 : 0 < c5) (hnu : 0 ≤ nu)
    (hP : c5 * x / L ≤ P) (hNP : N ≤ P) (hPN : P ≤ N + nu)
    (hV1 : c2 / lz ≤ Vz) (hV2 : Vz ≤ C2 / lz)
    (hR1 : N * Vz * (1 - e2) - C1 * x / L ^ 3 ≤ R) (hR2 : R ≤ N * Vz * (1 + e2) + C1 * x / L ^ 3)
    (hNS : NSq ≤ 5 / 12 * (1 + e2) * N * Vz + C3 * x / L ^ 2)
    (hsplit : R = Sq + NSq) (hNS0 : 0 ≤ NSq) (hSq1 : Sq ≤ cS) (hSq2 : cS ≤ Sq + nu)
    (hcS : cS = S1 + Sm) (hS1 : 0 ≤ S1) (hSm : 0 ≤ Sm)
    (hSig : Sig = S1 - Sm) (hSigb : |Sig| ≤ C6 * x * Lm) (hLm0 : 0 ≤ Lm) (hLm : Lm * (L * T) = δ)
    (hδ : 0 ≤ δ)
    (hc : c = (7 / 12 - 17 / 12 * e2) * c2 / 4)
    (hC : C = ((1 + e2) * |C2| + (|C1| + 1) / c5) + 4 * |C6| / (c * c5))
    (hg2 : 4 * (|C1| + |C3|) ≤ (7 / 12 - 17 / 12 * e2) * c2 * c5 * s)
    (hg3 : nu * (L * s) ≤ x) (hg4 : 2 * nu * L ≤ c5 * x) (hg5 : 2 * |C6| * δ ≤ c * c5) :
    c * P / lz ≤ cS ∧ cS ≤ C * P / lz ∧ S1 ≤ (1 + C * δ) * Sm ∧ Sm ≤ (1 + C * δ) * S1 := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hs1, hsL⟩ := sfacts hL hs0 hss
  have hlzs : lz ≤ s := hlzT.trans hTs
  have hb0 : 0 < 7 / 12 - 17 / 12 * e2 := by linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  have hnuP : 2 * nu ≤ P := by
    have : 2 * nu ≤ c5 * x / L := by rw [le_div_iff₀ hL0]; linarith
    linarith
  have hN2 : P / 2 ≤ N := by linarith
  have hVz0 : 0 < Vz := lt_of_lt_of_le (div_pos hc2 hlz) hV1
  obtain ⟨_, hlow0⟩ := lower_part hL hs1 hss hlz hlzs hx0 rfl hb0 hc2 hc5 hP0 hP hN2 hV1 hR1 hNS
    hsplit hSq1 hg2
  have hlow : c * P / lz ≤ cS := by rw [hc]; exact hlow0
  have hcc : 0 < c * c5 := by positivity
  have hK : 0 ≤ 4 * |C6| / (c * c5) := by positivity
  have hup : cS ≤ C * P / lz := by
    rw [hC]
    exact upper_part hL hs1 hss hlz hlzs hx0 he0 hc5 hP0 hP hNP hVz0.le hV2 hR2 hsplit hNS0 hSq2 hg3 hK
  have hbal0 := balance_unit hL0 hT0 hlz hlzT hP0 hP hc0 hlow
  have hsig := balance_sig hL0 hT0 hx0 hSig hSigb hLm0 hLm
  have hΔ0 : 0 ≤ |C6| * δ / (c * c5) := by positivity
  have hΔ2 : |C6| * δ / (c * c5) ≤ 1 / 2 := by rw [div_le_iff₀ hcc]; linarith
  have hSig3 : |S1 - Sm| ≤ |C6| * δ / (c * c5) * cS := by
    have h1 : |C6| * δ * (x / (L * T)) = |C6| * δ / (c * c5) * (c * c5 * (x / (L * T))) := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hbal0 hΔ0
    linarith
  have hCδ : 4 * (|C6| * δ / (c * c5)) ≤ C * δ := by
    have h1 : 4 * (|C6| * δ / (c * c5)) = 4 * |C6| / (c * c5) * δ := by ring
    have h2 : 4 * |C6| / (c * c5) ≤ C := by
      rw [hC]
      have : 0 ≤ (1 + e2) * |C2| + (|C1| + 1) / c5 := by positivity
      linarith
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 hδ
  obtain ⟨hb1, hb2⟩ := balance_final hcS hS1 hSm hSig3 hΔ0 hΔ2 hCδ
  exact ⟨hlow, hup, hb1, hb2⟩

/-! ## Growth: thresholds from Mathlib asymptotics -/

theorem ev_logsq (a b : ℝ) (hb : 0 < b) : ∀ᶠ x in atTop, a * Real.log x ^ 2 ≤ b * x := by
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul a
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (eventually_le_nhds hb), eventually_gt_atTop 0] with x hx hx0
  simp only [one_mul, add_zero] at hx
  rw [← mul_div_assoc, div_le_iff₀ hx0] at hx
  exact hx

theorem ev_rpow (η K ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ x in atTop, K * Real.log x ^ (-η) ≤ ε := by
  have ht := ((tendsto_rpow_neg_atTop hη).comp Real.tendsto_log_atTop).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (eventually_le_nhds hε)] with x hx
  exact hx

theorem ev_sqrt (a M : ℝ) (ha : 0 < a) : ∀ᶠ x in atTop, M ≤ a * Real.sqrt (Real.log x) :=
  ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop ha).eventually_ge_atTop M

/-! ## The root -/

theorem main (hi : RoughCount) (hii : VBounds) (hiii : NonSq) (hiv : Ident) (hv : PrimeLower) :
    Par2.Main := by
  intro hbv hlo hup hdy hband hmu η ν hη hν hev
  obtain ⟨C1, x1, h1⟩ := hi hbv hlo hup hband ν hν hev
  obtain ⟨c2, C2, hc2, h2⟩ := hii hband ν hν hev
  obtain ⟨C3, x3, h3⟩ := hiii hbv hup hband ν hν hev
  obtain ⟨c5, x5, hc5, h5⟩ := hv hdy
  obtain ⟨C6, x6, h6⟩ := hmu η ν hη hν
  have he0 : 0 < Real.exp (-2) := Real.exp_pos _
  have he3 : Real.exp (-2) ≤ 1 / 3 := exp_neg_two_le
  have hb0 : 0 < 7 / 12 - 17 / 12 * Real.exp (-2) := by linarith
  set c : ℝ := (7 / 12 - 17 / 12 * Real.exp (-2)) * c2 / 4 with hcdef
  have hc0 : 0 < c := by rw [hcdef]; positivity
  set C : ℝ := ((1 + Real.exp (-2)) * |C2| + (|C1| + 1) / c5) + 4 * |C6| / (c * c5) with hCdef
  have hnu0 : (0 : ℝ) ≤ (ν.natAbs : ℝ) := Nat.cast_nonneg _
  have hall : ∀ᶠ x in atTop, x1 ≤ x ∧ x3 ≤ x ∧ x5 ≤ x ∧ x6 ≤ x ∧ 0 < x ∧ 1 ≤ Real.log x ∧
      4 * (|C1| + |C3|) ≤ (7 / 12 - 17 / 12 * Real.exp (-2)) * c2 * c5 * Real.sqrt (Real.log x) ∧
      (ν.natAbs : ℝ) * Real.log x ^ 2 ≤ 1 * x ∧ (2 * (ν.natAbs : ℝ)) * Real.log x ^ 2 ≤ c5 * x ∧
      2 * |C6| * Real.log x ^ (-η) ≤ c * c5 := by
    filter_upwards [eventually_ge_atTop x1, eventually_ge_atTop x3, eventually_ge_atTop x5,
      eventually_ge_atTop x6, eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      ev_sqrt ((7 / 12 - 17 / 12 * Real.exp (-2)) * c2 * c5) (4 * (|C1| + |C3|)) (by positivity),
      ev_logsq (ν.natAbs : ℝ) 1 one_pos, ev_logsq (2 * (ν.natAbs : ℝ)) c5 hc5,
      ev_rpow η (2 * |C6|) (c * c5) hη (by positivity)] with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hall
  refine ⟨c, C, x0, hc0, ?_⟩
  intro x hx Z hZ hZL
  obtain ⟨hx1, hx3, hx5, hx6, hxpos, hL1, hg2, hg3', hg4', hg5⟩ := hx0 x hx
  have hL0 : 0 < Real.log x := by linarith
  have hs0 : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have hss : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x := Real.mul_self_sqrt hL0.le
  obtain ⟨hs1, hsL⟩ := sfacts hL1 hs0 hss
  have hT0 : 0 < Real.log x ^ ((1 / 2 : ℝ) - 2 * η) := Real.rpow_pos_of_pos hL0 _
  have hhalf : Real.log x ^ (1 / 2 : ℝ) = Real.sqrt (Real.log x) := (Real.sqrt_eq_rpow _).symm
  have hTs : Real.log x ^ ((1 / 2 : ℝ) - 2 * η) ≤ Real.sqrt (Real.log x) := by
    rw [← hhalf]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hZ0 : 0 < Z := by linarith
  have hlz : 0 < Real.log Z := Real.log_pos (by linarith)
  have hZexp : Z ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
    rw [hhalf]
    calc Z = Real.exp (Real.log Z) := (Real.exp_log hZ0).symm
      _ ≤ Real.exp (Real.sqrt (Real.log x)) := Real.exp_le_exp.mpr (hZL.trans hTs)
  obtain ⟨hR1, hR2⟩ := h1 x hx1 Z hZ hZexp
  obtain ⟨hV1, hV2⟩ := h2 Z hZ
  have hNS := h3 x hx3 Z hZ hZexp
  obtain ⟨hsum, hcSq, hsplit, hSq1, hSq2, hNP, hPN⟩ := hiv ν Z x
  have hP := h5 x hx5
  have hmu' := h6 x hx6 Z hZexp
  have hcSq' : (Par2.cntSq ν Z x : ℝ) = (Par2.cnt 1 ν Z x : ℝ) + (Par2.cnt (-1) ν Z x : ℝ) := by
    exact_mod_cast hcSq
  have hsplit' : (R ν Z x : ℝ) = (Sq ν Z x : ℝ) + (NSq ν Z x : ℝ) := by exact_mod_cast hsplit
  have hSq1' : (Sq ν Z x : ℝ) ≤ (Par2.cntSq ν Z x : ℝ) := by exact_mod_cast hSq1
  have hSq2' : (Par2.cntSq ν Z x : ℝ) ≤ (Sq ν Z x : ℝ) + (ν.natAbs : ℝ) := by exact_mod_cast hSq2
  have hNP' : ((PP ν x).card : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by exact_mod_cast hNP
  have hPN' : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ ((PP ν x).card : ℝ) + (ν.natAbs : ℝ) := by
    exact_mod_cast hPN
  have hLm : Real.log x ^ (-(3 / 2 : ℝ) + η) * (Real.log x * Real.log x ^ ((1 / 2 : ℝ) - 2 * η)) =
      Real.log x ^ (-η) := by
    have ha : Real.log x * Real.log x ^ ((1 / 2 : ℝ) - 2 * η) =
        Real.log x ^ ((1 : ℝ) + ((1 / 2 : ℝ) - 2 * η)) := by
      rw [Real.rpow_add hL0, Real.rpow_one]
    rw [ha, ← Real.rpow_add hL0]
    congr 1; ring
  have hLs : Real.log x * Real.sqrt (Real.log x) ≤ Real.log x ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hsL hL0.le
  have hg3 : (ν.natAbs : ℝ) * (Real.log x * Real.sqrt (Real.log x)) ≤ x := by
    have := mul_le_mul_of_nonneg_left hLs hnu0
    linarith
  have hg4 : 2 * (ν.natAbs : ℝ) * Real.log x ≤ c5 * x := by
    have hLL : Real.log x ≤ Real.log x ^ 2 := by
      calc Real.log x = Real.log x * 1 := (mul_one _).symm
        _ ≤ Real.log x * Real.log x := mul_le_mul_of_nonneg_left hL1 hL0.le
        _ = Real.log x ^ 2 := (sq _).symm
    have := mul_le_mul_of_nonneg_left hLL (by positivity : (0 : ℝ) ≤ 2 * (ν.natAbs : ℝ))
    linarith
  exact core hL1 hs0 hss hT0 hlz hZL hTs hxpos he0 he3 hc2 hc5 hnu0 hP hNP' hPN' hV1 hV2 hR1 hR2 hNS
    hsplit' (Nat.cast_nonneg _) hSq1' hSq2' hcSq' (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsum hmu'
    (Real.rpow_nonneg hL0.le _) hLm (Real.rpow_nonneg hL0.le _) hcdef hCdef hg2 hg3 hg4 hg5

end Par2PlanRoot
