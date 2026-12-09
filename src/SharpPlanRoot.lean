import SharpPlan

/-!
# Root of Sharp: `Sharp.Main1` and `Sharp.Main2` from the intermediates of `SharpPlan`

`main1 : Avg → SqfreeShift → Sharp.Main1`: (i) at `a = μ`, `s q = μ(q - ν)` if `q - ν` is squarefree and `1`
otherwise, so that the main term is `#{q ∈ Q : q - ν squarefree}`; (ii) bounds it below by `c x / L`; the squares cost
at most `#M ≤ √(x + |ν|)`.
`main2 : Avg → RoughShift → Sharp.Main2`: (i) at `a = aw w`, `s q` = the sign of `aw w (q - ν)`, so that the main
term is `∑_{q ∈ Q} |aw w (q - ν)| ≥ cw w · #{q ∈ Q : Rough w (q - ν)} ≥ c x / L` by (iii); the squares cost at most
`√(x + |ν|) (L + cw w) ≤ √(x + |ν|) (L + |C| (L^{1/2} + 1))`.
Both end with the elementary growth comparison `growth`. No analytic input is added here.
-/

namespace SharpPlanRoot

open Finset SharpPlan

/-! ## The two sums of `SharpDefs` are the sum of `Avg` -/

theorem wsum_mu (f : ℕ → ℂ) (ν : ℤ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, ((((ArithmeticFunction.moebius n : ℤ) : ℝ) : ℝ) : ℂ) * Sharp.atInt f ((n : ℤ) + ν)) =
      Sharp.mobSum f ν x := by
  unfold Sharp.mobSum
  apply Finset.sum_congr rfl
  intro n _
  rw [Complex.ofReal_intCast]

theorem wsum_aw (f : ℕ → ℂ) (w : ℝ) (ν : ℤ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, ((aw w n : ℝ) : ℂ) * Sharp.atInt f ((n : ℤ) + ν)) = Sharp.cramDiff f w ν x := by
  unfold Sharp.cramDiff aw
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> push_cast <;> ring

/-! ## Elementary bounds -/

/-- `#M ≤ √(x + |ν|)`. -/
theorem card_Mset_le (ν : ℤ) (x : ℝ) (hx : 0 ≤ x) :
    ((Mset ν x).card : ℝ) ≤ Real.sqrt (x + |(ν : ℝ)|) := by
  have hsub : Mset ν x ⊆ Icc 1 (Nat.sqrt (⌊x⌋₊ + ν.natAbs)) := by
    intro m hm
    simp only [Mset, mem_filter, mem_Icc] at hm
    obtain ⟨⟨h1, _⟩, _, h3⟩ := hm
    refine mem_Icc.mpr ⟨h1, Nat.le_sqrt.mpr ?_⟩
    have hν : ν ≤ |ν| := le_abs_self ν
    have hmm : (m : ℤ) ^ 2 = (m : ℤ) * m := sq _
    push_cast at h3
    have : (m : ℤ) * m ≤ ((⌊x⌋₊ + ν.natAbs : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hc : ((Mset ν x).card : ℝ) ≤ (Nat.sqrt (⌊x⌋₊ + ν.natAbs) : ℝ) := by
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : (Mset ν x).card ≤ Nat.sqrt (⌊x⌋₊ + ν.natAbs))
  refine hc.trans ((Real.nat_sqrt_le_real_sqrt).trans (Real.sqrt_le_sqrt ?_))
  push_cast
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have h2 : ((ν.natAbs : ℕ) : ℝ) = |(ν : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h2]
  linarith

/-- `0 ≤ Λ_w(n) ≤ c_w`. -/
theorem Lw_nonneg_le (w : ℝ) (n : ℕ) : 0 ≤ Moduli.Lw w n ∧ Moduli.Lw w n ≤ cw w := by
  have hprod : 0 ≤ ∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    apply div_nonneg <;> linarith
  have hcw : cw w = ∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
    unfold cw Moduli.Lw
    simp
  unfold Moduli.Lw
  rw [hcw]
  split_ifs
  · rw [mul_one]; exact ⟨hprod, le_rfl⟩
  · rw [mul_zero]; exact ⟨le_rfl, hprod⟩

/-- `|a_w(n)| ≤ log x + c_w` for `1 ≤ n ≤ x`. -/
theorem abs_aw_le (w x : ℝ) (n : ℕ) (h1 : 1 ≤ n) (hn : (n : ℝ) ≤ x) :
    |aw w n| ≤ Real.log x + cw w := by
  obtain ⟨hL0, hL1⟩ := Lw_nonneg_le w n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlogx : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hn
  have hP : 0 ≤ (if n.Prime then Real.log (n : ℝ) else 0) ∧
      (if n.Prime then Real.log (n : ℝ) else 0) ≤ Real.log x := by
    split_ifs
    · exact ⟨hlog0, hlogx⟩
    · exact ⟨le_rfl, hlog0.trans hlogx⟩
  unfold aw
  rw [abs_le]
  constructor <;> linarith [hP.1, hP.2]

/-! ## The growth comparison -/

/-- For `c > 0`, every real `C` and every `ν`: for `x` large, `1 ≤ log x` and
`2 (√(x + |ν|) + 1)(L + |C| (L^{1/2} + 1)) L ≤ c x`. -/
theorem growth (c C : ℝ) (hc : 0 < c) (ν : ℤ) : ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    1 ≤ Real.log x ∧
      2 * ((Real.sqrt (x + |(ν : ℝ)|) + 1) * (Real.log x + |C| * (Real.log x ^ (1 / 2 : ℝ) + 1))) *
          Real.log x ≤ c * x := by
  set K : ℝ := 384 * (1 + 2 * |C|) / c with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (Real.exp 1) (max |(ν : ℝ)| (K ^ 4)), ?_⟩
  intro x hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxν : |(ν : ℝ)| ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : K ^ 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hxe
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  refine ⟨hL1, ?_⟩
  set L := Real.log x with hLdef
  set t : ℝ := x ^ ((1 : ℝ) / 8) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have ht1 : 1 ≤ t := Real.one_le_rpow hx1 (by norm_num)
  have ht8 : t ^ 8 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hLt : L ≤ 8 * t := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 8)
    rw [hLdef, ht]
    calc Real.log x ≤ x ^ ((1 : ℝ) / 8) / (1 / 8) := this
      _ = 8 * x ^ ((1 : ℝ) / 8) := by ring
  have hsq : Real.sqrt (x + |(ν : ℝ)|) ≤ 2 * t ^ 4 := by
    have h4 : x + |(ν : ℝ)| ≤ (2 * t ^ 4) ^ 2 := by nlinarith [ht8]
    calc Real.sqrt (x + |(ν : ℝ)|) ≤ Real.sqrt ((2 * t ^ 4) ^ 2) := Real.sqrt_le_sqrt h4
      _ = 2 * t ^ 4 := Real.sqrt_sq (by positivity)
  have hhalf : L ^ (1 / 2 : ℝ) ≤ L := by
    calc L ^ (1 / 2 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  have hhalf0 : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hKt : K ≤ t ^ 2 := by
    have h8 : K ^ 4 ≤ (t ^ 2) ^ 4 := by rw [← pow_mul]; norm_num; rw [ht8]; exact hxK
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h8
  have hC0 : 0 ≤ |C| := abs_nonneg C
  -- the factors
  have hA : Real.sqrt (x + |(ν : ℝ)|) + 1 ≤ 3 * t ^ 4 := by
    have : 1 ≤ t ^ 4 := one_le_pow₀ ht1
    linarith
  have hA0 : 0 ≤ Real.sqrt (x + |(ν : ℝ)|) + 1 := by positivity
  have hB : L + |C| * (L ^ (1 / 2 : ℝ) + 1) ≤ (1 + 2 * |C|) * L := by
    nlinarith
  have hB0 : 0 ≤ L + |C| * (L ^ (1 / 2 : ℝ) + 1) := by positivity
  have hL0 : 0 ≤ L := by linarith
  calc 2 * ((Real.sqrt (x + |(ν : ℝ)|) + 1) * (L + |C| * (L ^ (1 / 2 : ℝ) + 1))) * L
      ≤ 2 * ((3 * t ^ 4) * ((1 + 2 * |C|) * L)) * L := by
        gcongr
    _ = 6 * (1 + 2 * |C|) * t ^ 4 * (L * L) := by ring
    _ ≤ 6 * (1 + 2 * |C|) * t ^ 4 * ((8 * t) * (8 * t)) := by
        gcongr
    _ = 384 * (1 + 2 * |C|) * t ^ 6 := by ring
    _ = c * K * t ^ 6 := by rw [hK]; field_simp
    _ ≤ c * t ^ 2 * t ^ 6 := by gcongr
    _ = c * x := by rw [← ht8]; ring

/-! ## The roots -/

/-- From `2 E L ≤ c x`, `1 ≤ L`, `0 ≤ E` and `c x / L - E ≤ r`: `(c/2) x / L ≤ r`. -/
theorem final_step (c x L E r : ℝ) (hL : 1 ≤ L) (hE : 2 * E * L ≤ c * x) (hr : c * x / L - E ≤ r) :
    c / 2 * x / L ≤ r := by
  have hL0 : 0 < L := by linarith
  have h1 : E ≤ c / 2 * x / L := by
    rw [le_div_iff₀ hL0]
    linarith
  have h2 : c * x / L = c / 2 * x / L + c / 2 * x / L := by ring
  linarith

theorem main1 (hi : Avg) (hii : SqfreeShift) : Sharp.Main1 := by
  intro hbv hdy ν hν
  obtain ⟨x1, hx1⟩ := hi ν hν
  obtain ⟨c, x2, hc, hx2⟩ := hii hbv hdy ν hν
  obtain ⟨x3, hx3⟩ := growth c 0 hc ν
  refine ⟨c / 2, max (max x1 x2) (max x3 0), by positivity, ?_⟩
  intro x hx
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx0 : 0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  classical
  let a : ℕ → ℝ := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ)
  let s : ℕ → ℝ := fun q => if Squarefree (shiftNat ν q) then a (shiftNat ν q) else 1
  have hs : ∀ q ∈ Qset ν x, s q = 1 ∨ s q = -1 := by
    intro q _
    simp only [s, a]
    split_ifs with h
    · rcases ArithmeticFunction.moebius_eq_or (shiftNat ν q) with h' | h' | h'
      · exact absurd h' (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr h)
      · left; rw [h']; norm_num
      · right; rw [h']; norm_num
    · left; rfl
  obtain ⟨f, hf, hineq⟩ := hx1 x hx1' a s hs
  refine ⟨f, hf, ?_⟩
  have hsum : (∑ n ∈ Icc 1 ⌊x⌋₊, ((a n : ℝ) : ℂ) * Sharp.atInt f ((n : ℤ) + ν)) = Sharp.mobSum f ν x :=
    wsum_mu f ν x
  rw [hsum] at hineq
  have hmain : (∑ q ∈ Qset ν x, a (shiftNat ν q) * s q) =
      (((Qset ν x).filter fun q : ℕ => Squarefree (shiftNat ν q)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [s, a]
    split_ifs with h
    · have h2 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree h
      have h3 : ((ArithmeticFunction.moebius (shiftNat ν q) : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius (shiftNat ν q) : ℤ) : ℝ) = 1 := by
        rw [← Int.cast_mul, ← sq, h2]; norm_num
      rw [h3]; norm_num
    · have h0 : ArithmeticFunction.moebius (shiftNat ν q) = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree h
      rw [h0]; norm_num
  have herr : (∑ m ∈ Mset ν x, |a (shiftNat ν (m ^ 2))|) ≤ ((Mset ν x).card : ℝ) := by
    have : ∀ m ∈ Mset ν x, |a (shiftNat ν (m ^ 2))| ≤ 1 := by
      intro m _
      simp only [a]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc (∑ m ∈ Mset ν x, |a (shiftNat ν (m ^ 2))|) ≤ ∑ _m ∈ Mset ν x, (1 : ℝ) := Finset.sum_le_sum this
      _ = ((Mset ν x).card : ℝ) := by simp
  have hcard := card_Mset_le ν x hx0
  obtain ⟨hL1, hgrow⟩ := hx3 x hx3'
  have hsq0 : 0 ≤ Real.sqrt (x + |(ν : ℝ)|) := Real.sqrt_nonneg _
  have hE : 2 * Real.sqrt (x + |(ν : ℝ)|) * Real.log x ≤ c * x := by
    have : |(0 : ℝ)| = 0 := abs_zero
    rw [this, zero_mul, add_zero] at hgrow
    have hL0 : 0 ≤ Real.log x := by linarith
    have h1 := mul_nonneg (mul_nonneg hsq0 hL0) (sub_nonneg.mpr hL1)
    have h2 := mul_nonneg hL0 hL0
    nlinarith
  have hlow := hx2 x hx2'
  apply final_step c x (Real.log x) (Real.sqrt (x + |(ν : ℝ)|)) _ hL1 hE
  linarith

theorem main2 (hi : Avg) (hiii : RoughShift) : Sharp.Main2 := by
  intro hbv hfl hdy hband ν hν hev
  obtain ⟨x1, hx1⟩ := hi ν hν
  obtain ⟨c, C, x3, hc, hx3⟩ := hiii hbv hfl hdy hband ν hν hev
  obtain ⟨x4, hx4⟩ := growth c C hc ν
  refine ⟨c / 2, max (max x1 x3) (max x4 0), by positivity, ?_⟩
  intro x hx w hw
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx4' : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx0 : 0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  classical
  obtain ⟨hR, hcwC, hpt⟩ := hx3 x hx3' w hw
  let a : ℕ → ℝ := aw w
  let s : ℕ → ℝ := fun q => if 0 ≤ a (shiftNat ν q) then 1 else -1
  have hs : ∀ q ∈ Qset ν x, s q = 1 ∨ s q = -1 := by
    intro q _
    simp only [s]
    split_ifs
    · left; rfl
    · right; rfl
  obtain ⟨f, hf, hineq⟩ := hx1 x hx1' a s hs
  refine ⟨f, hf, ?_⟩
  have hsum : (∑ n ∈ Icc 1 ⌊x⌋₊, ((a n : ℝ) : ℂ) * Sharp.atInt f ((n : ℤ) + ν)) = Sharp.cramDiff f w ν x :=
    wsum_aw f w ν x
  rw [hsum] at hineq
  have hcw0 : 0 ≤ cw w := (Lw_nonneg_le w 1).1
  -- the main term
  have hmain : cw w * (((Qset ν x).filter fun q : ℕ => Rough w (shiftNat ν q)).card : ℝ) ≤
      ∑ q ∈ Qset ν x, a (shiftNat ν q) * s q := by
    have habs : ∀ q ∈ Qset ν x, a (shiftNat ν q) * s q = |a (shiftNat ν q)| := by
      intro q _
      simp only [s]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    rw [Finset.sum_congr rfl habs]
    calc cw w * (((Qset ν x).filter fun q : ℕ => Rough w (shiftNat ν q)).card : ℝ)
        = ∑ _q ∈ (Qset ν x).filter (fun q : ℕ => Rough w (shiftNat ν q)), cw w := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ (Qset ν x).filter (fun q : ℕ => Rough w (shiftNat ν q)), |a (shiftNat ν q)| := by
          apply Finset.sum_le_sum
          intro q hq
          rw [mem_filter] at hq
          exact hpt q hq.1 hq.2
      _ ≤ ∑ q ∈ Qset ν x, |a (shiftNat ν q)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  -- the squares
  have hL1 := (hx4 x hx4').1
  have hgrow := (hx4 x hx4').2
  have herr : (∑ m ∈ Mset ν x, |a (shiftNat ν (m ^ 2))|) ≤ ((Mset ν x).card : ℝ) * (Real.log x + cw w) := by
    have : ∀ m ∈ Mset ν x, |a (shiftNat ν (m ^ 2))| ≤ Real.log x + cw w := by
      intro m hm
      simp only [Mset, mem_filter, mem_Icc] at hm
      obtain ⟨_, h1, h2⟩ := hm
      have he : ((shiftNat ν (m ^ 2) : ℕ) : ℤ) = ((m ^ 2 : ℕ) : ℤ) - ν := by
        unfold shiftNat
        exact Int.toNat_of_nonneg (by linarith)
      apply abs_aw_le
      · have : (1 : ℤ) ≤ ((shiftNat ν (m ^ 2) : ℕ) : ℤ) := by rw [he]; exact h1
        exact_mod_cast this
      · have h3 : ((shiftNat ν (m ^ 2) : ℕ) : ℤ) ≤ ((⌊x⌋₊ : ℕ) : ℤ) := by rw [he]; exact h2
        have h4 : (shiftNat ν (m ^ 2) : ℕ) ≤ ⌊x⌋₊ := by exact_mod_cast h3
        calc ((shiftNat ν (m ^ 2) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h4
          _ ≤ x := Nat.floor_le hx0
    calc (∑ m ∈ Mset ν x, |a (shiftNat ν (m ^ 2))|) ≤ ∑ _m ∈ Mset ν x, (Real.log x + cw w) :=
          Finset.sum_le_sum this
      _ = ((Mset ν x).card : ℝ) * (Real.log x + cw w) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_Mset_le ν x hx0
  have hsq0 : 0 ≤ Real.sqrt (x + |(ν : ℝ)|) := Real.sqrt_nonneg _
  have hLcw0 : 0 ≤ Real.log x + cw w := by linarith
  have hcwC' : cw w ≤ |C| * (Real.log x ^ (1 / 2 : ℝ) + 1) := by
    have h0 : 0 ≤ Real.log x ^ (1 / 2 : ℝ) + 1 := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) (1 / 2 : ℝ)
      linarith
    exact hcwC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) h0)
  set E := Real.sqrt (x + |(ν : ℝ)|) * (Real.log x + cw w) with hEdef
  have herr' : (∑ m ∈ Mset ν x, |a (shiftNat ν (m ^ 2))|) ≤ E :=
    herr.trans (mul_le_mul_of_nonneg_right hcard hLcw0)
  have hE : 2 * E * Real.log x ≤ c * x := by
    have hb : E ≤ (Real.sqrt (x + |(ν : ℝ)|) + 1) *
        (Real.log x + |C| * (Real.log x ^ (1 / 2 : ℝ) + 1)) := by
      rw [hEdef]
      have hB0 : 0 ≤ Real.log x + |C| * (Real.log x ^ (1 / 2 : ℝ) + 1) := by
        have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) (1 / 2 : ℝ)
        positivity
      calc Real.sqrt (x + |(ν : ℝ)|) * (Real.log x + cw w)
          ≤ Real.sqrt (x + |(ν : ℝ)|) * (Real.log x + |C| * (Real.log x ^ (1 / 2 : ℝ) + 1)) := by
            gcongr
        _ ≤ (Real.sqrt (x + |(ν : ℝ)|) + 1) *
            (Real.log x + |C| * (Real.log x ^ (1 / 2 : ℝ) + 1)) := by
            nlinarith
    have hL0 : 0 ≤ Real.log x := by linarith
    nlinarith
  have hre : c * x / Real.log x - E ≤ (Sharp.cramDiff f w ν x).re := by linarith
  exact (final_step c x (Real.log x) E _ hL1 hE hre).trans (Complex.re_le_norm _)

end SharpPlanRoot
