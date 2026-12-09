import TailFactor1329

open Finset Titch Filter Topology
namespace DiscTail1329

lemma small_norm_prod_sub_one {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (ht : ∑ i ∈ t, ‖f i - 1‖ ≤ 1) :
    ‖∏ i ∈ t, f i - 1‖ ≤ 2 * ∑ i ∈ t, ‖f i - 1‖ := by
  have hn : 0 ≤ ∑ i ∈ t, ‖f i - 1‖ := sum_nonneg (fun i _ => norm_nonneg _)
  have hprod := t.norm_prod_one_add_sub_one_le (fun i => f i - 1)
  simp only [add_sub_cancel] at hprod
  have hexp := Real.abs_exp_sub_one_le (x := ∑ i ∈ t, ‖f i - 1‖)
    (by rw [abs_of_nonneg hn]; exact ht)
  calc _ ≤ Real.exp (∑ i ∈ t, ‖f i - 1‖) - 1 := hprod
    _ ≤ |Real.exp (∑ i ∈ t, ‖f i - 1‖) - 1| := le_abs_self _
    _ ≤ 2 * |∑ i ∈ t, ‖f i - 1‖| := hexp
    _ = _ := by rw [abs_of_nonneg hn]

theorem discBound : TitchPlan.DiscBound := by
  classical
  intro k h _hk hh
  let K : ℝ := 4 * Real.exp 1 * (2 ^ (k + 2) + 4)
  let M : ℝ := Real.exp (∑' q, b k h q)
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 0 < M := Real.exp_pos _
  refine ⟨max (Real.exp 4) (max (h.natAbs : ℝ) K), 2 * M * K, ?_⟩
  intro w s hw hdisc
  have hwexp : Real.exp 4 ≤ w := (le_max_left _ _).trans hw
  have hhw : (h.natAbs : ℝ) ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
  have hKw : K ≤ w := (le_max_right _ _).trans ((le_max_right _ _).trans hw)
  have hw2 : 2 ≤ w := by
    have hx := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hw0 : 0 < w := by linarith
  have hlog4 : 4 ≤ Real.log w := by
    have hx := Real.log_le_log (Real.exp_pos (4 : ℝ)) hwexp
    simpa only [Real.log_exp] using hx
  have hlog : 2 ≤ Real.log w := by linarith
  have hs : 1 - 1 / Real.log w ≤ s.re := by
    have hr := Complex.re_le_norm ((1 : ℂ) - s)
    rw [norm_sub_rev] at hr
    simp only [Complex.sub_re, Complex.one_re] at hr
    linarith
  have hdhalf : 1 / Real.log w ≤ 1/2 :=
    (div_le_div_iff₀ (by linarith : 0 < Real.log w) (by norm_num)).mpr (by linarith)
  have hsHalf : 1/2 ≤ s.re := by linarith
  have hspos : 0 < s.re := by linarith
  have hlim : Tendsto (fun t : Finset Nat.Primes => ∏ q ∈ t, locFactor k h q s)
      atTop (𝓝 (A k h s)) := (OwnerTitch.multPin k h s hh hspos).2.hasProd
  apply le_of_tendsto ((tendsto_const_nhds.sub hlim).norm)
  filter_upwards [eventually_ge_atTop (smallPrimes w)] with t ht
  have htail : ∀ q ∈ t \ smallPrimes w, w < ((q : ℕ) : ℝ) := by
    intro q hq
    have hn := (mem_sdiff.mp hq).2
    exact lt_of_not_ge (fun hle => hn ((mem_smallPrimes w hw0.le q).mpr hle))
  have hsum : ∑ q ∈ t \ smallPrimes w, ‖locFactor k h q s - 1‖ ≤ K / w :=
    tail_sum_bound k h hh w hw2 hhw hlog s hs _ htail
  have hsum1 : ∑ q ∈ t \ smallPrimes w, ‖locFactor k h q s - 1‖ ≤ 1 :=
    hsum.trans ((div_le_one hw0).mpr hKw)
  have hprod : ‖∏ q ∈ t \ smallPrimes w, locFactor k h q s - 1‖ ≤ 2 * (K / w) :=
    (small_norm_prod_sub_one _ _ hsum1).trans (by gcongr)
  have heq : Aw k h w s - ∏ q ∈ t, locFactor k h q s =
      (∏ q ∈ smallPrimes w, locFactor k h q s) *
        (1 - ∏ q ∈ t \ smallPrimes w, locFactor k h q s) := by
    rw [Aw_eq_prod, ← Finset.prod_sdiff ht]
    ring
  change ‖Aw k h w s - ∏ q ∈ t, locFactor k h q s‖ ≤ _
  rw [heq, norm_mul, norm_sub_rev]
  calc _ ≤ M * (2 * (K / w)) := by
        exact mul_le_mul (norm_prod_uniform k h hh _ s hsHalf) hprod (norm_nonneg _) hM.le
    _ = _ := by ring

end DiscTail1329
