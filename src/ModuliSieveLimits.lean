import ModuliSliceGeometry

namespace ModuliSieveLimits
open Filter Finset ModuliPlan ModuliSieveCore ModuliSliceGeometry
open scoped Topology

lemma log_power_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ => Real.log x ^ k κ) atTop atTop :=
  (tendsto_rpow_atTop (k_pos hκ)).comp Real.tendsto_log_atTop

lemma wLast_tendsto (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (wLast N κ) atTop atTop := by
  exact (log_power_tendsto hκ).atTop_mul_const (by positivity : (0 : ℝ) < 16^N)

lemma sigma_as_power (N : ℕ) (κ x : ℝ) :
    sigma N κ x = (∑ i : Fin (N+1), (16 : ℝ)^i.val) * Real.log x ^ k κ := by
  simp only [sigma, w, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma small_power {κ : ℝ} (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ k κ ≤ Real.log x / 2 := by
  have ht : Tendsto (fun x : ℝ => Real.log x ^ (-(1-k κ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith [k_lt_one κ])).comp Real.tendsto_log_atTop
  have he : ∀ᶠ x : ℝ in atTop, Real.log x ^ (-(1-k κ)) < 1/(2*C) :=
    ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1/(2*C)))
  filter_upwards [he, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with x hx hL
  have hh : Real.log x ^ (-(1-k κ)) = Real.log x ^ k κ / Real.log x := by
    rw [show -(1-k κ) = k κ - 1 by ring, Real.rpow_sub hL, Real.rpow_one]
  rw [hh, div_lt_iff₀ hL] at hx
  rw [one_div_mul_eq_div] at hx
  have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2*C)).mp hx
  nlinarith

lemma phi_tendsto (N : ℕ) (κ : ℝ) : Tendsto (phi N κ) atTop atTop := by
  let C : ℝ := (3/2 : ℝ) * ∑ i : Fin (N+1), (16 : ℝ)^i.val
  have hC : 0 < C := by
    dsimp [C]
    apply mul_pos (by norm_num)
    exact Finset.sum_pos (by intros; positivity) (by simp)
  have hs := small_power (κ := κ) C hC
  have ht : Tendsto (fun x : ℝ => Real.exp (Real.log x / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  dsimp [phi, Y0]
  rw [le_div_iff₀ (Real.exp_pos _)]
  have hbound : Real.log x / 2 + (3/2 : ℝ)*sigma N κ x ≤ Real.log x := by
    rw [sigma_as_power]
    dsimp [C] at hx
    nlinarith
  change Real.exp (Real.log x / 2) * Real.exp ((3/2 : ℝ)*sigma N κ x) ≤ x
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr hbound).trans_eq (Real.exp_log hx0)

lemma slice_eventually (ν : ℤ) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, ∀ h ∈ moduli ν N κ x, ∀ a : Prefix N κ x,
      ModuliPlanPatch.SliceFacts ν N κ x h (prefixProd N κ x a) := by
  have hφ := (phi_tendsto N κ).eventually (eventually_gt_atTop (2 * (ν.natAbs : ℝ)))
  have hw := (wLast_tendsto N hκ).eventually
    (eventually_gt_atTop (10 * (|Real.log 2| + |Real.log 5| + 1)))
  filter_upwards [hφ, hw, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (2 * (ν.natAbs : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 0)] with x hφ hw hx hν hL
  intro h hh a
  have hs := sigmaPrefix_le (N := N) (κ := κ) hL
  have hm := mem_moduli hh
  apply slice_of_bounds a hh hx hν hL
  · nlinarith [le_abs_self (Real.log 2), abs_nonneg (Real.log 5)]
  · nlinarith [le_abs_self (Real.log 5), abs_nonneg (Real.log 2)]
  · linarith [hm.2.1]

/-- Large enough bands exclude every sieve prime, including 2. -/
lemma bands_eventually (ν : ℤ) (B : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧ 2 ≤ W B x ∧
      max (z B x : ℝ) 2 < Real.exp (Real.log x ^ k κ) := by
  let m : ℝ := max B 1
  have hm : 0 < m := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right B 1)
  have hlittle := (isLittleO_log_rpow_atTop (k_pos hκ)).bound
    (c := 1/(4*m)) (by positivity)
  have hlogsmall := Real.tendsto_log_atTop.eventually hlittle
  have hpow := (log_power_tendsto hκ).eventually (eventually_gt_atTop (4*(Real.log 2+1)))
  have hL := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hlogsmall, hpow, hL] with x hx hpow hL
  have hL0 : 0 < Real.log x := by linarith
  have hlogL : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  have ht : 0 ≤ Real.log x ^ k κ := Real.rpow_nonneg hL0.le _
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogL, abs_of_nonneg ht] at hx
  have hW : 2 ≤ W B x := by
    apply le_trans hL
    unfold W
    exact Real.self_le_rpow_of_one_le (by linarith) (le_max_right B 1)
  have hWpos : 0 < W B x := by linarith
  have hlog : Real.log 2 + m * Real.log (Real.log x) < Real.log x ^ k κ := by
    rw [one_div_mul_eq_div] at hx
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4*m)).mp hx
    nlinarith
  have htw : 2 * W B x < Real.exp (Real.log x ^ k κ) := by
    have he := Real.exp_lt_exp.mpr hlog
    simpa [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      W, m, Real.rpow_def_of_pos hL0, mul_comm] using he
  have hz : (z B x : ℝ) ≤ W B x + 1 := by
    unfold z
    push_cast
    linarith [Nat.floor_le hWpos.le]
  refine ⟨by linarith, hW, max_lt ?_ ?_⟩ <;> linarith

end ModuliSieveLimits
