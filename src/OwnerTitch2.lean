import OwnerTitch

/-! Consistency checks of `TitchDefs`, continued: `Titch.AnalyticPin`, `Titch.OnePin`,
`Titch.LeadPin`, `Titch.SumPin`. -/

namespace OwnerTitch

open Finset Titch Filter Topology

lemma differentiable_locFactor (k : ℕ) (h : ℤ) (q : ℕ) (hq : q.Prime) :
    Differentiable ℂ (locFactor k h q) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  obtain ⟨z, hz, hzd⟩ : ∃ z : ℂ → ℂ, (∀ s, z s = (q : ℂ) ^ (-s)) ∧ Differentiable ℂ z :=
    ⟨_, fun _ => rfl, fun s => (differentiableAt_id.neg).const_cpow (Or.inl hq0)⟩
  by_cases hd : (q : ℤ) ∣ h
  · have : locFactor k h q = fun s => (q : ℂ) / ((q : ℂ) - 1) * (1 - z s) ^ k := by
      funext s; simp [locFactor, hd, hz]
    rw [this]; fun_prop
  · have : locFactor k h q =
        fun s => (q : ℂ) / ((q : ℂ) - 1) * (1 - (1 - z s) ^ k / ((q : ℂ) - 1)) := by
      funext s; simp [locFactor, hd, hz]
    rw [this]; fun_prop

theorem zeta1_analytic (s : ℂ) : AnalyticAt ℂ zeta1 s := by
  have hne : ∀ t : ℂ, t ≠ 1 → AnalyticAt ℂ zeta1 t := by
    intro t ht
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hd : DifferentiableOn ℂ (fun s : ℂ => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) := by
      intro u hu
      have : DifferentiableAt ℂ riemannZeta u := differentiableAt_riemannZeta hu
      exact (((differentiableAt_id).sub_const 1).mul this).differentiableWithinAt
    have ha : AnalyticAt ℂ (fun s : ℂ => (s - 1) * riemannZeta s) t :=
      hd.analyticAt (hopen.mem_nhds ht)
    refine ha.congr ?_
    filter_upwards [hopen.mem_nhds ht] with u hu
    have hu' : u ≠ 1 := hu
    simp [zeta1, hu']
  rcases eq_or_ne s 1 with rfl | hs
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hne u hu).differentiableAt
    · rw [← continuousWithinAt_compl_self]
      have h1 : Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
        riemannZeta_residue_one
      have h2 : zeta1 1 = 1 := by simp [zeta1]
      unfold ContinuousWithinAt
      rw [h2]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : u ≠ 1 := hu
      simp [zeta1, hu']
  · exact hne s hs

theorem A_differentiableOn (k : ℕ) (h : ℤ) (hh : h ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    DifferentiableOn ℂ (A k h) {s : ℂ | δ < s.re} := by
  classical
  have hKopen : IsOpen {s : ℂ | δ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  set g : ℕ → ℝ := fun n => 2 ^ (k + 2) * ((n : ℝ) ^ (-δ) / n) + 4 * (1 / (n : ℝ) ^ 2) with hg
  have hinj : Function.Injective (fun q : Nat.Primes => (q : ℕ)) := Nat.Primes.coe_nat_injective
  have hu : Summable (fun q : Nat.Primes => g (q : ℕ)) :=
    (summable_majorant k δ hδ).comp_injective hinj
  have hfin : {q : Nat.Primes | ((q : ℕ) : ℤ) ∣ h}.Finite := by
    refine Set.Finite.subset ((Set.finite_Icc 0 h.natAbs).preimage hinj.injOn) ?_
    intro q hq
    have : (q : ℕ) ∣ h.natAbs := Int.natCast_dvd.mp hq
    exact ⟨Nat.zero_le _, Nat.le_of_dvd (Int.natAbs_pos.mpr hh) this⟩
  have hbound : ∀ᶠ q : Nat.Primes in cofinite, ∀ s ∈ {s : ℂ | δ < s.re},
      ‖locFactor k h (q : ℕ) s - 1‖ ≤ g (q : ℕ) := by
    refine Filter.eventually_cofinite.mpr (hfin.subset ?_)
    intro q hq
    by_contra hd
    apply hq
    intro s hs
    have hs' : δ < s.re := hs
    have h1 := factor_bound k h s (hδ.trans hs') (q : ℕ) q.prop hd
    have hq1 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.prop.one_le
    have h2 : ((q : ℕ) : ℝ) ^ (-s.re) ≤ ((q : ℕ) : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have h3 : ((q : ℕ) : ℝ) ^ (-s.re) / ((q : ℕ) : ℝ) ≤ ((q : ℕ) : ℝ) ^ (-δ) / ((q : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right h2 (by linarith)
    have h4 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
    calc ‖locFactor k h (q : ℕ) s - 1‖
        ≤ 2 ^ (k + 2) * (((q : ℕ) : ℝ) ^ (-s.re) / ((q : ℕ) : ℝ)) + 4 * (1 / ((q : ℕ) : ℝ) ^ 2) := h1
      _ ≤ g (q : ℕ) := by simp only [hg]; nlinarith
  have hcts : ∀ q : Nat.Primes, ContinuousOn (fun s : ℂ => locFactor k h (q : ℕ) s - 1)
      {s : ℂ | δ < s.re} := fun q =>
    ((differentiable_locFactor k h (q : ℕ) q.prop).sub_const 1).continuous.continuousOn
  have H := Summable.hasProdLocallyUniformlyOn_one_add
    (f := fun (q : Nat.Primes) (s : ℂ) => locFactor k h (q : ℕ) s - 1) hKopen hu hbound hcts
  have hD : DifferentiableOn ℂ (fun s : ℂ => ∏' q : Nat.Primes, (1 + (locFactor k h (q : ℕ) s - 1)))
      {s : ℂ | δ < s.re} := by
    refine TendstoLocallyUniformlyOn.differentiableOn H (.of_forall fun t => ?_) hKopen
    have : (fun s : ℂ => ∏ q ∈ t, (1 + (locFactor k h ((q : Nat.Primes) : ℕ) s - 1))) =
        fun s : ℂ => ∏ q ∈ t, locFactor k h ((q : Nat.Primes) : ℕ) s := by
      funext s; simp
    rw [this]
    exact DifferentiableOn.fun_finsetProd
      (fun q _ => (differentiable_locFactor k h (q : ℕ) q.prop).differentiableOn)
  have hA : A k h = fun s : ℂ => ∏' q : Nat.Primes, (1 + (locFactor k h (q : ℕ) s - 1)) := by
    funext s; simp [A]
  rw [hA]; exact hD

theorem analyticPin : Titch.AnalyticPin := by
  refine ⟨zeta1_analytic, fun k h hh s hs => ?_⟩
  have hKopen : IsOpen {u : ℂ | s.re / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (A_differentiableOn k h hh (s.re / 2) (by linarith)).analyticAt
    (hKopen.mem_nhds (by show s.re / 2 < s.re; linarith))

lemma locFactor_one_one (h : ℤ) (q : ℕ) (hq : q.Prime) : locFactor 1 h q 1 = 1 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hq1 : (q : ℂ) - 1 ≠ 0 := by
    have : ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by linarith : (q : ℝ) - 1 ≠ 0)
  have hz : (q : ℂ) ^ (-(1 : ℂ)) = (q : ℂ)⁻¹ := Complex.cpow_neg_one _
  unfold locFactor
  split_ifs
  · rw [hz]; field_simp
  · rw [hz]; field_simp

lemma A_one_one (h : ℤ) : A 1 h 1 = 1 := by
  unfold A
  have : (fun q : Nat.Primes => locFactor 1 h (q : ℕ) 1) = fun _ => 1 := by
    funext q; exact locFactor_one_one h (q : ℕ) q.prop
  rw [this]; exact tprod_one

theorem leadPin : Titch.LeadPin := by
  intro k h _ _
  simp [resCoeff, zeta1]

theorem onePin : Titch.OnePin := by
  intro h T _
  simp [Q, ResPoly, resCoeff, zeta1, A_one_one]

open LSeries.notation in
theorem sumPin : Titch.SumPin := by
  intro H k hk
  obtain ⟨K, hK⟩ := H k hk
  refine ⟨K, fun X hX => ?_⟩
  have hsup : ∀ m : ℕ, m ∉ ({1} : Finset ℕ) → ‖(δ m : ℂ)‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
    intro m hm
    have : m ≠ 1 := by simpa using hm
    simp [LSeries.delta, this]
  have hs : Summable (fun m : ℕ => ‖(δ m : ℂ)‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
    summable_of_ne_finset_zero hsup
  have ht : ∑' m : ℕ, ‖(δ m : ℂ)‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [tsum_eq_sum hsup]; simp [LSeries.delta]
  have h1 := hK δ 1 X hX hs ht
  have hconv : ∀ N ∈ Icc 1 ⌊X⌋₊, (∑ d ∈ N.divisors, dk k d * δ (N / d)) = dk k N := by
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    rw [Finset.sum_eq_single N]
    · simp [LSeries.delta, Nat.div_self hN1]
    · intro d hd hne
      have hdN : d ∣ N := Nat.dvd_of_mem_divisors hd
      have : N / d ≠ 1 := by
        intro h1
        apply hne
        have := Nat.div_mul_cancel hdN
        rw [h1, one_mul] at this
        exact this
      simp [LSeries.delta, this]
    · intro hN'
      exact absurd (Nat.mem_divisors_self N (by omega)) hN'
  rw [Finset.sum_congr rfl hconv, LSeries_delta, mul_one] at h1
  exact h1


end OwnerTitch
