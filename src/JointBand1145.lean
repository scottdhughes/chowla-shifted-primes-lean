import JointFinite1145
import Growth1029
import MertensFirstDefs

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace JointBand1145
open JointFinite1145

theorem band_bounds (hpins : MobPlan.DefsPins) (x κ θ c : ℝ)
    (hx : 1 < x) (hc : 2 ≤ c)
    (W : Finset (Fin (MobPlan.Nstar x κ θ c))) {p : ℕ}
    (hp : p ∈ MobPlan.bandPrimes x κ θ c W) :
    p.Prime ∧ Real.exp (Real.log x ^ κ) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ θ) := by
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  have hband := (hpins.2.2.2.2.2.1 x κ c i.val p).mp hpi
  have hN := (hpins.2.2.1 x κ θ c hx (by linarith) i.val).mp i.isLt
  have hLpos : 0 < Real.log x ^ κ := Real.rpow_pos_of_pos (Real.log_pos hx) κ
  have hpow : (1 : ℝ) ≤ (8 * c)^i.val := one_le_pow₀ (by linarith)
  have hbw : Real.log x ^ κ ≤ MobPlan.bw x κ c i.val := by
    simpa only [MobPlan.bw, mul_one] using
      (mul_le_mul_of_nonneg_left hpow hLpos.le)
  exact ⟨hband.1, (Real.exp_le_exp.mpr hbw).trans_lt hband.2.1,
    hband.2.2.trans (Real.exp_le_exp.mpr hN)⟩

theorem band_admissible (hpins : MobPlan.DefsPins) (x κ θ c : ℝ)
    (fa : ℕ) (ν : ℤ) (hx : 1 < x) (hc : 2 ≤ c) (ha : 1 ≤ fa) (hν : ν ≠ 0)
    (hbig : max (2 : ℝ) (((fa : ℤ) * ν).natAbs : ℝ) < Real.exp (Real.log x ^ κ))
    (W : Finset (Fin (MobPlan.Nstar x κ θ c))) :
    ∀ p ∈ MobPlan.bandPrimes x κ θ c W,
      p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ (fa : ℤ) * ν := by
  intro p hp
  have hb := band_bounds hpins x κ θ c hx hc W hp
  have h2 : (2 : ℝ) < p := (le_max_left _ _).trans_lt (hbig.trans hb.2.1)
  have habs : ((((fa : ℤ) * ν).natAbs : ℕ) : ℝ) < p :=
    (le_max_right _ _).trans_lt (hbig.trans hb.2.1)
  refine ⟨hb.1, by exact_mod_cast h2, ?_⟩
  intro hd
  have hnonzero : (fa : ℤ) * ν ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show fa ≠ 0 by omega)) hν
  have hd' : p ∣ ((fa : ℤ) * ν).natAbs := Int.natCast_dvd.mp hd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hnonzero) hd'
  have : ((p : ℕ) : ℝ) ≤ ((fa : ℤ) * ν).natAbs := by exact_mod_cast hle
  linarith

theorem small_primes_eq (z : ℝ) : smallPrimes z = Nat.primesLE ⌊z⌋₊ := by
  ext p
  simp only [smallPrimes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩

theorem moment_cap (C : ℝ)
    (hC : ∀ t : ℝ, 2 ≤ t → |MertensV3.primeLogSum t - Real.log t| ≤ C)
    (B : ℝ) (hB : Real.log 2 ≤ B) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ (p : ℝ) ≤ Real.exp B) :
    (∑ p ∈ Q, Real.log p / p) ≤ B + C := by
  have hcap : 2 ≤ Real.exp B := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
         _ ≤ _ := Real.exp_le_exp.mpr hB
  have hsub : Q ⊆ smallPrimes (Real.exp B) :=
    fun p hp => (small_mem _ _).mpr (hQ p hp)
  calc
    _ ≤ ∑ p ∈ smallPrimes (Real.exp B), Real.log p / p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
    _ = MertensV3.primeLogSum (Real.exp B) := by rw [small_primes_eq]; rfl
    _ ≤ _ := by
      have h := (abs_le.mp (hC _ hcap)).2
      rw [Real.log_exp] at h
      linarith

theorem cz_small (z : ℝ) (hz : z < 2) : Rough.cZ z = 1 := by
  have he : smallPrimes z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hh := (small_mem z p).mp hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hh.1.two_le
    linarith [hh.2]
  have h := cz_density z
  simpa [he, density] using h

/-- A single threshold in log x controls both sieve levels. -/
theorem log_conditions (κ θ C : ℝ) (M : ℕ) (hκ : 0 < κ) (hθpos : 0 < θ) (hθ : θ < 1) :
    ∀ᶠ x : ℝ in atTop,
      1 < x ∧ 48 ≤ Real.log x ∧
      max 2 (M : ℝ) < Real.exp (Real.log x ^ κ) ∧
      Real.log 2 ≤ Real.log x ^ θ ∧
      10 * Real.log (Real.log x) ≤ Real.log x / 12 ∧
      4 * (Real.log x ^ (1/2 : ℝ) + Real.log x ^ θ + 2 * C) ≤ Real.log x / 12 := by
  have hs := MobRootLocal1029.rpow_linear_small (1/2) (1/192) (by norm_num) (by norm_num)
  have ht := MobRootLocal1029.rpow_linear_small θ (1/192) hθ (by norm_num)
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1/240)
  have hp := (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop)).eventually
    (eventually_gt_atTop (max 2 (M : ℝ)))
  have hθbig := ((tendsto_rpow_atTop hθpos).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (Real.log 2))
  have hslow : ∀ᶠ L : ℝ in atTop,
      48 ≤ L ∧ 10 * Real.log L ≤ L/12 ∧ 4*(L^(1/2 : ℝ)+L^θ+2*C) ≤ L/12 := by
    filter_upwards [hs, ht, hl, eventually_ge_atTop (max 48 (384*C))]
      with L hs ht hl hL
    have hL6 : 48 ≤ L := (le_max_left _ _).trans hL
    have hLpos : 0 < L := by linarith
    have hcl : 384*C ≤ L := (le_max_right _ _).trans hL
    have hlog : Real.log L ≤ (1/240 : ℝ)*L := by
      apply (le_abs_self _).trans
      simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hLpos] using hl
    exact ⟨hL6, by linarith, by linarith⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hslow, hp, hθbig,
    eventually_gt_atTop (1 : ℝ)] with x hslow hp hb hx
  exact ⟨hx, hslow.1, hp, hb, hslow.2.1, hslow.2.2⟩

end JointBand1145
