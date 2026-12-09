import SqUnmarkedPrimes1434
import MobPinsBase1034

set_option maxHeartbeats 800000

namespace SqUnmarked1434
open Finset Classical Filter
open scoped Topology

lemma band_facts (x κ θ c : ℝ) (hx : 1 < x) (hc : 2 ≤ c)
    (p : ℕ) (hp : p ∈ MobPlan.bandPrimes x κ θ c univ) :
    p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ) := by
  obtain ⟨i, _, hpi⟩ := mem_biUnion.mp hp
  have hi := (MobPins1034.nstar_iff x κ θ c hx (by linarith) i).mp i.isLt
  have hband := (MobPins1034.band_mem x κ c i p).mp hpi
  exact ⟨hband.1, hband.2.2.trans (Real.exp_le_exp.mpr hi)⟩

lemma unmarked_coprime (x κ θ c : ℝ) (n : ℕ)
    (hn : Amp.varpi (MobPlan.bands x κ θ c) n < 1) :
    Nat.Coprime n (∏ p ∈ MobPlan.bandPrimes x κ θ c univ, p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  obtain ⟨i, _, hpi⟩ := mem_biUnion.mp hp
  have hprime : p.Prime := (mem_filter.mp hpi).2.1
  apply Nat.coprime_comm.mp
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have hi : i ∈ univ.filter (fun i => 1 ≤ Amp.omega (MobPlan.bands x κ θ c) i n) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change 1 ≤ ((MobPlan.bands x κ θ c i).filter (fun q => q ∣ n)).card
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpi, hd⟩⟩
  have : 1 ≤ Amp.varpi (MobPlan.bands x κ θ c) n :=
    card_pos.mpr ⟨i, hi⟩
  omega

lemma model_sum_le (hVF : SqModel.VwFactor) (ν : ℤ) (hν : ν ≠ 0) (x κ θ c y w : ℝ) :
    ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun n : ℕ =>
      Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) < 1),
      ‖Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν)‖ ≤
    B ν * ∑ n ∈ Ioc ⌊y⌋₊ ⌊2*y⌋₊,
      Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ MobPlan.bandPrimes x κ θ c univ, p)
        then F ν w m else 0) ((n : ℤ) + ν) := by
  rw [mul_sum, sum_filter]
  apply sum_le_sum
  intro n hn
  by_cases hvar : Amp.varpi (MobPlan.bands x κ θ c) (((n : ℤ) + ν).toNat) < 1
  · rw [if_pos hvar]
    have hco := unmarked_coprime x κ θ c _ hvar
    have heq : Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ MobPlan.bandPrimes x κ θ c univ, p)
        then F ν w m else 0) ((n : ℤ) + ν) = Trunc.atR (F ν w) ((n : ℤ) + ν) := by
      unfold Trunc.atR
      split_ifs <;> simp_all
    rw [heq]
    exact model_domination hVF ν hν w _
  · rw [if_neg hvar]
    apply mul_nonneg ((zero_le_one).trans (B_one_le ν))
    unfold Trunc.atR
    split_ifs
    · dsimp only
      split_ifs
      · exact (F_mult ν w).2.2 _
      · exact le_rfl
    · exact le_rfl

lemma linear_small (θ : ℝ) (hθ : θ < 1) :
    ∀ᶠ L : ℝ in atTop, L ^ θ ≤ L / 4 := by
  have ht0 := tendsto_rpow_neg_atTop (y := 1 - θ) (by linarith : 0 < 1 - θ)
  have ht : Tendsto (fun L : ℝ => L ^ (θ - 1)) atTop (𝓝 0) := by
    convert ht0 using 1 <;> congr 1 <;> ring
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),
    eventually_gt_atTop (0 : ℝ)] with L h hL
  have hi : L ^ θ = L ^ (θ-1) * L := by
    calc
      L ^ θ = L ^ ((θ - 1) + 1) := by congr 1; ring
      _ = L ^ (θ - 1) * L := by rw [Real.rpow_add hL, Real.rpow_one]
  rw [hi]
  nlinarith

lemma large (θ U : ℝ) (hθ : θ < 1) :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ 1 ≤ Real.log x ∧ 6 * Real.log 2 ≤ Real.log x ∧
      max U 3 ≤ x ^ (1/2 : ℝ) / 2 ∧
      Real.exp (Real.log x ^ θ) ≤ x ^ (1/2 : ℝ) / 2 := by
  have hU := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually
    (eventually_ge_atTop (2 * max U 3))
  have hL := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (6*Real.log 2)))
  filter_upwards [hU, hL, Real.tendsto_log_atTop.eventually (linear_small θ hθ),
    eventually_gt_atTop (1 : ℝ)] with x hU hL hsmall hx
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hx, (le_max_left _ _).trans hL, (le_max_right _ _).trans hL, by linarith, ?_⟩
  have h1 : Real.log x ^ θ + Real.log 2 ≤ Real.log x / 2 := by linarith [le_max_right 1 (6*Real.log 2)]
  have hh := Real.exp_le_exp.mpr h1
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hh
  have hxp : x ^ (1/2 : ℝ) = Real.exp (Real.log x / 2) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    ring
  rw [hxp]
  linarith

end SqUnmarked1434
