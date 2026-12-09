import OmModelDefs
import OwnerOmModelPins
import OwnerOmegaBridge

/-!
# Consumer check for OmModel

`comb : OmModel.MarkedCofBody → OmModel.MarkedModelBody → CombBody`: the two frozen bodies give, with ONE `K_0`
and one exponent `B`, uniformly in `|z| = 1`,
`|∑_{y<n≤2y} Λ(n) z^{Ω(n+2)} 1_{ϖ(n+2) ≥ K_0} − ∑_{y<n≤2y, n odd} z^{Ω(n+2)} v_w(n+2) 1_{ϖ(n+2) ≥ K_0}| ≤ K y L^{−A}`.
`model_reindex`: the model sum in the variable `N = n + 2`, with `v_w = Π(w) h_w` (`OwnerOmegaBridge.vw_eq`): the
sum over odd `N` of `OmegaSD.SDBody`.
-/

namespace OwnerOmCompare

open Finset

/-- The two bodies combined. -/
def CombBody : Prop :=
  ∀ A : ℝ, 0 < A → ∀ (c κ θ θ' : ℝ), 2 ≤ c → 0 < κ → κ < θ → θ < θ' → 2 * θ' + 3 * κ < 1 →
    ∃ (B : ℝ) (K0 : ℕ), 1 ≤ K0 ∧ ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (z : ℂ) (w : ℝ), ‖z‖ = 1 → Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * OmModel.zOm z (n + 2) else 0) -
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              OmModel.zOm z (n + 2) * ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) else 0)‖ ≤
          K * y * Real.log x ^ (-A)

theorem comb (h1 : OmModel.MarkedCofBody) (h2 : OmModel.MarkedModelBody) : CombBody := by
  intro A hA c κ θ θ' hc hκ hκθ hθθ' hsum
  obtain ⟨B, hB⟩ := h1 1 le_rfl A hA
  obtain ⟨K0, hK0, hK0'⟩ := hB c κ θ θ' 1 hc hκ hκθ hθθ' hsum le_rfl
  obtain ⟨Ka, xa, ha⟩ := hK0' 2 (by norm_num)
  obtain ⟨B1, Kb, xb, hb⟩ := h2 A c κ θ K0 hA hc hκ hκθ (by linarith) hK0
  refine ⟨max B B1, K0, hK0, Ka + Kb, max (max xa xb) (Real.exp 1), ?_⟩
  intro x hx y hy1 hy2 z w hz hw1 hw2
  have hxa : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hL : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hxe)]
    exact hxe
  have hwB : Real.log x ^ B ≤ w :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_left B B1)) hw1
  have hwB1 : Real.log x ^ B1 ≤ w :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_right B B1)) hw1
  obtain ⟨hD, hC, hτ⟩ := OwnerOmModelPins.zOmMultD z hz
  have e1 := ha x hxa y hy1 hy2 (OmModel.zOm z) w hC hτ hwB hw2
  have e2 := hb x hxb y hy1 hy2 z w hz hwB1 hw2
  obtain ⟨hs1, hs2, -, -, -⟩ := OwnerOmModelPins.shiftPin
  have r1 : ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
        (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ) *
          (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) ((((1 : ℕ) : ℤ) * (n : ℤ) + 2).toNat) then
            Mob.atInt (OmModel.zOm z) (((1 : ℕ) : ℤ) * (n : ℤ) + 2) else 0) =
      ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
          (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * OmModel.zOm z (n + 2) else 0) -
        ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
          (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
            ((Cof2.Lw w n : ℝ) : ℂ) * OmModel.zOm z (n + 2) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have ht : (((1 : ℕ) : ℤ) * (n : ℤ) + 2).toNat = n + 2 := by
      rw [(hs1 n).1]; exact Int.toNat_natCast _
    rw [ht, hs2 (OmModel.zOm z) n]
    split_ifs
    · push_cast; ring
    · simp
  rw [r1] at e1
  calc _ = ‖(∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * OmModel.zOm z (n + 2) else 0) -
          ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              ((Cof2.Lw w n : ℝ) : ℂ) * OmModel.zOm z (n + 2) else 0)) +
        (∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              ((Cof2.Lw w n : ℝ) : ℂ) * OmModel.zOm z (n + 2) else 0) -
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Odd n),
            (if K0 ≤ Amp.varpi (MobPlan.bands x κ θ c) (n + 2) then
              OmModel.zOm z (n + 2) * ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) else 0))‖ := by
        congr 1; ring
    _ ≤ Ka * y * Real.log x ^ (-A) + Kb * y * Real.log x ^ (-A) := le_trans (norm_add_le _ _) (add_le_add e1 e2)
    _ = (Ka + Kb) * y * Real.log x ^ (-A) := by ring

/-- The model sum in the variable `N = n + 2`, with `v_w = Π(w) h_w` on `N ≥ 1`, `w ≥ 2`. -/
theorem model_reindex (a b : ℕ) (w : ℝ) (hw : 2 ≤ w) (g : ℕ → ℂ) :
    ∑ n ∈ (Ioc a b).filter (fun n : ℕ => Odd n), g (n + 2) * ((SqModel.vw 2 w (n + 2) : ℝ) : ℂ) =
      ((OmegaSD.PiW w : ℝ) : ℂ) *
        ∑ N ∈ (Ioc (a + 2) (b + 2)).filter (fun N : ℕ => Odd N), g N * ((OmegaSD.hw w N : ℝ) : ℂ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n + 2) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    obtain ⟨k, hk⟩ := hn.2
    exact ⟨k + 1, by omega⟩
  · intro n _ m _ h
    omega
  · intro N hN
    rw [Finset.mem_filter, Finset.mem_Ioc] at hN
    refine ⟨N - 2, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    obtain ⟨k, hk⟩ := hN.2
    exact ⟨k - 1, by omega⟩
  · intro n _
    rw [OwnerOmegaBridge.vw_eq w hw (n + 2) (by omega)]
    push_cast
    ring

end OwnerOmCompare
