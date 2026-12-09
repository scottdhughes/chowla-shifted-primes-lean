import AmpBridgeLocal1006

open scoped BigOperators
open Finset
namespace AmpBridgeBounds1006
open AmpBridgeDraft1006 AmpBridgeLocal1006

lemma norm_weight_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (a h : ℕ) :
    ‖EngineEnd.sig f a * gamma bands T f h‖ ≤ |(Amp.rho bands T h : ℝ)| := by
  rw [gamma, norm_mul, norm_mul, ← mul_assoc, Complex.norm_ratCast]
  have hh : ‖EngineEnd.sig f a‖ * ‖f h‖ ≤ 1 :=
    mul_le_one₀ (sig_bound f hf a) (norm_nonneg _) (hf h)
  simpa using mul_le_mul_of_nonneg_right hh (abs_nonneg (Amp.rho bands T h : ℝ))

lemma fb_norm_le {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands)
    (X : Dirty.Data) (e : Fin X.K ≃ T) (he : ∀ i, Dirty.P X i = bands (e i).val)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖TypeI.Fb X (EngineEnd.sig f) (gamma bands T f) n‖ ≤
      (Amp.absDivisorSum bands T n : ℝ) := by
  unfold TypeI.Fb
  rw [sum_reindex e he hp hd (fun a => if a ∣ n then
    EngineEnd.sig f a * gamma bands T f (n / a) else 0)]
  unfold Amp.absDivisorSum Amp.selectedDivisors
  push_cast
  rw [sum_filter]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a ha
  by_cases hdiv : a ∣ n
  · simpa only [hdiv, if_true] using norm_weight_le f hf bands T a (n / a)
  · simp [hdiv]

 theorem errorBridge : Error := by
  intro hIII N bands hp hd T hT X e he f hf n
  have hF : ‖f n * (Amp.F bands T n : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (hf n) (norm_nonneg _) (rat_norm_le_one (F_bounds bands T n))
  have hfb : ‖TypeI.Fb X (EngineEnd.sig f) (gamma bands T f) n‖ ≤ 1 := by
    apply (fb_norm_le bands T hp hd X e he f hf n).trans
    exact_mod_cast hIII N bands hp hd T.card hT T rfl n
  calc
    _ ≤ ‖f n * (Amp.F bands T n : ℂ)‖ +
        ‖TypeI.Fb X (EngineEnd.sig f) (gamma bands T f) n‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

end AmpBridgeBounds1006
