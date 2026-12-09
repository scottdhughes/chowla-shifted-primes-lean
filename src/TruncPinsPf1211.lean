import TruncDefs

/-! Proofs of the pins `Trunc.TruncPins`, `Trunc.Gen1`, `Trunc.Gen2` (Trunc).
Imports only the frozen `TruncDefs`. Fresh namespace `TruncPinsPf1211`. -/

namespace TruncPinsPf1211

open Finset

theorem tau_zero (C : ℕ) : TypeI.tau C 0 = 0 := by
  simp [TypeI.tau]

theorem tau_one_pos (n : ℕ) (hn : 0 < n) : TypeI.tau 1 n = 1 := by
  simp [TypeI.tau, ArithmeticFunction.zeta_apply_ne (Nat.pos_iff_ne_zero.mp hn)]

theorem tau_succ (k n : ℕ) : TypeI.tau (k + 1) n = ∑ d ∈ n.divisors, TypeI.tau k d := by
  unfold TypeI.tau
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]

theorem tau_at_one (C : ℕ) : TypeI.tau C 1 = 1 := by
  unfold TypeI.tau
  exact (ArithmeticFunction.isMultiplicative_zeta.pow (k := C)).map_one

/-- `d_2(n)` is the number of divisors. -/
theorem tau_two (n : ℕ) : TypeI.tau 2 n = n.divisors.card := by
  rw [tau_succ, card_eq_sum_ones]
  refine sum_congr rfl fun d hd => tau_one_pos d (Nat.pos_of_mem_divisors hd)

theorem tau2_12 : TypeI.tau 2 12 = 6 := by
  rw [tau_two]; decide

theorem tau3_4 : TypeI.tau 3 4 = 6 := by
  rw [tau_succ, show (4 : ℕ).divisors = {1, 2, 4} from by decide]
  simp only [tau_two]
  decide

theorem tau3_8 : TypeI.tau 3 8 = 10 := by
  rw [tau_succ, show (8 : ℕ).divisors = {1, 2, 4, 8} from by decide]
  simp only [tau_two]
  decide

theorem truncPins : Trunc.TruncPins := by
  refine ⟨tau2_12, tau3_4, tau3_8, tau_one_pos 7 (by norm_num), tau_at_one 4, tau_zero 2, ?_, ?_, ?_⟩
  · simp [Trunc.atR]
  · simp [Trunc.atR]
  · refine ⟨⟨rfl, fun _ _ _ => by norm_num, fun _ => zero_le_one⟩, fun p j _ _ => by simp, ?_⟩
    intro ε hε n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.one_le_rpow h1 hε.le

theorem gen1 : Trunc.Gen1 := by
  intro hB c κ θ A fa hc hκ hθ hθκ hA hfa
  obtain ⟨K0, hK0, Cflat0, h⟩ := hB 1 c κ θ A fa le_rfl hc hκ hθ hθκ hA hfa
  refine ⟨K0, hK0, Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨K, x0, hK⟩ := h Cflat hCflat ν hν
  refine ⟨K, x0, fun x hx X hXK ξ γ g g0 hb hs hf hθ' hξ hγ hg => ?_⟩
  refine hK x hx X hXK ξ γ g g0 hb hs hf hθ' (fun p => by simpa using hξ p) (fun h hh => ?_) hg
  rw [tau_one_pos h hh]
  simpa using hγ h

theorem gen2 : Trunc.Gen2 := by
  intro hB A hA
  obtain ⟨B, hB'⟩ := hB 1 le_rfl A hA
  refine ⟨B, fun c κ θ fa hc hκ hθ hθκ hfa => ?_⟩
  obtain ⟨K0, hK0, Cflat0, h⟩ := hB' c κ θ fa hc hκ hθ hθκ hfa
  refine ⟨K0, hK0, Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨K, x0, hK⟩ := h Cflat hCflat ν hν
  refine ⟨K, x0, fun x hx X hXK ξ γ w hb hs hf hθ' hξ hγ hw1 hw2 => ?_⟩
  refine hK x hx X hXK ξ γ w hb hs hf hθ' (fun p => by simpa using hξ p) (fun h hh => ?_) hw1 hw2
  rw [tau_one_pos h hh]
  simpa using hγ h

end TruncPinsPf1211
