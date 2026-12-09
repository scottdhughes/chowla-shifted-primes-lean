import MobPins
/-! Local check (not a submission): the scale inequality of MobPins.MobTypeScale. -/
namespace LocalMS

theorem scale (η κ δ : ℝ) (hκ0 : 0 < κ) (hκη : κ < η) (hη1 : η < 1) (hδ : 0 < δ) :
    ∃ L1 : ℝ, 1 ≤ L1 ∧ ∀ L : ℝ, L1 ≤ L → ∀ s : ℝ, δ * L ≤ s → L ^ (1 - η) ≤ s ^ (1 - κ) := by
  refine ⟨max 1 (δ ^ ((κ - 1) / (η - κ))), le_max_left _ _, ?_⟩
  intro L hL s hs
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := by linarith
  have hek : 0 < η - κ := by linarith
  have h1k : 0 ≤ 1 - κ := by linarith
  have hδL : 0 ≤ δ * L := by positivity
  -- (δ L)^(1-κ) ≤ s^(1-κ)
  have step1 : (δ * L) ^ (1 - κ) ≤ s ^ (1 - κ) := Real.rpow_le_rpow hδL hs h1k
  -- L^(η-κ) ≥ δ^(κ-1)
  have hb : δ ^ ((κ - 1) / (η - κ)) ≤ L := le_trans (le_max_right _ _) hL
  have step2 : δ ^ (κ - 1) ≤ L ^ (η - κ) := by
    have h := Real.rpow_le_rpow (by positivity) hb hek.le
    rw [← Real.rpow_mul hδ.le, div_mul_cancel₀ _ hek.ne'] at h
    exact h
  have step3 : L ^ (1 - η) ≤ (δ * L) ^ (1 - κ) := by
    rw [Real.mul_rpow hδ.le hL0.le]
    have hsplit : L ^ (1 - κ) = L ^ (1 - η) * L ^ (η - κ) := by
      rw [← Real.rpow_add hL0]; ring_nf
    rw [hsplit]
    have hone : δ ^ (1 - κ) * δ ^ (κ - 1) = 1 := by
      rw [← Real.rpow_add hδ]; simp
    have hpos : 0 ≤ L ^ (1 - η) := by positivity
    have hd : 0 ≤ δ ^ (1 - κ) := by positivity
    calc L ^ (1 - η) = L ^ (1 - η) * (δ ^ (1 - κ) * δ ^ (κ - 1)) := by rw [hone, mul_one]
      _ ≤ L ^ (1 - η) * (δ ^ (1 - κ) * L ^ (η - κ)) := by gcongr
      _ = δ ^ (1 - κ) * (L ^ (1 - η) * L ^ (η - κ)) := by ring
  exact le_trans step3 step1

end LocalMS
