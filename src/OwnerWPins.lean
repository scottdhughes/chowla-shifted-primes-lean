import WeightedDefs
import AuditTR

/-!
Audit check before freezing WeightedDefs: the four pins, proved in a few lines from `TruncPlan.RecipAbs`
(Trunc, `AuditTR.n54`).
-/

namespace OwnerWPins

open Finset

theorem split_sum (y y' : ℝ) (hy : 0 ≤ y) (hyy : y ≤ y') (g : ℕ → ℝ) :
    ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), g q =
      ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter Nat.Prime, g q - ∑ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, g q := by
  have h1 : (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)) =
      ((Icc 1 ⌊y'⌋₊).filter Nat.Prime).filter (fun q : ℕ => y < (q : ℝ)) := by
    rw [Finset.filter_filter]
  have h2 : (Icc 1 ⌊y⌋₊).filter Nat.Prime =
      ((Icc 1 ⌊y'⌋₊).filter Nat.Prime).filter (fun q : ℕ => ¬ y < (q : ℝ)) := by
    ext q
    simp only [mem_filter, mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨h1, hq⟩, hp⟩
      have hqy : (q : ℝ) ≤ y := (Nat.le_floor_iff hy).mp hq
      exact ⟨⟨⟨h1, Nat.le_floor (hqy.trans hyy)⟩, hp⟩, hqy⟩
    · rintro ⟨⟨⟨h1, _⟩, hp⟩, hqy⟩
      exact ⟨⟨h1, Nat.le_floor hqy⟩, hp⟩
  have h3 := Finset.sum_filter_add_sum_filter_not ((Icc 1 ⌊y'⌋₊).filter Nat.Prime)
    (fun q : ℕ => y < (q : ℝ)) g
  rw [h1, h2]
  linarith

/-- (eq:density) for `F = 1`, `δ = 1`, with `E0 = 2D`, at every `x`. -/
theorem density_one (D : ℝ)
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D) (x : ℝ) :
    Weighted.Density (fun _ : ℕ => (1 : ℝ)) 1 (2 * D) x := by
  intro y y' hy hyy' _
  have hy' : 2 ≤ y' := hy.trans hyy'.le
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hly' : 0 < Real.log y' := Real.log_pos (by linarith)
  have hs := split_sum y y' (by linarith) hyy'.le (fun q : ℕ => (1 : ℝ) / (q : ℝ))
  have ha := abs_le.mp (hD y hy)
  have hb := abs_le.mp (hD y' hy')
  rw [Real.log_div hly'.ne' hly.ne']
  show _ ≤ ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), (1 : ℝ) / (q : ℝ)
  rw [hs]
  linarith [ha.1, ha.2, hb.1, hb.2]

/-- The end of both `F = 1` pins: `K x L^{-3/2+η} exp(∑_{q≤x} 1/q) ≤ |K| e^D x L^{-1/2+η}`. -/
theorem finish (D K x η T : ℝ)
    (hD : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D)
    (hx : 3 ≤ x)
    (hT : T ≤ K * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) *
      Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) :
    T ≤ |K| * Real.exp D * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hsum : ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤ Real.log (Real.log x) + D := by
    have := (abs_le.mp (hD x (by linarith))).2
    linarith
  have hexp : Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) ≤
      Real.log x * Real.exp D := by
    calc Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))
        ≤ Real.exp (Real.log (Real.log x) + D) := Real.exp_le_exp.mpr hsum
      _ = Real.log x * Real.exp D := by rw [Real.exp_add, Real.exp_log hL]
  have hpow : Real.log x ^ (-1 - (1 : ℝ) / 2 + η) * Real.log x = Real.log x ^ (-(1 / 2 : ℝ) + η) := by
    rw [← Real.rpow_add_one hL.ne']
    congr 1
    ring
  have hA : 0 ≤ x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hL.le _)
  calc T ≤ K * x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η) *
        Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := hT
    _ = K * ((x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η)) *
        Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) := by ring
    _ ≤ |K| * ((x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η)) *
        Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg hA (Real.exp_pos _).le)
    _ ≤ |K| * ((x * Real.log x ^ (-1 - (1 : ℝ) / 2 + η)) * (Real.log x * Real.exp D)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hA) (abs_nonneg K)
    _ = |K| * Real.exp D * x * (Real.log x ^ (-1 - (1 : ℝ) / 2 + η) * Real.log x) := by ring
    _ = |K| * Real.exp D * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by rw [hpow]

theorem one_multNN : Trunc.MultNN (fun _ : ℕ => (1 : ℝ)) :=
  ⟨rfl, fun _ _ _ => by norm_num, fun _ => zero_le_one⟩

theorem one_le_tau (n : ℕ) (hn : 1 ≤ n) : (fun _ : ℕ => (1 : ℝ)) n ≤ (TypeI.tau 1 n : ℝ) := by
  rw [TruncPinsPf1211.tau_one_pos n hn]
  norm_num

/-- Pin: `F = 1`, `δ = 1` in thm:weighted gives thm:mobius. -/
theorem wGenMob (hR : TruncPlan.RecipAbs) : Weighted.WGenMob := by
  intro hW η a1 a2 b1 b2 hη hη2 ha1 ha2 hab
  obtain ⟨D, hD⟩ := hR
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 2 le_rfl)
  obtain ⟨K, x0, hK⟩ := hW 1 (2 * D) η a1 a2 b1 b2 le_rfl (by positivity) hη hη2 ha1 ha2 hab
  refine ⟨|K| * Real.exp D, max x0 3, ?_⟩
  intro x hx f g hf hg hgp
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hmain := hK x hx0 (fun _ : ℕ => (1 : ℝ)) 1 f g one_multNN one_le_tau zero_le_one (by norm_num)
    (density_one D hD x) ⟨hf.1, hf.2.1⟩ (fun n _ => hf.2.2 n) hg hgp
  exact finish D K x η _ hD hx3 hmain

/-- Pin: `F = 1`, `δ = 1` in thm:weighted gives thm:cramer. -/
theorem wGenCram (hR : TruncPlan.RecipAbs) : Weighted.WGenCram := by
  intro hW
  obtain ⟨D, hD⟩ := hR
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 2 le_rfl)
  obtain ⟨B0, hB⟩ := hW 1 le_rfl
  refine ⟨B0, ?_⟩
  intro η fa ν hη hη2 hfa hν
  obtain ⟨K, x0, hK⟩ := hB (2 * D) η fa ν (by positivity) hη hη2 hfa hν
  refine ⟨|K| * Real.exp D, max x0 3, ?_⟩
  intro x hx f w hf hw1 hw2
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hmain := hK x hx0 (fun _ : ℕ => (1 : ℝ)) 1 f w one_multNN one_le_tau zero_le_one (by norm_num)
    (density_one D hD x) ⟨hf.1, hf.2.1⟩ (fun n _ => hf.2.2 n) hw1 hw2
  exact finish D K x η _ hD hx3 hmain

theorem exp_one (η : ℝ) : ((1 : ℕ) : ℝ) * (1 / 2 + η) - 1 = -(1 / 2 : ℝ) + η := by
  push_cast
  ring

/-- Pin: `C = 1` in thm:divisor gives thm:mobius. -/
theorem divGenMob : Weighted.DivGenMob := by
  intro hDv η a1 a2 b1 b2 hη hη2 ha1 ha2 hab
  obtain ⟨K, x0, hK⟩ := hDv 1 η a1 a2 b1 b2 le_rfl hη hη2 ha1 ha2 hab
  refine ⟨K, x0, ?_⟩
  intro x hx f g hf hg hgp
  have h := hK x hx f g ⟨hf.1, hf.2.1⟩
    (fun n hn => by rw [TruncPinsPf1211.tau_one_pos n hn]; simpa using hf.2.2 n) hg hgp
  rw [exp_one] at h
  exact h

/-- Pin: `C = 1` in thm:divisor gives thm:cramer. -/
theorem divGenCram : Weighted.DivGenCram := by
  intro hDv
  obtain ⟨B0, hB⟩ := hDv 1 le_rfl
  refine ⟨B0, ?_⟩
  intro η fa ν hη hη2 hfa hν
  obtain ⟨K, x0, hK⟩ := hB η fa ν hη hη2 hfa hν
  refine ⟨K, x0, ?_⟩
  intro x hx f w hf hw1 hw2
  have h := hK x hx f w ⟨hf.1, hf.2.1⟩
    (fun n hn => by rw [TruncPinsPf1211.tau_one_pos n hn]; simpa using hf.2.2 n) hw1 hw2
  rw [exp_one] at h
  exact h

/-- The four pins of WeightedDefs hold (the two `F = 1` pins from Mertens in the form `RecipAbs`). -/
theorem pins : Weighted.WGenMob ∧ Weighted.WGenCram ∧ Weighted.DivGenMob ∧ Weighted.DivGenCram :=
  ⟨wGenMob AuditTR.n54, wGenCram AuditTR.n54, divGenMob, divGenCram⟩

end OwnerWPins
