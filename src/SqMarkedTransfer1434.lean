import SqMarkedParts1434

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 800000

noncomputable def g (BB : Finset ℕ) (D : ℕ) (ν : ℤ) (w : ℝ) (r : ℕ)
    (ψ : DirichletCharacter ℂ r) (u1 : ℕ → ℂ) (h : ℕ) : ℂ :=
  if ∀ p ∈ h.primeFactors, p ∉ BB → ¬ p ∣ D then
    ((Sq.b h : ℝ) : ℂ) * ψ h * u1 (part BB h) * ((ko BB ν w r h : ℝ) : ℂ) else 0

lemma transfer_interval (hT : SqPlan.BTwistTransfer) (hBT : Sq.BTwistBody)
    (A θ Kb : ℝ) (hA : 0 < A) (hθ : 0 < θ) (hθ1 : θ < 1) (hKb : 0 ≤ Kb)
    (ν : ℤ) (hν : ν ≠ 0) :
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ BB : Finset ℕ, (∀ p ∈ BB, p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ)) →
      (∑ p ∈ BB, (1 : ℝ)/(p : ℝ)) ≤ Kb * Real.log (Real.log x) →
      ∀ D : ℕ, D ∣ Cof2Plan.M0 1 ν → ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r → Sq.Admissible ψ →
      ∀ u1 : ℕ → ℂ, (∀ m : ℕ, ‖u1 m‖ ≤ 1) → ∀ w Y1 Y2 : ℝ,
      x^(1/6 : ℝ) ≤ Y1 → Y1 ≤ Y2 →
      ‖∑ h ∈ Ioc ⌊Y1⌋₊ ⌊Y2⌋₊, g BB D ν w r ψ u1 h‖ ≤
        C * (r : ℝ) * (Y1+Y2) * Real.log x^(-A) := by
  obtain ⟨C,x0,hC⟩ := hT hBT A hA θ Kb hθ hθ1 hKb ν hν
  refine ⟨max C 0,max x0 1,le_max_right _ _,?_⟩
  intro x hx BB hBB hmass D hD r ψ hr hψ u1 hu w Y1 Y2 hY1 hY12
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have H1 := hC x hx0 BB hBB hmass D hD r ψ hr hψ u1 hu w Y1 hY1
  have H2 := hC x hx0 BB hBB hmass D hD r ψ hr hψ u1 hu w Y2 (hY1.trans hY12)
  have heq : ∑ h ∈ Ioc ⌊Y1⌋₊ ⌊Y2⌋₊, g BB D ν w r ψ u1 h =
      (∑ h ∈ Icc 1 ⌊Y2⌋₊, g BB D ν w r ψ u1 h) - ∑ h ∈ Icc 1 ⌊Y1⌋₊, g BB D ν w r ψ u1 h := by
    have hsub : Icc 1 ⌊Y1⌋₊ ⊆ Icc 1 ⌊Y2⌋₊ := Icc_subset_Icc_right (Nat.floor_mono hY12)
    have hsets : Icc 1 ⌊Y2⌋₊ \ Icc 1 ⌊Y1⌋₊ = Ioc ⌊Y1⌋₊ ⌊Y2⌋₊ := by
      ext h
      simp only [mem_sdiff,mem_Icc,mem_Ioc]
      omega
    rw [← hsets]
    exact (eq_sub_iff_add_eq).mpr (sum_sdiff hsub)
  change ‖∑ h ∈ Icc 1 ⌊Y1⌋₊, g BB D ν w r ψ u1 h‖ ≤ _ at H1
  change ‖∑ h ∈ Icc 1 ⌊Y2⌋₊, g BB D ν w r ψ u1 h‖ ≤ _ at H2
  have hY10 : 0 ≤ Y1 := (Real.rpow_nonneg (by linarith : 0 ≤ x) _).trans hY1
  have hY20 : 0 ≤ Y2 := hY10.trans hY12
  rw [heq]
  calc _ ≤ ‖∑ h ∈ Icc 1 ⌊Y2⌋₊, g BB D ν w r ψ u1 h‖ + ‖∑ h ∈ Icc 1 ⌊Y1⌋₊, g BB D ν w r ψ u1 h‖ := norm_sub_le _ _
    _ ≤ C*(r:ℝ)*Y2*Real.log x^(-A) + C*(r:ℝ)*Y1*Real.log x^(-A) := add_le_add H2 H1
    _ ≤ max C 0*(r:ℝ)*Y2*Real.log x^(-A) + max C 0*(r:ℝ)*Y1*Real.log x^(-A) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hY20) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hY10) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
    _ = _ := by ring

lemma normalized_interval {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (BB : Finset ℕ) (ν : ℤ) (w : ℝ) (D r a lo hi : ℕ) (ψ : DirichletCharacter ℂ r)
    (hbands : ∀ i p, p ∈ bands i → p.Prime ∧ p ∈ BB)
    (hBB : ∀ p ∈ BB, (3 : ℝ) ≤ p)
    (hnoD : ∀ p ∈ BB, p.Prime → ¬ p ∣ D) (ha : a.Prime) (haBB : a ∈ BB) :
    (∑ h ∈ (Ioc lo hi).filter (fun h => Nat.Coprime h D),
      ((Sq.b h : ℝ) : ℂ) * ψ h * ((R bands T h : ℝ) : ℂ) * ((k ν w r (a*h) : ℝ) : ℂ)) =
      ((U BB : ℝ) : ℂ) * ∑ h ∈ Ioc lo hi, g BB D ν w r ψ (u bands T BB ν w r a) h := by
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro h hh
  have hh0 : h ≠ 0 := by have := (mem_Ioc.mp hh).1; omega
  have hguard := guard_iff BB D hnoD hh0
  by_cases hco : Nat.Coprime h D
  · rw [if_pos hco]
    unfold g
    rw [if_pos (hguard.mp hco)]
    have hid := normalized_identity bands T BB ν w r a h hbands hBB ha haBB hh0
    calc _ = (((Sq.b h : ℝ) : ℂ) * ψ h) * (((R bands T h : ℝ) : ℂ) * ((k ν w r (a*h) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hid]; ring
  · rw [if_neg hco]
    unfold g
    rw [if_neg (fun h => hco (hguard.mpr h)),mul_zero]

end SqMarked1434
