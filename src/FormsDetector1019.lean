import FormsBandTwist1019

open scoped BigOperators
open Finset
namespace MobProbe1019

lemma residue_gamma (q : ℕ) (hq : 1 ≤ q) (a d h : ℕ) (ha : Nat.Coprime a q)
    (b : ℤ) (γ : ℕ → ℂ) :
    (∑ r ∈ (range q).filter (fun r : ℕ => Nat.Coprime r q),
      ∑ ψ : DirichletCharacter ℂ q,
        ((q.totient : ℂ)⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod q)) * ψ (a : ZMod q)) *
          MobPlan.gamR d q b r γ h) =
      if d ∣ h ∧ (a : ℤ) * ((h / d : ℕ) : ℤ) ≡ b [ZMOD (q : ℤ)] then γ (h / d) else 0 := by
  classical
  by_cases hd : d ∣ h
  · simp only [MobPlan.gamR, hd, true_and]
    exact residue_detector q hq a (h / d) ha b (γ (h / d))
  · simp [MobPlan.gamR, hd]

lemma factor_guards (a d N : ℕ) :
    (a ∣ N ∧ d ∣ N / a) ↔ (d ∣ N ∧ a ∣ N / d) := by
  constructor
  · rintro ⟨ha, hd⟩
    have had : a * d ∣ N := by
      simpa [mul_comm] using (Nat.dvd_div_iff_mul_dvd ha).mp hd
    have hdN : d ∣ N := dvd_trans (dvd_mul_left d a) had
    exact ⟨hdN, (Nat.dvd_div_iff_mul_dvd hdN).mpr (by simpa [mul_comm] using had)⟩
  · rintro ⟨hd, ha⟩
    have had : a * d ∣ N := by simpa [mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).mp ha
    have haN : a ∣ N := dvd_trans (dvd_mul_right a d) had
    exact ⟨haN, (Nat.dvd_div_iff_mul_dvd haN).mpr (by simpa [mul_comm] using had)⟩

lemma factor_guard_identity (a d N q : ℕ) (b : ℤ) (w : ℂ) (γ : ℕ → ℂ) :
    (if a ∣ N then w *
      (if d ∣ N / a ∧ (a : ℤ) * ((N / a / d : ℕ) : ℤ) ≡ b [ZMOD (q : ℤ)]
        then γ (N / a / d) else 0) else 0) =
    if d ∣ N ∧ ((N / d : ℕ) : ℤ) ≡ b [ZMOD (q : ℤ)] then
      (if a ∣ N / d then w * γ (N / d / a) else 0) else 0 := by
  classical
  have hdiv : N / a / d = N / d / a := by
    simp only [Nat.div_div_eq_div_mul, mul_comm]
  by_cases ha : a ∣ N
  · by_cases hd : d ∣ N / a
    · obtain ⟨hdN, haN⟩ := (factor_guards a d N).mp ⟨ha, hd⟩
      have hm : (a : ℤ) * ((N / a / d : ℕ) : ℤ) = ((N / d : ℕ) : ℤ) := by
        rw [hdiv, ← Nat.cast_mul, Nat.mul_div_cancel' haN]
      rw [hdiv] at hm
      simp only [ha, hd, hdN, haN, true_and, ite_true, hdiv, hm]
      split_ifs <;> simp
    · have hh : ¬ (d ∣ N ∧ a ∣ N / d) := fun hh => hd ((factor_guards a d N).mpr hh).2
      by_cases hdN : d ∣ N
      · have haN : ¬ a ∣ N / d := fun haN => hh ⟨hdN, haN⟩
        simp [ha, hd, hdN, haN]
      · simp [ha, hd, hdN]
  · have hh : ¬ (d ∣ N ∧ a ∣ N / d) := fun hh => ha ((factor_guards a d N).mpr hh).1
    by_cases hdN : d ∣ N
    · have haN : ¬ a ∣ N / d := fun haN => hh ⟨hdN, haN⟩
      simp [ha, hdN, haN]
    · simp [ha, hdN]

lemma fb_character_expansion (X : Dirty.Data) (q : ℕ) (hq : 1 ≤ q)
    (hd : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (hb : ∀ i : Fin X.K, ∀ p ∈ Dirty.P X i, ¬ p ∣ q)
    (ξ γ : ℕ → ℂ) (d N : ℕ) (b : ℤ) :
    (∑ r ∈ (range q).filter (fun r : ℕ => Nat.Coprime r q),
      ∑ ψ : DirichletCharacter ℂ q,
        ((q.totient : ℂ)⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod q))) *
          TypeI.Fb X (EngineEnd.sig (MobPlan.xiPsi ξ ψ)) (MobPlan.gamR d q b r γ) N) =
      if d ∣ N ∧ ((N / d : ℕ) : ℤ) ≡ b [ZMOD (q : ℤ)] then
        TypeI.Fb X (EngineEnd.sig ξ) γ (N / d) else 0 := by
  classical
  let R := (range q).filter (fun r : ℕ => Nat.Coprime r q)
  let C := fun (r : ℕ) (ψ : DirichletCharacter ℂ q) =>
    (q.totient : ℂ)⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod q))
  let F := fun (r : ℕ) (ψ : DirichletCharacter ℂ q) (a : BandTuple X) =>
    C r ψ * (if TypeI.av a ∣ N then
      EngineEnd.sig (MobPlan.xiPsi ξ ψ) (TypeI.av a) * MobPlan.gamR d q b r γ (N / TypeI.av a) else 0)
  have hswap : (∑ r ∈ R, ∑ ψ, ∑ a : BandTuple X, F r ψ a) =
      ∑ a : BandTuple X, ∑ r ∈ R, ∑ ψ, F r ψ a := by
    simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ q))) (t := (univ : Finset (BandTuple X)))]
    rw [sum_comm]
  change (∑ r ∈ R, ∑ ψ, C r ψ * _) = _
  simp only [TypeI.Fb, mul_sum]
  change (∑ r ∈ R, ∑ ψ, ∑ a : BandTuple X, F r ψ a) = _
  rw [hswap]
  have hterm (a : BandTuple X) : (∑ r ∈ R, ∑ ψ, F r ψ a) =
      if d ∣ N ∧ ((N / d : ℕ) : ℤ) ≡ b [ZMOD (q : ℤ)] then
        (if TypeI.av a ∣ N / d then EngineEnd.sig ξ (TypeI.av a) * γ (N / d / TypeI.av a) else 0) else 0 := by
    rw [← factor_guard_identity]
    by_cases haN : TypeI.av a ∣ N
    · simp only [F, haN, if_true, sig_twist_on_band hd]
      have heq : (∑ r ∈ R, ∑ ψ,
          C r ψ * (EngineEnd.sig ξ (TypeI.av a) * ψ (TypeI.av a : ZMod q) *
            MobPlan.gamR d q b r γ (N / TypeI.av a))) =
          EngineEnd.sig ξ (TypeI.av a) * (∑ r ∈ R, ∑ ψ,
            (C r ψ * ψ (TypeI.av a : ZMod q)) * MobPlan.gamR d q b r γ (N / TypeI.av a)) := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro r _
        apply sum_congr rfl
        intro ψ _
        ring
      rw [heq]
      congr 1
      exact residue_gamma q hq (TypeI.av a) d (N / TypeI.av a) (band_product_coprime q hb a) b γ
    · simp [F, haN]
  simp_rw [hterm]
  split_ifs <;> simp

end MobProbe1019
