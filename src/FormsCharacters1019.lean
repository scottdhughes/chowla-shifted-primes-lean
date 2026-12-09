import MobPlan

open scoped BigOperators
open Finset

namespace MobProbe1019

lemma character_norm_of_coprime {q r : ℕ} (hr : Nat.Coprime r q)
    (ψ : DirichletCharacter ℂ q) : ‖ψ (r : ZMod q)‖ = 1 := by
  have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr
  simpa only [hu.unit_spec] using ψ.unit_norm_eq_one hu.unit

lemma coefficient_mass_exact (q : ℕ) (hq : 1 ≤ q) :
    (∑ r ∈ (range q).filter (fun r : ℕ => Nat.Coprime r q),
      ∑ ψ : DirichletCharacter ℂ q,
        ‖(q.totient : ℂ)⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod q))‖) =
      (q.totient : ℝ) := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  have hp : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q)).ne'
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hres : ((range q).filter (fun r : ℕ => Nat.Coprime r q)).card = q.totient := by
    simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
  calc
    _ = ∑ r ∈ (range q).filter (fun r : ℕ => Nat.Coprime r q),
        ∑ _ψ : DirichletCharacter ℂ q, (q.totient : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro ψ _
      simp [norm_mul, character_norm_of_coprime (mem_filter.mp hr).2 ψ]
    _ = (q.totient : ℝ) := by
      simp only [sum_const, card_univ, hcard, hres, nsmul_eq_mul]
      field_simp

lemma coefficient_mass_bound (q : ℕ) (hq : 1 ≤ q) :
    (∑ r ∈ (range q).filter (fun r : ℕ => Nat.Coprime r q),
      ∑ ψ : DirichletCharacter ℂ q,
        ‖(q.totient : ℂ)⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod q))‖) ≤ (q : ℝ) := by
  rw [coefficient_mass_exact q hq]
  exact_mod_cast Nat.totient_le q

lemma unit_character_orthogonality (q : ℕ) (hq : 1 ≤ q)
    (r a : ZMod q) (hr : IsUnit r) :
    (∑ ψ : DirichletCharacter ℂ q,
      (q.totient : ℂ)⁻¹ * (starRingEnd ℂ) (ψ r) * ψ a) =
        if r = a then 1 else 0 := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  have hp : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q)).ne'
  have hc (ψ : DirichletCharacter ℂ q) : (starRingEnd ℂ) (ψ r) = ψ r⁻¹ := by
    have hn : ‖ψ r‖ = 1 := by simpa only [hr.unit_spec] using ψ.unit_norm_eq_one hr.unit
    have hi : (ψ r)⁻¹ = ψ r⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, ZMod.mul_inv_of_unit r hr, map_one]
    simpa only [Complex.inv_eq_conj hn] using hi
  simp_rw [hc, mul_assoc]
  rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr a]
  split_ifs <;> simp [hp]

lemma residue_detector (q : ℕ) (hq : 1 ≤ q) (a h : ℕ) (ha : Nat.Coprime a q)
    (b : ℤ) (z : ℂ) :
    (∑ r ∈ (range q).filter (fun r : ℕ => Nat.Coprime r q),
      ∑ ψ : DirichletCharacter ℂ q,
        ((q.totient : ℂ)⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod q)) * ψ (a : ZMod q)) *
          (if (r : ℤ) * (h : ℤ) ≡ b [ZMOD (q : ℤ)] then z else 0)) =
      if (a : ℤ) * (h : ℤ) ≡ b [ZMOD (q : ℤ)] then z else 0 := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  have hm (r : ℕ) : ((r : ℤ) * (h : ℤ) ≡ b [ZMOD (q : ℤ)]) ↔
      (r : ZMod q) * (h : ZMod q) = (b : ZMod q) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul, Int.cast_natCast]
  simp_rw [hm, ← sum_mul]
  have hs (r : ℕ) (hr : r ∈ (range q).filter (fun r => Nat.Coprime r q)) :
      (∑ ψ : DirichletCharacter ℂ q,
        (q.totient : ℂ)⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod q)) * ψ (a : ZMod q)) =
      if (r : ZMod q) = (a : ZMod q) then 1 else 0 :=
    unit_character_orthogonality q hq _ _ ((ZMod.isUnit_iff_coprime r q).mpr (mem_filter.mp hr).2)
  calc
    _ = ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q),
        (if (r : ZMod q) = (a : ZMod q) then (1 : ℂ) else 0) *
          (if (r : ZMod q) * (h : ZMod q) = (b : ZMod q) then z else 0) := by
      apply sum_congr rfl
      intro r hr
      rw [hs r hr]
    _ = _ := by
      let r0 : ℕ := (a : ZMod q).val
      have hr0 : (r0 : ZMod q) = (a : ZMod q) := ZMod.natCast_zmod_val _
      have hrmem : r0 ∈ (range q).filter (fun r => Nat.Coprime r q) := by
        refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩
        apply (ZMod.isUnit_iff_coprime r0 q).mp
        rw [hr0]
        exact (ZMod.isUnit_iff_coprime a q).mpr ha
      rw [sum_eq_single r0]
      · simp [hr0]
      · intro r hr hne
        have hcast : (r : ZMod q) ≠ (a : ZMod q) := by
          intro hh
          apply hne
          have hv := congrArg ZMod.val hh
          simpa only [r0, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)] using hv
        simp [hcast]
      · exact fun hh => (hh hrmem).elim


end MobProbe1019
