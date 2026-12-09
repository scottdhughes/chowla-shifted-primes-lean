import MobBands1017

open scoped BigOperators
open Finset
namespace MobProbe1017

lemma residue_count (Y1 Y2 q v : ℕ) (hq : 0 < q) :
    (((Ioc Y1 Y2).filter (fun n => Nat.ModEq q n v)).card : ℝ) ≤
      ((Y2 - Y1 : ℕ) : ℝ) / q + 1 := by
  by_cases hy : Y1 ≤ Y2
  · have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    have hh := Nat.Ioc_filter_modEq_card Y1 Y2 hq v
    have hu := Int.floor_le (((Y2 : ℚ) - v) / q)
    have hl := Int.lt_floor_add_one (((Y1 : ℚ) - v) / q)
    have hmain : (↑((Ioc Y1 Y2).filter (fun n => Nat.ModEq q n v)).card : ℚ) ≤
        ((Y2 : ℚ) - Y1) / q + 1 := by
      have hh' := congrArg (fun z : ℤ => (z : ℚ)) hh
      push_cast at hh'
      rw [hh']
      apply max_le
      · have he : (((Y2 : ℚ) - v) / q) - (((Y1 : ℚ) - v) / q) = ((Y2 : ℚ) - Y1) / q := by ring
        linarith
      · have : (0 : ℚ) ≤ (Y2 : ℚ) - Y1 := sub_nonneg.mpr (by exact_mod_cast hy)
        positivity
    have hnat : ((Y2 : ℚ) - Y1) = (Y2 - Y1 : ℕ) := by rw [Nat.cast_sub hy]
    rw [hnat] at hmain
    have hreal := (Rat.cast_le (K := ℝ)).mpr hmain
    push_cast at hreal
    exact hreal
  · have he : Ioc Y1 Y2 = ∅ := Ioc_eq_empty (by omega)
    simp only [he, filter_empty, card_empty, Nat.cast_zero]
    positivity

lemma affine_modEq (a q : ℕ) (b : ℤ) (hc : Nat.Coprime q a) {n v : ℕ}
    (hn : (q : ℤ) ∣ (a : ℤ) * n + b) (hv : (q : ℤ) ∣ (a : ℤ) * v + b) :
    Nat.ModEq q n v := by
  have hd : (q : ℤ) ∣ (a : ℤ) * ((v : ℤ) - n) := by
    have h := dvd_sub hv hn
    convert h using 1 <;> ring
  have hm : (a : ℤ) * n ≡ (a : ℤ) * v [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa only [mul_sub] using hd
  have hm' : Nat.ModEq q (a * n) (a * v) := by
    apply Int.natCast_modEq_iff.mp
    simpa using hm
  exact hm'.cancel_left_of_coprime hc

lemma affine_square_count (Y1 Y2 a q : ℕ) (b : ℤ) (hq : 0 < q) (hc : Nat.Coprime q a) :
    (((Ioc Y1 Y2).filter (fun n : ℕ => (q : ℤ) ∣ (a : ℤ) * (n : ℤ) + b)).card : ℝ) ≤
      ((Y2 - Y1 : ℕ) : ℝ) / q + 1 := by
  classical
  let S := (Ioc Y1 Y2).filter (fun n : ℕ => (q : ℤ) ∣ (a : ℤ) * (n : ℤ) + b)
  by_cases hs : S.Nonempty
  · obtain ⟨v, hv⟩ := hs
    have hsub : S ⊆ (Ioc Y1 Y2).filter (fun n => Nat.ModEq q n v) := by
      intro n hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
        affine_modEq a q b hc (mem_filter.mp hn).2 (mem_filter.mp hv).2⟩
    have hcard : (S.card : ℝ) ≤ (((Ioc Y1 Y2).filter (fun n => Nat.ModEq q n v)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    exact hcard.trans (residue_count Y1 Y2 q v hq)
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    change (S.card : ℝ) ≤ _
    rw [he]
    simp only [card_empty, Nat.cast_zero]
    positivity

lemma inv_sq_step (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith

lemma inv_sq_interval (k M : ℕ) (hk : 1 ≤ k) (hM : k ≤ M) :
    (∑ n ∈ Ioc k M, 1 / (n : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ioc_succ_top hM]
    have hstep := inv_sq_step M (hk.trans hM)
    linarith

lemma inv_sq_tail (S : Finset ℕ) (R : ℝ) (hR : 2 ≤ R) (hS : ∀ p ∈ S, R < (p : ℝ)) :
    (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 2 / R := by
  let k : ℕ := ⌊R⌋₊
  let M : ℕ := max k (S.sup id)
  have hk : 1 ≤ k := by
    dsimp [k]
    exact (Nat.le_floor_iff (by linarith : 0 ≤ R)).mpr (by norm_num; linarith)
  have hM : k ≤ M := le_max_left _ _
  have hsub : S ⊆ Ioc k M := by
    intro p hp
    apply mem_Ioc.mpr
    refine ⟨?_, ?_⟩
    · have : (k : ℝ) < p := (Nat.floor_le (by linarith : 0 ≤ R)).trans_lt (hS p hp)
      exact_mod_cast this
    · exact (Finset.le_sup (f := id) hp).trans (le_max_right _ _)
  have hsum : (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 1 / (k : ℝ) := by
    calc
      _ ≤ ∑ p ∈ Ioc k M, 1 / (p : ℝ) ^ 2 := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ 1 / (k : ℝ) - 1 / (M : ℝ) := inv_sq_interval k M hk hM
      _ ≤ 1 / (k : ℝ) := sub_le_self _ (by positivity)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfloor : R < (k : ℝ) + 1 := Nat.lt_floor_add_one R
  have hkR : R ≤ 2 * (k : ℝ) := by nlinarith
  exact hsum.trans ((div_le_div_iff₀ hk0 (by linarith : 0 < R)).mpr (by linarith))

end MobProbe1017
