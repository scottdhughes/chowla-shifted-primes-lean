import MobSquareCount1017

open scoped BigOperators
open Finset
namespace MobProbe1017
open MobPlan

lemma square_union_bound (S : Finset ℕ) (a : ℕ) (b : ℤ) (Y1 Y2 : ℕ) (R U : ℝ)
    (hR : 2 ≤ R) (hU : 0 ≤ U)
    (hS : ∀ p ∈ S, 0 < p ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ U ∧ Nat.Coprime (p ^ 2) a) :
    (((Ioc Y1 Y2).filter (fun n : ℕ => ∃ p ∈ S, ((p ^ 2 : ℕ) : ℤ) ∣ (a : ℤ) * n + b)).card : ℝ) ≤
      2 * ((Y2 - Y1 : ℕ) : ℝ) / R + U := by
  classical
  let C (p : ℕ) := (Ioc Y1 Y2).filter (fun n : ℕ => ((p ^ 2 : ℕ) : ℤ) ∣ (a : ℤ) * n + b)
  have he : (Ioc Y1 Y2).filter (fun n : ℕ => ∃ p ∈ S, ((p ^ 2 : ℕ) : ℤ) ∣ (a : ℤ) * n + b) = S.biUnion C := by
    ext n
    simp only [mem_filter, mem_biUnion, C]
    aesop
  have hcardS : (S.card : ℝ) ≤ U := by
    have hsub : S ⊆ Ioc 0 ⌊U⌋₊ := by
      intro p hp
      exact mem_Ioc.mpr ⟨(hS p hp).1, (Nat.le_floor_iff hU).mpr (hS p hp).2.2.1⟩
    have hc : S.card ≤ ⌊U⌋₊ := by simpa using card_le_card hsub
    exact (by exact_mod_cast hc : (S.card : ℝ) ≤ ⌊U⌋₊).trans (Nat.floor_le hU)
  have hcount : ∀ p ∈ S, ((C p).card : ℝ) ≤ ((Y2 - Y1 : ℕ) : ℝ) / (p : ℝ) ^ 2 + 1 := by
    intro p hp
    have hh := affine_square_count Y1 Y2 a (p ^ 2) b (pow_pos (hS p hp).1 2) (hS p hp).2.2.2
    simpa only [C, Nat.cast_pow] using hh
  have htail := inv_sq_tail S R hR (fun p hp => (hS p hp).2.1)
  rw [he]
  calc
    ((S.biUnion C).card : ℝ) ≤ ∑ p ∈ S, ((C p).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ S, (((Y2 - Y1 : ℕ) : ℝ) / (p : ℝ) ^ 2 + 1) := sum_le_sum hcount
    _ = ((Y2 - Y1 : ℕ) : ℝ) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) + (S.card : ℝ) := by
      rw [sum_add_distrib, mul_sum]
      simp [div_eq_mul_inv]
    _ ≤ ((Y2 - Y1 : ℕ) : ℝ) * (2 / R) + U := by gcongr
    _ = 2 * ((Y2 - Y1 : ℕ) : ℝ) / R + U := by ring

open Classical in
 theorem part_iv :
  ∀ (a : ℕ) (b : ℤ) (κ θ c : ℝ), 1 ≤ a → 0 < κ → 1 ≤ c → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (T : Finset (Fin (Nstar x κ θ c))) (Y1 Y2 : ℕ), 0 ≤ (a : ℤ) * (Y1 : ℤ) + b →
      (((Finset.Ioc Y1 Y2).filter (fun n : ℕ =>
          ¬ Amp.NoSelectedSquare (bands x κ θ c) T (((a : ℤ) * (n : ℤ) + b).toNat))).card : ℝ) ≤
        2 * ((Y2 - Y1 : ℕ) : ℝ) * Real.exp (-(Real.log x ^ κ)) + Real.exp (Real.log x ^ θ) := by
  classical
  intro a b κ θ c ha hk hc
  have ht : Filter.Tendsto (fun x : ℝ => Real.exp (Real.log x ^ κ)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hk).comp Real.tendsto_log_atTop)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (max (a : ℝ) 2))
  refine ⟨max A 2, ?_⟩
  intro x hx T Y1 Y2 hbase
  have hxa : A ≤ x := (le_max_left A 2).trans hx
  have hx2 : 2 ≤ x := (le_max_right A 2).trans hx
  have hx1 : 1 < x := by linarith
  let R := Real.exp (Real.log x ^ κ)
  let U := Real.exp (Real.log x ^ θ)
  let S := bandPrimes x κ θ c T
  have hR : 2 ≤ R := (le_max_right (a : ℝ) 2).trans (hA x hxa)
  have haR : (a : ℝ) ≤ R := (le_max_left (a : ℝ) 2).trans (hA x hxa)
  have hS : ∀ p ∈ S, 0 < p ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ U ∧ Nat.Coprime (p ^ 2) a := by
    intro p hp
    have hh := band_primes_bounds x κ θ c hx1 hc T p hp
    have hap : a < p := by exact_mod_cast haR.trans_lt hh.2.1
    have hn : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) hap
    exact ⟨hh.1.pos, hh.2.1, hh.2.2, ((hh.1.coprime_iff_not_dvd).mpr hn).pow_left 2⟩
  have he : (Ioc Y1 Y2).filter (fun n : ℕ =>
      ¬ Amp.NoSelectedSquare (bands x κ θ c) T (((a : ℤ) * (n : ℤ) + b).toNat)) =
      (Ioc Y1 Y2).filter (fun n : ℕ => ∃ p ∈ S, ((p ^ 2 : ℕ) : ℤ) ∣ (a : ℤ) * n + b) := by
    apply filter_congr
    intro n hn
    have hn1 : (Y1 : ℤ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
    have hnonneg : 0 ≤ (a : ℤ) * n + b := by nlinarith [Int.natCast_nonneg a]
    have hdiv (p : ℕ) : p ^ 2 ∣ ((a : ℤ) * (n : ℤ) + b).toNat ↔
        ((p ^ 2 : ℕ) : ℤ) ∣ (a : ℤ) * n + b := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hnonneg]
    simp only [Amp.NoSelectedSquare, not_forall, exists_prop, not_not, hdiv]
    change (∃ i ∈ T, ∃ p ∈ bands x κ θ c i, ((p ^ 2 : ℕ) : ℤ) ∣ (a : ℤ) * n + b) ↔
      ∃ p ∈ T.biUnion (bands x κ θ c), ((p ^ 2 : ℕ) : ℤ) ∣ (a : ℤ) * n + b
    simp only [mem_biUnion]
    aesop
  rw [he]
  have hbound := square_union_bound S a b Y1 Y2 R U hR (Real.exp_pos _).le hS
  simpa only [R, U, div_eq_mul_inv, ← Real.exp_neg] using hbound


end MobProbe1017
