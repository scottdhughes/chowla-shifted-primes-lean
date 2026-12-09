import Uniform1329

open Finset Titch Filter Topology
namespace DiscTail1329

lemma tail_deviation (k : ℕ) (h : ℤ) (hh : h ≠ 0) (w : ℝ) (hw : 2 ≤ w)
    (hhw : (h.natAbs : ℝ) ≤ w) (hlog : 2 ≤ Real.log w)
    (s : ℂ) (hs : 1 - 1 / Real.log w ≤ s.re) (q : Nat.Primes)
    (hqw : w < ((q : ℕ) : ℝ)) :
    ‖locFactor k h q s - 1‖ ≤
      (2 ^ (k + 2) + 4) * ((q : ℕ) : ℝ) ^ (-2 + 1 / Real.log w) := by
  have hq1 : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.prop.one_le
  have hq0 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.prop.pos
  have hL : 0 < Real.log w := by linarith
  have hd : 1 / Real.log w ≤ 1/2 :=
    (div_le_div_iff₀ hL (by norm_num)).mpr (by linarith)
  have hdn : 0 ≤ 1 / Real.log w := by positivity
  have hs0 : 0 < s.re := by linarith
  have hnd : ¬ ((q : ℕ) : ℤ) ∣ h := by
    intro hdiv
    have hle : (q : ℕ) ≤ h.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hh) (Int.natCast_dvd.mp hdiv)
    have hle' : ((q : ℕ) : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast hle
    linarith
  have hp : ((q : ℕ) : ℝ) ^ (-s.re) / (q : ℕ) ≤
      ((q : ℕ) : ℝ) ^ (-2 + 1 / Real.log w) := by
    calc _ = ((q : ℕ) : ℝ) ^ (-s.re - 1) := by
          rw [Real.rpow_sub hq0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hp2 : 1 / ((q : ℕ) : ℝ) ^ 2 ≤
      ((q : ℕ) : ℝ) ^ (-2 + 1 / Real.log w) := by
    have he : 1 / ((q : ℕ) : ℝ) ^ 2 = ((q : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hq0.le, Real.rpow_two]
      simp only [one_div]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hf := OwnerTitch.factor_bound k h s hs0 q q.prop hnd
  calc _ ≤ 2 ^ (k + 2) * (((q : ℕ) : ℝ) ^ (-s.re) / (q : ℕ)) +
      4 * (1 / ((q : ℕ) : ℝ) ^ 2) := hf
    _ ≤ 2 ^ (k + 2) * ((q : ℕ) : ℝ) ^ (-2 + 1 / Real.log w) +
      4 * ((q : ℕ) : ℝ) ^ (-2 + 1 / Real.log w) := by gcongr
    _ = _ := by ring

lemma tail_sum_bound (k : ℕ) (h : ℤ) (hh : h ≠ 0) (w : ℝ) (hw : 2 ≤ w)
    (hhw : (h.natAbs : ℝ) ≤ w) (hlog : 2 ≤ Real.log w)
    (s : ℂ) (hs : 1 - 1 / Real.log w ≤ s.re) (t : Finset Nat.Primes)
    (ht : ∀ q ∈ t, w < ((q : ℕ) : ℝ)) :
    ∑ q ∈ t, ‖locFactor k h q s - 1‖ ≤
      (4 * Real.exp 1 * (2 ^ (k + 2) + 4)) / w := by
  classical
  have hts : ∑ q ∈ t, ((q : ℕ) : ℝ) ^ (-2 + 1 / Real.log w) ≤
      4 * Real.exp 1 / w := by
    rw [← Finset.sum_image (f := fun n : ℕ => (n : ℝ) ^ (-2 + 1 / Real.log w))
      (g := fun q : Nat.Primes => (q : ℕ)) (fun a _ b _ hab => Nat.Primes.coe_nat_injective hab)]
    apply moving_rpow_tail _ w hw hlog
    intro n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
    exact ht q hq
  calc _ ≤ ∑ q ∈ t, (2 ^ (k + 2) + 4) * ((q : ℕ) : ℝ) ^ (-2 + 1 / Real.log w) :=
      Finset.sum_le_sum (fun q hq => tail_deviation k h hh w hw hhw hlog s hs q (ht q hq))
    _ = (2 ^ (k + 2) + 4) * ∑ q ∈ t, ((q : ℕ) : ℝ) ^ (-2 + 1 / Real.log w) := by rw [mul_sum]
    _ ≤ (2 ^ (k + 2) + 4) * (4 * Real.exp 1 / w) := mul_le_mul_of_nonneg_left hts (by positivity)
    _ = _ := by ring

end DiscTail1329
