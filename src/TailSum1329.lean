import TitchPlan
import OwnerTitch2

open Finset Filter Topology MeasureTheory
namespace DiscTail1329

lemma finite_rpow_tail (t : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) (p : ℝ)
    (hp : p < -1) (ht : ∀ n ∈ t, N < n) :
    ∑ n ∈ t, (n : ℝ) ^ p ≤ -(N : ℝ) ^ (p + 1) / (p + 1) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : ∑ n ∈ t, (n : ℝ) ^ p ≤
      ∑ n ∈ Ico N (t.sup id), ((n + 1 : ℕ) : ℝ) ^ p := by
    apply sum_le_sum_of_injOn (fun n : ℕ => n - 1)
    · intro a ha b hb hab
      have := ht a ha
      have := ht b hb
      change a - 1 = b - 1 at hab
      omega
    · intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      have := ht n hn
      have : n ≤ t.sup id := le_sup (f := id) hn
      simp only [mem_Ico]
      omega
    · intro n hn
      have := ht n hn
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1]
    · intro n _ _
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hanti : AntitoneOn (fun x : ℝ => x ^ p) (Set.Icc (N : ℝ) ((t.sup id : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hN0.trans_le hx.1) hxy (by linarith)
  exact hsub.trans ((hanti.sum_Ico_le_integral
    (integrableOn_Ioi_rpow_of_lt hp hN0)
    (fun x hx => Real.rpow_nonneg (hN0.le.trans (Set.mem_Ioi.mp hx).le) _)).trans_eq
      (integral_Ioi_rpow_of_lt hp hN0))

lemma moving_rpow_tail (t : Finset ℕ) (w : ℝ) (hw : 2 ≤ w) (hlog : 2 ≤ Real.log w)
    (ht : ∀ n ∈ t, w < n) :
    ∑ n ∈ t, (n : ℝ) ^ (-2 + 1 / Real.log w) ≤ 4 * Real.exp 1 / w := by
  have hw0 : 0 < w := by linarith
  have hL : 0 < Real.log w := by linarith
  let d : ℝ := 1 / Real.log w
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdhalf : d ≤ 1 / 2 := by dsimp [d]; exact (div_le_div_iff₀ hL (by norm_num)).mpr (by linarith)
  have hN : 1 ≤ ⌊w⌋₊ := (Nat.le_floor_iff hw0.le).mpr (by norm_num; linarith)
  have hN0 : (0 : ℝ) < ⌊w⌋₊ := by exact_mod_cast hN
  have hNle : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le hw0.le
  have hNge : w / 2 ≤ (⌊w⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one w
    have hN1 : (1 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast hN
    linarith
  have htN : ∀ n ∈ t, ⌊w⌋₊ < n := by
    intro n hn
    by_contra hc
    have hnle : (n : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast (Nat.le_of_not_gt hc)
    linarith [ht n hn]
  have hbase := finite_rpow_tail t ⌊w⌋₊ hN (-2 + d) (by linarith) htN
  have hwd : w ^ d = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hw0]
    congr 1
    dsimp [d]
    field_simp
  have hNd : (⌊w⌋₊ : ℝ) ^ d ≤ Real.exp 1 := by
    rw [← hwd]
    exact Real.rpow_le_rpow hN0.le hNle hd0
  have hpow : (⌊w⌋₊ : ℝ) ^ (-2 + d + 1) = (⌊w⌋₊ : ℝ) ^ d / (⌊w⌋₊ : ℝ) := by
    rw [show -2 + d + 1 = d - 1 by ring, Real.rpow_sub hN0, Real.rpow_one]
  have hquot : (⌊w⌋₊ : ℝ) ^ d / (⌊w⌋₊ : ℝ) ≤ 2 * Real.exp 1 / w := by
    apply (div_le_iff₀ hN0).mpr
    rw [div_mul_eq_mul_div, le_div_iff₀ hw0]
    calc (⌊w⌋₊ : ℝ) ^ d * w ≤ Real.exp 1 * w := mul_le_mul_of_nonneg_right hNd hw0.le
      _ ≤ 2 * Real.exp 1 * (⌊w⌋₊ : ℝ) := by nlinarith [Real.exp_pos (1 : ℝ)]
  have hden : 0 < 1 - d := by linarith
  have hid : -(⌊w⌋₊ : ℝ) ^ (-2 + d + 1) / (-2 + d + 1) =
      ((⌊w⌋₊ : ℝ) ^ d / (⌊w⌋₊ : ℝ)) / (1 - d) := by
    rw [hpow]
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  change ∑ n ∈ t, (n : ℝ) ^ (-2 + d) ≤ _
  apply hbase.trans
  rw [hid, div_le_iff₀ hden]
  have he : 0 ≤ Real.exp 1 / w := by positivity
  have hx : 0 ≤ (Real.exp 1 / w) * (1 - 2 * d) := mul_nonneg he (by linarith)
  calc _ ≤ 2 * Real.exp 1 / w := hquot
    _ = 2 * (Real.exp 1 / w) := by ring
    _ ≤ (4 * (1 - d)) * (Real.exp 1 / w) :=
      mul_le_mul_of_nonneg_right (by linarith) he
    _ = _ := by ring

end DiscTail1329
