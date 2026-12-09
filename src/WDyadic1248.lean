import WeightedPlan
import DyadicSumProof1031

namespace WProof1248
open Finset

lemma prefix_bound (t : ℕ → ℂ) (M s : ℝ)
    (ht : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ s → ‖t n‖ ≤ M)
    (y : ℝ) (hy : 0 ≤ y) (hys : y ≤ s) (hM : 0 ≤ M) :
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, t n‖ ≤ M * y := by
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, t n‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖t n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, M := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
      apply ht n hn1
      exact ((by exact_mod_cast hny : (n : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy)).trans hys
    _ = M * (⌊y⌋₊ : ℝ) := by simp [mul_comm]
    _ ≤ M * y := mul_le_mul_of_nonneg_left (Nat.floor_le hy) hM

theorem dyadicW : WPlan.DyadicW := by
  intro t x B M hx hM ht hB
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = x ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hs_def] at ht hB ⊢
  have hs1 : 1 ≤ s := by rw [hs_def]; exact Real.one_le_rpow hx (by norm_num)
  have hsx : s ≤ x := by
    calc s = x ^ (1 / 2 : ℝ) := hs_def
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have hx0 : 0 < x := by linarith
  -- `B ≥ 0`, from the range hypothesis at `y = x / 2`.
  have hB0 : 0 ≤ B := by
    have h := hB (x / 2) (by linarith) (by linarith)
    have h0 : 0 ≤ ‖∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * (x / 2)⌋₊, t n‖ := norm_nonneg _
    by_contra hneg
    push Not at hneg
    have : B * (x / 2) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  -- the trivial range
  have base : ∀ y : ℝ, 0 ≤ y → y < s → ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, t n‖ ≤ M * s + B * y := by
    intro y hy0 hys
    have h1 := prefix_bound t M s ht y hy0 hys.le hM
    have hMs : M * y ≤ M * s := mul_le_mul_of_nonneg_left hys.le hM
    have h2 : 0 ≤ B * y := mul_nonneg hB0 hy0
    linarith
  -- one doubling
  have split : ∀ z : ℝ, 0 ≤ z →
      ∑ n ∈ Finset.Icc 1 ⌊2 * z⌋₊, t n =
        ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, t n + ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊2 * z⌋₊, t n := by
    intro z hz
    have hmono : ⌊z⌋₊ ≤ ⌊2 * z⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Opus1031Dyadic.Icc_one_eq_Ioc_zero, Opus1031Dyadic.Icc_one_eq_Ioc_zero]
    exact (Finset.sum_Ioc_consecutive t (Nat.zero_le _) hmono).symm
  have key : ∀ k : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ x → y < 2 ^ k * s →
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, t n‖ ≤ M * s + B * y := by
    intro k
    induction k with
    | zero =>
      intro y hy0 _ hyk
      rw [pow_zero, one_mul] at hyk
      exact base y hy0 hyk
    | succ k ih =>
      intro y hy0 hyx hyk
      by_cases hys : y < s
      · exact base y hy0 hys
      · push Not at hys
        obtain ⟨z, hz⟩ : ∃ z : ℝ, z = y / 2 := ⟨_, rfl⟩
        have hz0 : 0 ≤ z := by rw [hz]; positivity
        have hyz : y = 2 * z := by rw [hz]; ring
        have hzx : z ≤ x := by linarith
        have hzk : z < 2 ^ k * s := by
          rw [pow_succ] at hyk
          have h2k : (0 : ℝ) ≤ 2 ^ k * s := by positivity
          nlinarith
        have hIH := ih z hz0 hzx hzk
        have hrange := hB z (by linarith) (by linarith)
        rw [hyz, split z hz0]
        calc ‖∑ n ∈ Finset.Icc 1 ⌊z⌋₊, t n + ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊2 * z⌋₊, t n‖
            ≤ ‖∑ n ∈ Finset.Icc 1 ⌊z⌋₊, t n‖ + ‖∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊2 * z⌋₊, t n‖ :=
              norm_add_le _ _
          _ ≤ (M * s + B * z) + B * z := add_le_add hIH hrange
          _ = M * s + B * (2 * z) := by ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  have hxk : x < 2 ^ k * s := by
    have : (2 : ℝ) ^ k ≤ 2 ^ k * s := le_mul_of_one_le_right (by positivity) hs1
    linarith
  exact key k x hx0.le le_rfl hxk

end WProof1248
