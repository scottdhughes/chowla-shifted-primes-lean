import WTwiceMoment1248
import WTwiceGrowth1248
import MobSquareBound1017

namespace WProof1248
open Finset Filter

 theorem twiceDiv : WPlan.TwiceDiv := by
  classical
  intro hm C a b κ θ c hC ha hk hk1 ht hc
  let B : ℕ := C^2-1
  let D : ℝ := 2*(a:ℝ)+|(b:ℝ)|+1
  let Q : ℝ := D*(2+Real.log D)^B
  let K : ℝ := 5*Q+1
  have hD : 1 ≤ D := by dsimp [D]; linarith [show (0:ℝ) ≤ (a:ℝ) from Nat.cast_nonneg a, abs_nonneg (b:ℝ)]
  have hQ : 0 ≤ Q := by
    have hl : 0 ≤ Real.log D := Real.log_nonneg hD
    dsimp [Q]
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hQK : 5*Q ≤ K^2 := by dsimp [K]; nlinarith [sq_nonneg Q]
  obtain ⟨A, hA⟩ := MobProbe1017.part_iv a b κ θ c ha hk hc
  obtain ⟨G, hG⟩ := eventually_atTop.mp (twice_growth κ θ B hk hk1 ht)
  refine ⟨K, max A G, ?_⟩
  intro x hx T y hlo hhi hb
  have hg := hG x ((le_max_right A G).trans hx)
  have hy : 1 ≤ y := hg.2.1.trans hlo
  have hy0 : 0 ≤ y := by linarith
  let S := (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun n : ℕ =>
    ¬ Amp.NoSelectedSquare (MobPlan.bands x κ θ c) T (((a:ℤ)*(n:ℤ)+b).toNat))
  let f : ℕ → ℝ := fun n => (TypeI.tau C (((a:ℤ)*(n:ℤ)+b).toNat) : ℝ)
  have hcount0 := hA x ((le_max_left A G).trans hx) T ⌊y⌋₊ ⌊2*y⌋₊ hb
  have hwidth : ((⌊2*y⌋₊ - ⌊y⌋₊ : ℕ):ℝ) ≤ 2*y := by
    rw [Nat.cast_sub (Nat.floor_le_floor (by linarith : y ≤ 2*y))]
    have hfu := Nat.floor_le (by positivity : 0 ≤ 2*y)
    have hfl := Nat.lt_floor_add_one y
    linarith
  have hband : Real.exp (Real.log x^θ) ≤ y*Real.exp (-(Real.log x^κ)) :=
    hg.2.2.1.trans (mul_le_mul_of_nonneg_right hlo (Real.exp_nonneg _))
  have hcount : (S.card:ℝ) ≤ 5*y*Real.exp (-(Real.log x^κ)) := by
    have hw := mul_le_mul_of_nonneg_right hwidth (Real.exp_nonneg (-(Real.log x^κ)))
    dsimp [S]
    nlinarith
  have hmom : ∑ n ∈ S, (f n)^2 ≤ Q*y*(Real.log x)^B := by
    calc
      _ ≤ ∑ n ∈ Ioc ⌊y⌋₊ ⌊2*y⌋₊, (f n)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)
      _ ≤ _ := affine_moment hm C a b hC ha x y hy hhi hg.1 hb
  have hcs : (∑ n ∈ S, f n)^2 ≤ (S.card:ℝ)*(∑ n ∈ S, (f n)^2) := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  have hexp : Real.exp (-(Real.log x^κ))*Real.exp (Real.log x^κ/3) =
      (Real.exp (-(Real.log x^κ)/3))^2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have hsq : (∑ n ∈ S, f n)^2 ≤ (K*y*Real.exp (-(Real.log x^κ)/3))^2 := by
    calc
      _ ≤ (5*y*Real.exp (-(Real.log x^κ)))*(Q*y*(Real.log x)^B) :=
        hcs.trans (mul_le_mul hcount hmom (by positivity) (by positivity))
      _ ≤ (5*y*Real.exp (-(Real.log x^κ)))*(Q*y*Real.exp (Real.log x^κ/3)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hg.2.2.2 (by positivity)
      _ = 5*Q*(y*Real.exp (-(Real.log x^κ)/3))^2 := by
        calc
          _ = 5*Q*y^2*(Real.exp (-(Real.log x^κ))*Real.exp (Real.log x^κ/3)) := by ring
          _ = _ := by rw [hexp]; ring
      _ ≤ K^2*(y*Real.exp (-(Real.log x^κ)/3))^2 :=
        mul_le_mul_of_nonneg_right hQK (sq_nonneg _)
      _ = _ := by ring
  have hright : 0 ≤ K*y*Real.exp (-(Real.log x^κ)/3) := by positivity
  change (∑ n ∈ S, f n) ≤ K*y*Real.exp (-(Real.log x^κ)/3)
  have hmass : 0 ≤ ∑ n ∈ S, f n := sum_nonneg (fun n _ => by dsimp [f]; positivity)
  exact (sq_le_sq₀ hmass hright).mp hsq

end WProof1248
