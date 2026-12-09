import MobPlanDefs

/- Elementary band/count/data facts adapted from n97, MobBands1017.lean.
The proof is in a fresh namespace and imports only the frozen definitions. -/

open scoped BigOperators
open Finset
namespace MobPins1034
open MobPlan

lemma band_mem (x κ c : ℝ) (i p : ℕ) : p ∈ band x κ c i ↔
    p.Prime ∧ Real.exp (bw x κ c i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * bw x κ c i) := by
  simp only [band, mem_filter, mem_range]
  have hh : p < ⌊Real.exp (c * bw x κ c i)⌋₊ + 1 ↔ (p : ℝ) ≤ Real.exp (c * bw x κ c i) := by
    rw [Nat.lt_succ_iff, Nat.le_floor_iff (Real.exp_pos _).le]
  tauto


lemma bw_mono (x κ c : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ c) : Monotone (bw x κ c) := by
  intro i j hij
  unfold bw
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 8 * c) hij)
    (Real.rpow_nonneg (Real.log_nonneg hx) _)


lemma nstar_finite (x κ θ c : ℝ) (hx : 1 < x) (hc : 1 ≤ c) :
    Set.Finite {i : ℕ | c * bw x κ c i ≤ Real.log x ^ θ} := by
  have ha : 0 < c * Real.log x ^ κ := mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos hx) _)
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log x ^ θ / (c * Real.log x ^ κ))
  apply (Set.finite_Iio m).subset
  intro i hi
  have hg : (i : ℝ) ≤ (8 * c) ^ i := by
    clear hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have hp : 1 ≤ (8 * c) ^ i := one_le_pow₀ (by linarith)
      nlinarith
  have hi' : (i : ℝ) ≤ Real.log x ^ θ / (c * Real.log x ^ κ) := by
    apply (le_div_iff₀ ha).mpr
    have hi'' : c * Real.log x ^ κ * (8 * c) ^ i ≤ Real.log x ^ θ := by simpa [bw, mul_assoc] using hi
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left hg ha.le).trans hi''
  have : (i : ℝ) < m := hi'.trans_lt hm
  exact_mod_cast this

lemma nstar_iff (x κ θ c : ℝ) (hx : 1 < x) (hc : 1 ≤ c) (i : ℕ) :
    i < Nstar x κ θ c ↔ c * bw x κ c i ≤ Real.log x ^ θ := by
  let S : Set ℕ := {j | c * bw x κ c j ≤ Real.log x ^ θ}
  have hs : S.Finite := nstar_finite x κ θ c hx hc
  have down : ∀ i j : ℕ, i ≤ j → j ∈ S → i ∈ S := by
    intro i j hij hj
    exact (mul_le_mul_of_nonneg_left (bw_mono x κ c hx.le hc hij) (by linarith)).trans hj
  change i < S.ncard ↔ i ∈ S
  constructor
  · intro hi
    by_contra hn
    have hsub : S ⊆ Set.Iio i := by
      intro j hj
      by_contra hjn
      exact hn (down i j (le_of_not_gt hjn) hj)
    have hcard := Set.ncard_le_ncard hsub (Set.finite_Iio i)
    simp only [Set.ncard_Iio_nat] at hcard
    omega
  · intro hi
    have hsub : Set.Iic i ⊆ S := fun j hj => down j i hj hi
    have hcard := Set.ncard_le_ncard hsub hs
    simp only [Set.ncard_Iic_nat] at hcard
    omega


noncomputable def basePositions : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    have hz : z = Count.e1 := mem_singleton.mp hz
    subst z
    norm_num [Count.Primitive, Count.e1]
  root_mem := mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    simp only [mem_singleton] at hz hz'
    subst z; subst z'
    norm_num [Count.tau, Count.e1]

noncomputable def makeData (K : ℕ) (b : Fin K → Finset ℕ) (w : Fin K → ℝ) : Dirty.Data where
  K := K
  J := 0
  band := b
  w := w
  ρ := 0
  Zz := basePositions
  W := { w := fun _ => (0, 1)
         det_one := by
           intro z
           have hz : z.val = Count.e1 := mem_singleton.mp z.property
           rw [hz]
           norm_num [Count.det, Count.e1] }

lemma tdata_exists (x κ θ c : ℝ) (T : Finset (Fin (Nstar x κ θ c))) :
    ∃ X : Dirty.Data, TData x κ θ c T X := by
  let e := T.orderEmbOfFin rfl
  refine ⟨makeData T.card (fun j => band x κ c (e j)) (fun j => bw x κ c (e j)), e, e.strictMono, ?_, ?_⟩
  · ext i
    constructor
    · rintro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact T.orderEmbOfFin_mem rfl j
    · intro hi
      obtain ⟨j, hj⟩ := (T.orderIsoOfFin rfl).surjective ⟨i, hi⟩
      exact mem_image.mpr ⟨j, mem_univ _, congrArg Subtype.val hj⟩
  · intro j; exact ⟨rfl, rfl⟩


end MobPins1034
