import MobPlan
import AmpStmt

open scoped BigOperators
open Finset
namespace MobProbe1017
open MobPlan

lemma band_mem (x κ c : ℝ) (i p : ℕ) : p ∈ band x κ c i ↔
    p.Prime ∧ Real.exp (bw x κ c i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * bw x κ c i) := by
  simp only [band, mem_filter, mem_range]
  have hh : p < ⌊Real.exp (c * bw x κ c i)⌋₊ + 1 ↔ (p : ℝ) ≤ Real.exp (c * bw x κ c i) := by
    rw [Nat.lt_succ_iff, Nat.le_floor_iff (Real.exp_pos _).le]
  tauto

lemma bw_nonneg (x κ c : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ c) (i : ℕ) : 0 ≤ bw x κ c i := by
  unfold bw
  exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _) (pow_nonneg (by linarith) _)

lemma bw_mono (x κ c : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ c) : Monotone (bw x κ c) := by
  intro i j hij
  unfold bw
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 8 * c) hij)
    (Real.rpow_nonneg (Real.log_nonneg hx) _)

lemma bw_gap (x κ c : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ c) (i j : ℕ) (hij : i < j) :
    c * bw x κ c i ≤ bw x κ c j := by
  have hb := bw_nonneg x κ c hx hc i
  have hs : bw x κ c (i + 1) = (8 * c) * bw x κ c i := by unfold bw; rw [pow_succ]; ring
  have hm := bw_mono x κ c hx hc (Nat.succ_le_of_lt hij)
  rw [hs] at hm
  have : 0 ≤ c * bw x κ c i := mul_nonneg (by linarith) hb
  nlinarith

lemma prime_bands (x κ θ c : ℝ) : Amp.PrimeBands (bands x κ θ c) := by
  intro i p hp
  exact ((band_mem x κ c i p).mp hp).1

lemma disjoint_bands (x κ θ c : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ c) :
    Amp.DisjointBands (bands x κ θ c) := by
  have aux : ∀ i j : Fin (Nstar x κ θ c), i < j → Disjoint (bands x κ θ c i) (bands x κ θ c j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hp hq
    have hu := ((band_mem x κ c i p).mp hp).2.2
    have hl := ((band_mem x κ c j p).mp hq).2.1
    have he := Real.exp_le_exp.mpr (bw_gap x κ c hx hc i j hij)
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm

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

lemma band_primes_bounds (x κ θ c : ℝ) (hx : 1 < x) (hc : 1 ≤ c)
    (W : Finset (Fin (Nstar x κ θ c))) (p : ℕ) (hp : p ∈ bandPrimes x κ θ c W) :
    p.Prime ∧ Real.exp (Real.log x ^ κ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ) := by
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  have hh := (band_mem x κ c i p).mp hpi
  have hlow : Real.log x ^ κ ≤ bw x κ c i := by
    have hpow : 1 ≤ (8 * c) ^ (i : ℕ) := one_le_pow₀ (by linarith)
    have := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Real.log_nonneg hx.le) κ)
    simpa [bw] using this
  exact ⟨hh.1, (Real.exp_le_exp.mpr hlow).trans_lt hh.2.1,
    hh.2.2.trans (Real.exp_le_exp.mpr ((nstar_iff x κ θ c hx hc i).mp i.isLt))⟩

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

lemma tdata_equiv (x κ θ c : ℝ) (T : Finset (Fin (Nstar x κ θ c)))
    (X : Dirty.Data) (ht : TData x κ θ c T X) :
    ∃ e : Fin X.K ≃ T, ∀ i, Dirty.P X i = bands x κ θ c (e i).val := by
  classical
  obtain ⟨e, he, him, hb⟩ := ht
  have hmem (i : Fin X.K) : e i ∈ T := by rw [← him]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  let f : Fin X.K → T := fun i => ⟨e i, hmem i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij; exact he.injective (congrArg Subtype.val hij)
    · intro j
      have hj : j.val ∈ univ.image e := by rw [him]; exact j.property
      obtain ⟨i, hi, hij⟩ := mem_image.mp hj
      exact ⟨i, Subtype.ext hij⟩
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  intro i
  change (X.band i).filter Nat.Prime = bands x κ θ c (e i)
  rw [(hb i).1]
  apply filter_eq_self.mpr
  intro p hp
  exact ((band_mem x κ c (e i) p).mp hp).1

lemma tdata_card (x κ θ c : ℝ) (T : Finset (Fin (Nstar x κ θ c)))
    (X : Dirty.Data) (ht : TData x κ θ c T X) : X.K = T.card := by
  obtain ⟨e, he⟩ := tdata_equiv x κ θ c T X ht
  have h := Fintype.card_congr e
  simpa using h

lemma tdata_subset (x κ θ c : ℝ) (T : Finset (Fin (Nstar x κ θ c)))
    (X : Dirty.Data) (ht : TData x κ θ c T X) : ∀ i, Dirty.P X i ⊆ bandPrimes x κ θ c T := by
  obtain ⟨e, he⟩ := tdata_equiv x κ θ c T X ht
  intro i p hp
  rw [he] at hp
  exact mem_biUnion.mpr ⟨(e i).val, (e i).property, hp⟩

lemma tdata_disjoint (x κ θ c : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ c)
    (T : Finset (Fin (Nstar x κ θ c))) (X : Dirty.Data) (ht : TData x κ θ c T X) :
    ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j) := by
  obtain ⟨e, he⟩ := tdata_equiv x κ θ c T X ht
  intro i j hij
  rw [he, he]
  exact disjoint_bands x κ θ c hx hc _ _ (by intro h; exact hij (e.injective (Subtype.ext h)))

end MobProbe1017
