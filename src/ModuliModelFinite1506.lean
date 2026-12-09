import ModuliPlanPatch
import ModuliAuxDimension

namespace ModuliModelFinite1506
open Finset ModuliPlan

noncomputable instance prefixFintype (N : ℕ) (κ x : ℝ) : Fintype (Prefix N κ x) :=
  inferInstanceAs (Fintype ((i : Fin N) → {p : ℕ // p ∈ Moduli.band 2 (w N κ x i.castSucc)}))

lemma Lw_nonneg (W : ℝ) (n : ℕ) : 0 ≤ Moduli.Lw W n := by
  unfold Moduli.Lw
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact div_nonneg (by positivity) (by linarith)
  · split_ifs <;> norm_num

lemma sum_snoc (N : ℕ) (α : Fin (N+1) → Type) [∀ i, Fintype (α i)]
    (f : ((i : Fin (N+1)) → α i) → ℝ) :
    (∑ a, f a) = ∑ a : ((i : Fin N) → α i.castSucc), ∑ p : α (Fin.last N), f (Fin.snoc a p) := by
  classical
  rw [← (Fin.snocEquiv α).sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

set_option maxHeartbeats 600000 in
lemma modelMass_split (ν : ℤ) (N : ℕ) (B κ x : ℝ) (h : ℕ) :
    modelMass ν N B κ x h =
      ∑ a : Prefix N κ x, ∑ p ∈ lastPrimes ν N κ x h (prefixProd N κ x a),
        Moduli.Lw (W B x) (shifted ν h (prefixProd N κ x a) p).toNat := by
  classical
  unfold modelMass Moduli.Sh
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re]
  rw [sum_snoc]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  change Prefix N κ x at a
  change (∑ p : {p : ℕ // p ∈ Moduli.band 2 (wLast N κ x)},
    if x < (shifted ν h (prefixProd N κ x a) p.val : ℝ) ∧
      (shifted ν h (prefixProd N κ x a) p.val : ℝ) ≤ 2*x then
      Moduli.Lw (W B x) (shifted ν h (prefixProd N κ x a) p.val).toNat else 0) = _
  simpa only [lastPrimes, Finset.sum_filter] using
    (Finset.sum_coe_sort (Moduli.band 2 (wLast N κ x)) (fun p : ℕ =>
      if x < (shifted ν h (prefixProd N κ x a) p : ℝ) ∧
        (shifted ν h (prefixProd N κ x a) p : ℝ) ≤ 2*x then
        Moduli.Lw (W B x) (shifted ν h (prefixProd N κ x a) p).toNat else 0))

lemma prefix_reciprocal_sum (N : ℕ) (κ x : ℝ) :
    (∑ a : Prefix N κ x, (1 : ℝ) / prefixProd N κ x a) =
      ∏ i : Fin N, Moduli.Vsum 2 (w N κ x i.castSucc) := by
  classical
  symm
  calc
    _ = ∏ i : Fin N, ∑ p : {p : ℕ // p ∈ Moduli.band 2 (w N κ x i.castSucc)},
        (1 : ℝ) / p.val := by
      apply Finset.prod_congr rfl
      intro i _
      exact (Finset.sum_coe_sort _ _).symm
    _ = ∑ a : Prefix N κ x, ∏ i : Fin N, (1 : ℝ) / (a i).val := Fintype.prod_sum _
    _ = _ := by simp only [prefixProd, Nat.cast_prod, one_div, Finset.prod_inv_distrib]

lemma last_log_bounds {ν : ℤ} {N : ℕ} {κ x : ℝ} {h a p : ℕ}
    (hp : p ∈ lastPrimes ν N κ x h a) :
    wLast N κ x ≤ Real.log p ∧ Real.log p ≤ 2*wLast N κ x := by
  have hb := (ModuliAux.mem_band_iff 2 (wLast N κ x) p).mp (Finset.mem_filter.mp hp).1
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hb.1.pos
  constructor
  · have he := Real.log_lt_log (Real.exp_pos _) hb.2.1
    simpa using le_of_lt he
  · have he := Real.log_le_log hp0 hb.2.2
    simpa using he

lemma weighted_le (ν : ℤ) (N : ℕ) (B κ x : ℝ) (h a : ℕ) :
    weightedModel ν N B κ x h a ≤ 2*wLast N κ x *
      ∑ p ∈ lastPrimes ν N κ x h a, Moduli.Lw (W B x) (shifted ν h a p).toNat := by
  unfold weightedModel
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  exact (mul_le_mul_of_nonneg_left (last_log_bounds hp).2 (Lw_nonneg _ _)).trans_eq (mul_comm _ _)

lemma X_ge_count (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) :
    wLast N κ x * (lastPrimes ν N κ x h a).card ≤ X ν N κ x h a := by
  unfold X
  calc
    _ = ∑ _p ∈ lastPrimes ν N κ x h a, wLast N κ x := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun _ hp => (last_log_bounds hp).1

end ModuliModelFinite1506
