import DkPlan

/-!
# `DkPlan.S5b` : `LSeries (Uw k h w) = Titch.Aw k h w` as functions `ℂ → ℂ`

Every arithmetic function built here has finite support, so its L-series converges absolutely at every
`s : ℂ`; on finitely supported functions `LSeries · s` is additive and multiplicative (Dirichlet product),
sends the unit `1` and `cst c` to `1` and `c`, and `ind q` (`q ≠ 0`) to `q ^ (-s)`. The factor `Ufac k h q`
is then sent to `Titch.locFactor k h q s`, and the finite products over the primes of `Icc 1 ⌊w⌋₊` agree.
No hypothesis on `k`, `h`, `w` or `s`.
-/

namespace LSerU1346

open Finset

/-- Finite support: `f n = 0` for all `n > B`. -/
def FinSupp (f : ArithmeticFunction ℂ) : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → f n = 0

theorem cst_apply (c : ℂ) (n : ℕ) : DkPlan.cst c n = if n = 1 then c else 0 := rfl

theorem ind_apply (q n : ℕ) : DkPlan.ind q n = if n = q ∧ n ≠ 0 then 1 else 0 := rfl

theorem summable_of_finSupp {f : ArithmeticFunction ℂ} (hf : FinSupp f) (s : ℂ) :
    LSeriesSummable (fun n => f n) s := by
  obtain ⟨B, hB⟩ := hf
  apply summable_of_ne_finset_zero (s := Finset.range (B + 1))
  intro n hn
  have hBn : B < n := by simp only [Finset.mem_range] at hn; omega
  simp [LSeries.term, hB n hBn]

theorem finSupp_mul {f g : ArithmeticFunction ℂ} (hf : FinSupp f) (hg : FinSupp g) :
    FinSupp (f * g) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨B * D, fun n hn => ?_⟩
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  obtain ⟨hx1, _⟩ := hx
  by_cases h1 : B < x.1
  · rw [hB _ h1, zero_mul]
  · by_cases h2 : D < x.2
    · rw [hD _ h2, mul_zero]
    · exfalso
      have : x.1 * x.2 ≤ B * D := Nat.mul_le_mul (not_lt.mp h1) (not_lt.mp h2)
      omega

theorem finSupp_add {f g : ArithmeticFunction ℂ} (hf : FinSupp f) (hg : FinSupp g) :
    FinSupp (f + g) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨max B D, fun n hn => ?_⟩
  rw [ArithmeticFunction.add_apply, hB n (by omega), hD n (by omega), add_zero]

theorem finSupp_neg {f : ArithmeticFunction ℂ} (hf : FinSupp f) : FinSupp (-f) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun n hn => by rw [ArithmeticFunction.neg_apply, hB n hn, neg_zero]⟩

theorem finSupp_sub {f g : ArithmeticFunction ℂ} (hf : FinSupp f) (hg : FinSupp g) :
    FinSupp (f - g) := by
  rw [sub_eq_add_neg]
  exact finSupp_add hf (finSupp_neg hg)

theorem finSupp_one : FinSupp (1 : ArithmeticFunction ℂ) :=
  ⟨1, fun n hn => by simp [show n ≠ 1 by omega]⟩

theorem finSupp_cst (c : ℂ) : FinSupp (DkPlan.cst c) :=
  ⟨1, fun n hn => by simp [cst_apply, show n ≠ 1 by omega]⟩

theorem finSupp_ind (q : ℕ) : FinSupp (DkPlan.ind q) :=
  ⟨q, fun n hn => by simp [ind_apply, show n ≠ q by omega]⟩

theorem finSupp_pow {f : ArithmeticFunction ℂ} (hf : FinSupp f) (k : ℕ) : FinSupp (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact finSupp_one
  | succ k ih => rw [pow_succ]; exact finSupp_mul ih hf

theorem finSupp_prod (t : Finset ℕ) (F : ℕ → ArithmeticFunction ℂ) (hF : ∀ i ∈ t, FinSupp (F i)) :
    FinSupp (∏ i ∈ t, F i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact finSupp_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact finSupp_mul (hF a (Finset.mem_insert_self a t))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- The L-series of a Dirichlet product of finitely supported functions, at any `s`. -/
theorem ls_mul {f g : ArithmeticFunction ℂ} (hf : FinSupp f) (hg : FinSupp g) (s : ℂ) :
    LSeries (fun n => (f * g) n) s = LSeries (fun n => f n) s * LSeries (fun n => g n) s :=
  ArithmeticFunction.LSeries_mul' (summable_of_finSupp hf s) (summable_of_finSupp hg s)

theorem ls_sub {f g : ArithmeticFunction ℂ} (hf : FinSupp f) (hg : FinSupp g) (s : ℂ) :
    LSeries (fun n => (f - g) n) s = LSeries (fun n => f n) s - LSeries (fun n => g n) s := by
  have hfun : (fun n => (f - g) n) = (fun n => f n) - (fun n => g n) := by
    funext n
    simp [sub_eq_add_neg]
  rw [hfun, LSeries_sub (summable_of_finSupp hf s) (summable_of_finSupp hg s)]

theorem ls_one (s : ℂ) : LSeries (fun n => (1 : ArithmeticFunction ℂ) n) s = 1 := by
  unfold LSeries
  rw [tsum_eq_single 1]
  · simp [LSeries.term]
  · intro n hn
    simp [LSeries.term, hn]

theorem ls_cst (c s : ℂ) : LSeries (fun n => DkPlan.cst c n) s = c := by
  unfold LSeries
  rw [tsum_eq_single 1]
  · simp [LSeries.term, cst_apply]
  · intro n hn
    simp [LSeries.term, cst_apply, hn]

theorem ls_ind (q : ℕ) (hq : q ≠ 0) (s : ℂ) :
    LSeries (fun n => DkPlan.ind q n) s = (q : ℂ) ^ (-s) := by
  unfold LSeries
  rw [tsum_eq_single q]
  · simp [LSeries.term, ind_apply, hq, Complex.cpow_neg, one_div]
  · intro n hn
    simp [LSeries.term, ind_apply, hn]

theorem ls_pow {f : ArithmeticFunction ℂ} (hf : FinSupp f) (k : ℕ) (s : ℂ) :
    LSeries (fun n => (f ^ k) n) s = LSeries (fun n => f n) s ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ls_one s
  | succ k ih => rw [pow_succ, ls_mul (finSupp_pow hf k) hf, ih, pow_succ]

theorem ls_prod (t : Finset ℕ) (F : ℕ → ArithmeticFunction ℂ) (hF : ∀ i ∈ t, FinSupp (F i))
    (s : ℂ) : LSeries (fun n => (∏ i ∈ t, F i) n) s = ∏ i ∈ t, LSeries (fun n => F i n) s := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact ls_one s
  | insert a t ha ih =>
    have hFa : FinSupp (F a) := hF a (Finset.mem_insert_self a t)
    have hFt : ∀ i ∈ t, FinSupp (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ls_mul hFa (finSupp_prod t F hFt), ih hFt]

theorem finSupp_Ufac (k : ℕ) (h : ℤ) (q : ℕ) : FinSupp (DkPlan.Ufac k h q) := by
  have hE : FinSupp (1 - DkPlan.ind q) := finSupp_sub finSupp_one (finSupp_ind q)
  unfold DkPlan.Ufac
  split_ifs
  · exact finSupp_mul (finSupp_cst _) (finSupp_pow hE k)
  · exact finSupp_mul (finSupp_cst _)
      (finSupp_sub finSupp_one (finSupp_mul (finSupp_cst _) (finSupp_pow hE k)))

/-- The factor at `q`: `LSeries (Ufac k h q) s = Titch.locFactor k h q s` for `q ≠ 0`, every `s`. -/
theorem ls_Ufac (k : ℕ) (h : ℤ) (q : ℕ) (hq : q ≠ 0) (s : ℂ) :
    LSeries (fun n => DkPlan.Ufac k h q n) s = Titch.locFactor k h q s := by
  have hE : FinSupp (1 - DkPlan.ind q) := finSupp_sub finSupp_one (finSupp_ind q)
  have hLE : LSeries (fun n => (1 - DkPlan.ind q) n) s = 1 - (q : ℂ) ^ (-s) := by
    rw [ls_sub finSupp_one (finSupp_ind q), ls_one, ls_ind q hq]
  unfold DkPlan.Ufac Titch.locFactor
  split_ifs with hd
  · rw [ls_mul (finSupp_cst _) (finSupp_pow hE k), ls_cst, ls_pow hE, hLE]
  · have hW : FinSupp (DkPlan.cst (1 / ((q : ℂ) - 1)) * (1 - DkPlan.ind q) ^ k) :=
      finSupp_mul (finSupp_cst _) (finSupp_pow hE k)
    rw [ls_mul (finSupp_cst _) (finSupp_sub finSupp_one hW), ls_cst, ls_sub finSupp_one hW, ls_one,
      ls_mul (finSupp_cst _) (finSupp_pow hE k), ls_cst, ls_pow hE, hLE]
    ring

/-- `DkPlan.S5b`: `LSeries (Uw k h w) = Titch.Aw k h w` as functions `ℂ → ℂ`, for all `k`, `h`, `w`. -/
theorem s5b : DkPlan.S5b := by
  intro k h w
  funext s
  unfold DkPlan.Uw Titch.Aw
  rw [ls_prod _ _ (fun q _ => finSupp_Ufac k h q) s]
  apply Finset.prod_congr rfl
  intro q hq
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  exact ls_Ufac k h q (by omega) s

end LSerU1346
