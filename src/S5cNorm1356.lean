import DkPlan
import LSerU1346
import S5aCore1345

/-!
# A weighted l1 norm on finitely supported arithmetic functions

`Nm f = ∑' m, ‖f m‖ * m^(-1/2)`. For finitely supported `f`, `g` (support bound in the sense of
`LSerU1346.FinSupp`): `Nm (f + g) ≤ Nm f + Nm g`, `Nm (cst c * f) = ‖c‖ Nm f`, `Nm 1 = 1`, `Nm (ind q) = q^(-1/2)`
(`q ≥ 1`), and `Nm (f * g) ≤ Nm f * Nm g` (Dirichlet product; the weight is completely multiplicative), hence the
same for finite products and powers. All sums are finite; no infinite rearrangement is used.
-/

open Finset

namespace S5cPf1356

/-- The weight `ρ(m) = m^(-1/2)` (real power). -/
noncomputable def rho (m : ℕ) : ℝ := (m : ℝ) ^ (-(1 / 2 : ℝ))

/-- The weighted l1 norm `∑' m, ‖f m‖ ρ(m)`. -/
noncomputable def Nm (f : ArithmeticFunction ℂ) : ℝ := ∑' m : ℕ, ‖f m‖ * rho m

/-- Support bound: `f n = 0` for `n > B`. -/
def Bd (f : ArithmeticFunction ℂ) (B : ℕ) : Prop := ∀ n : ℕ, B < n → f n = 0

theorem rho_nonneg (m : ℕ) : 0 ≤ rho m := Real.rpow_nonneg (Nat.cast_nonneg m) _

theorem rho_mul (a b : ℕ) : rho (a * b) = rho a * rho b := by
  unfold rho
  push_cast
  exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)

theorem rho_one : rho 1 = 1 := by simp [rho]

theorem rho_le_one {m : ℕ} (hm : 1 ≤ m) : rho m ≤ 1 := by
  unfold rho
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by norm_num)

theorem bd_mono {f : ArithmeticFunction ℂ} {B B' : ℕ} (hf : Bd f B) (h : B ≤ B') : Bd f B' :=
  fun n hn => hf n (by omega)

theorem nm_eq {f : ArithmeticFunction ℂ} {B : ℕ} (hf : Bd f B) :
    Nm f = ∑ m ∈ range (B + 1), ‖f m‖ * rho m := by
  unfold Nm
  apply tsum_eq_sum
  intro m hm
  rw [mem_range, not_lt] at hm
  rw [hf m (by omega), norm_zero, zero_mul]

theorem summable_of_bd {f : ArithmeticFunction ℂ} {B : ℕ} (hf : Bd f B) :
    Summable (fun m : ℕ => ‖f m‖ * rho m) := by
  apply summable_of_ne_finset_zero (s := range (B + 1))
  intro m hm
  rw [mem_range, not_lt] at hm
  rw [hf m (by omega), norm_zero, zero_mul]

theorem nm_nonneg (f : ArithmeticFunction ℂ) : 0 ≤ Nm f :=
  tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (rho_nonneg m)

theorem bd_mul {f g : ArithmeticFunction ℂ} {B D : ℕ} (hf : Bd f B) (hg : Bd g D) :
    Bd (f * g) (B * D) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  obtain ⟨hx1, _⟩ := hx
  by_cases h1 : B < x.1
  · rw [hf _ h1, zero_mul]
  · by_cases h2 : D < x.2
    · rw [hg _ h2, mul_zero]
    · exfalso
      have : x.1 * x.2 ≤ B * D := Nat.mul_le_mul (not_lt.mp h1) (not_lt.mp h2)
      omega

theorem nm_zero : Nm (0 : ArithmeticFunction ℂ) = 0 := by
  unfold Nm
  simp

theorem nm_one : Nm (1 : ArithmeticFunction ℂ) = 1 := by
  have h1 : Bd (1 : ArithmeticFunction ℂ) 1 := fun n hn => ArithmeticFunction.one_apply_ne (by omega)
  rw [nm_eq h1]
  simp [Finset.sum_range_succ, rho_one]

theorem nm_cst_mul (c : ℂ) (f : ArithmeticFunction ℂ) : Nm (DkPlan.cst c * f) = ‖c‖ * Nm f := by
  unfold Nm
  rw [← tsum_mul_left]
  congr 1
  funext m
  rw [S5aPf1345.cst_mul_apply, norm_mul, mul_assoc]

theorem nm_cst (c : ℂ) : Nm (DkPlan.cst c) = ‖c‖ := by
  rw [← mul_one (DkPlan.cst c), nm_cst_mul, nm_one, mul_one]

theorem nm_ind {q : ℕ} (hq : 1 ≤ q) : Nm (DkPlan.ind q) = rho q := by
  unfold Nm
  rw [tsum_eq_single q]
  · have hq0 : q ≠ 0 := by omega
    simp [LSerU1346.ind_apply, hq0]
  · intro m hm
    simp [LSerU1346.ind_apply, hm]

theorem nm_neg (f : ArithmeticFunction ℂ) : Nm (-f) = Nm f := by
  unfold Nm
  congr 1
  funext m
  rw [ArithmeticFunction.neg_apply, norm_neg]

theorem nm_add {f g : ArithmeticFunction ℂ} (hf : LSerU1346.FinSupp f) (hg : LSerU1346.FinSupp g) :
    Nm (f + g) ≤ Nm f + Nm g := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨D, hD⟩ := hg
  have hB' : Bd f (max B D) := bd_mono hB (le_max_left _ _)
  have hD' : Bd g (max B D) := bd_mono hD (le_max_right _ _)
  have hS : Bd (f + g) (max B D) := fun n hn => by
    rw [ArithmeticFunction.add_apply, hB' n hn, hD' n hn, add_zero]
  rw [nm_eq hS, nm_eq hB', nm_eq hD', ← sum_add_distrib]
  apply sum_le_sum
  intro m _
  rw [ArithmeticFunction.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (rho_nonneg m)

theorem nm_sub {f g : ArithmeticFunction ℂ} (hf : LSerU1346.FinSupp f) (hg : LSerU1346.FinSupp g) :
    Nm (f - g) ≤ Nm f + Nm g := by
  rw [sub_eq_add_neg, ← nm_neg g]
  exact nm_add hf (LSerU1346.finSupp_neg hg)

/-- Pointwise bound for a Dirichlet product: only the pairs inside the two support boxes contribute. -/
theorem norm_mul_apply_le {f g : ArithmeticFunction ℂ} {B D : ℕ} (hf : Bd f B) (hg : Bd g D) (n : ℕ) :
    ‖(f * g) n‖ ≤ ∑ x ∈ (range (B + 1) ×ˢ range (D + 1)).filter (fun x : ℕ × ℕ => x.1 * x.2 = n),
      ‖f x.1‖ * ‖g x.2‖ := by
  rw [ArithmeticFunction.mul_apply]
  calc ‖∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2‖
      ≤ ∑ x ∈ n.divisorsAntidiagonal, ‖f x.1 * g x.2‖ := norm_sum_le _ _
    _ = ∑ x ∈ n.divisorsAntidiagonal, ‖f x.1‖ * ‖g x.2‖ := by
        apply sum_congr rfl
        intro x _
        rw [norm_mul]
    _ = ∑ x ∈ n.divisorsAntidiagonal.filter (fun x : ℕ × ℕ => x ∈ range (B + 1) ×ˢ range (D + 1)),
          ‖f x.1‖ * ‖g x.2‖ := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hne
        rw [mem_product, mem_range, mem_range]
        constructor
        · by_contra hc
          rw [hf x.1 (by omega), norm_zero, zero_mul] at hne
          exact hne rfl
        · by_contra hc
          rw [hg x.2 (by omega), norm_zero, mul_zero] at hne
          exact hne rfl
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          rw [mem_filter, Nat.mem_divisorsAntidiagonal] at hx
          rw [mem_filter]
          exact ⟨hx.2, hx.1.1⟩
        · intro x _ _
          exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Submultiplicativity of the weighted norm under the Dirichlet product, for finitely supported factors. -/
theorem nm_mul {f g : ArithmeticFunction ℂ} (hf : LSerU1346.FinSupp f) (hg : LSerU1346.FinSupp g) :
    Nm (f * g) ≤ Nm f * Nm g := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨D, hD⟩ := hg
  have hB' : Bd f B := hB
  have hD' : Bd g D := hD
  have hfg : Bd (f * g) (B * D) := bd_mul hB' hD'
  rw [nm_eq hfg, nm_eq hB', nm_eq hD', Finset.sum_mul_sum]
  calc ∑ n ∈ range (B * D + 1), ‖(f * g) n‖ * rho n
      ≤ ∑ n ∈ range (B * D + 1),
          ∑ x ∈ (range (B + 1) ×ˢ range (D + 1)).filter (fun x : ℕ × ℕ => x.1 * x.2 = n),
            ‖f x.1‖ * ‖g x.2‖ * rho n := by
        apply sum_le_sum
        intro n _
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (norm_mul_apply_le hB' hD' n) (rho_nonneg n)
    _ = ∑ n ∈ range (B * D + 1),
          ∑ x ∈ (range (B + 1) ×ˢ range (D + 1)).filter (fun x : ℕ × ℕ => x.1 * x.2 = n),
            ‖f x.1‖ * ‖g x.2‖ * rho (x.1 * x.2) := by
        apply sum_congr rfl
        intro n _
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
    _ = ∑ x ∈ range (B + 1) ×ˢ range (D + 1), ‖f x.1‖ * ‖g x.2‖ * rho (x.1 * x.2) := by
        apply Finset.sum_fiberwise_of_maps_to
        intro x hx
        rw [mem_product, mem_range, mem_range] at hx
        rw [mem_range]
        have : x.1 * x.2 ≤ B * D := Nat.mul_le_mul (by omega) (by omega)
        omega
    _ = ∑ i ∈ range (B + 1), ∑ j ∈ range (D + 1), ‖f i‖ * rho i * (‖g j‖ * rho j) := by
        rw [Finset.sum_product]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rw [rho_mul]
        ring

theorem nm_pow {f : ArithmeticFunction ℂ} (hf : LSerU1346.FinSupp f) (i : ℕ) :
    Nm (f ^ i) ≤ Nm f ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, nm_one]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    calc Nm (f ^ i * f) ≤ Nm (f ^ i) * Nm f := nm_mul (LSerU1346.finSupp_pow hf i) hf
      _ ≤ Nm f ^ i * Nm f := mul_le_mul_of_nonneg_right ih (nm_nonneg f)

theorem finSupp_zero : LSerU1346.FinSupp (0 : ArithmeticFunction ℂ) :=
  ⟨0, fun _ _ => rfl⟩

theorem finSupp_sum (t : Finset ℕ) (F : ℕ → ArithmeticFunction ℂ)
    (hF : ∀ i ∈ t, LSerU1346.FinSupp (F i)) : LSerU1346.FinSupp (∑ i ∈ t, F i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact finSupp_zero
  | insert a t ha ih =>
    rw [sum_insert ha]
    exact LSerU1346.finSupp_add (hF a (mem_insert_self a t))
      (ih fun i hi => hF i (mem_insert_of_mem hi))

theorem nm_sum (t : Finset ℕ) (F : ℕ → ArithmeticFunction ℂ)
    (hF : ∀ i ∈ t, LSerU1346.FinSupp (F i)) : Nm (∑ i ∈ t, F i) ≤ ∑ i ∈ t, Nm (F i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, nm_zero]
  | insert a t ha ih =>
    have hFa := hF a (mem_insert_self a t)
    have hFt : ∀ i ∈ t, LSerU1346.FinSupp (F i) := fun i hi => hF i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha]
    calc Nm (F a + ∑ i ∈ t, F i) ≤ Nm (F a) + Nm (∑ i ∈ t, F i) :=
          nm_add hFa (finSupp_sum t F hFt)
      _ ≤ Nm (F a) + ∑ i ∈ t, Nm (F i) := by linarith [ih hFt]

theorem nm_prod (t : Finset ℕ) (F : ℕ → ArithmeticFunction ℂ)
    (hF : ∀ i ∈ t, LSerU1346.FinSupp (F i)) : Nm (∏ i ∈ t, F i) ≤ ∏ i ∈ t, Nm (F i) := by
  induction t using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, nm_one]
  | insert a t ha ih =>
    have hFa := hF a (mem_insert_self a t)
    have hFt : ∀ i ∈ t, LSerU1346.FinSupp (F i) := fun i hi => hF i (mem_insert_of_mem hi)
    rw [prod_insert ha, prod_insert ha]
    calc Nm (F a * ∏ i ∈ t, F i) ≤ Nm (F a) * Nm (∏ i ∈ t, F i) :=
          nm_mul hFa (LSerU1346.finSupp_prod t F hFt)
      _ ≤ Nm (F a) * ∏ i ∈ t, Nm (F i) := mul_le_mul_of_nonneg_left (ih hFt) (nm_nonneg _)

end S5cPf1356
