import DkPlan
import S5aScalar1345

set_option backward.isDefEq.respectTransparency false

open Finset ArithmeticFunction
namespace S5aPf1345

noncomputable def cut (a : ℕ) : ArithmeticFunction ℂ →+* ArithmeticFunction ℂ where
  toFun f := ⟨fun n => if n.Coprime a then f n else 0, by simp⟩
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    by_cases hn : n = 1
    · subst n; simp
    · simp [ArithmeticFunction.one_apply, hn]
  map_add' f g := by
    ext n
    change (if n.Coprime a then (f + g) n else 0) =
      (if n.Coprime a then f n else 0) + (if n.Coprime a then g n else 0)
    split_ifs <;> simp [ArithmeticFunction.add_apply]
  map_mul' f g := by
    ext n
    change (if n.Coprime a then (f * g) n else 0) = _
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    trans ∑ x ∈ n.divisorsAntidiagonal, if n.Coprime a then f x.1 * g x.2 else 0
    · split_ifs <;> simp_all
    apply Finset.sum_congr rfl
    intro x hx
    have he : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    change (if n.Coprime a then f x.1 * g x.2 else 0) =
      (if x.1.Coprime a then f x.1 else 0) *
      (if x.2.Coprime a then g x.2 else 0)
    simp only [← he, Nat.coprime_mul_iff_left]
    split_ifs <;> simp_all

@[simp] theorem cut_apply (a n : ℕ) (f : ArithmeticFunction ℂ) :
    cut a f n = if n.Coprime a then f n else 0 := rfl

 theorem cst_eq (c : ℂ) : DkPlan.cst c = c • (1 : ArithmeticFunction ℂ) := by
  ext n
  simp [DkPlan.cst, ArithmeticFunction.smul_map, ArithmeticFunction.one_apply]

@[simp] theorem cst_mul_apply (c : ℂ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    (DkPlan.cst c * f) n = c * f n := by
  rw [cst_eq, smul_mul_assoc, one_mul, ArithmeticFunction.smul_map, smul_eq_mul]

@[simp] theorem cut_cst (a : ℕ) (c : ℂ) : cut a (DkPlan.cst c) = DkPlan.cst c := by
  ext n
  rw [cut_apply]
  by_cases hn : n = 1
  · subst n; simp [DkPlan.cst]
  · simp [DkPlan.cst, hn]

 theorem cut_ind {p q : ℕ} (hpq : p.Coprime q) :
    cut q (DkPlan.ind p) = DkPlan.ind p := by
  ext n
  rw [cut_apply]
  by_cases hn : n = p
  · subst n; simp [DkPlan.ind, hpq]
  · simp [DkPlan.ind, hn]

 theorem zeta_mul_ind (q n : ℕ) (hq : q ≠ 0) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * DkPlan.ind q) n =
      if q ∣ n ∧ n ≠ 0 then 1 else 0 := by
  rw [mul_comm, ArithmeticFunction.coe_mul_zeta_apply]
  by_cases hn : n = 0
  · subst n; simp
  · by_cases hqn : q ∣ n
    · rw [ite_eq_left ⟨hqn, hn⟩]
      rw [Finset.sum_eq_single q]
      · simp [DkPlan.ind, hq]
      · intro b hb hbq; simp [DkPlan.ind, hbq]
      · intro h; exact (h (Nat.mem_divisors.mpr ⟨hqn, hn⟩)).elim
    · rw [ite_eq_right (by simp [hqn])]
      apply Finset.sum_eq_zero
      intro b hb
      have hbq : b ≠ q := by
        intro he; subst b; exact hqn (Nat.mem_divisors.mp hb).1
      simp [DkPlan.ind, hbq]

 theorem cut_zeta {q : ℕ} (hq : q.Prime) :
    cut q (ArithmeticFunction.zeta : ArithmeticFunction ℂ) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * (1 - DkPlan.ind q) := by
  ext n
  rw [mul_sub, mul_one]
  change cut q _ n = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n - _
  rw [zeta_mul_ind q n hq.ne_zero]
  by_cases hn : n = 0
  · subst n; simp
  · rw [cut_apply]
    have hc : n.Coprime q ↔ ¬q ∣ n := Nat.coprime_comm.trans hq.coprime_iff_not_dvd
    by_cases hqn : q ∣ n <;>
      simp [hc, hn, hqn, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn]

 theorem cut_Ufac {p q : ℕ} (hpq : p.Coprime q) (k : ℕ) (h : ℤ) :
    cut q (DkPlan.Ufac k h p) = DkPlan.Ufac k h p := by
  simp only [DkPlan.Ufac]
  split_ifs <;> simp [map_mul, map_sub, map_pow, cut_ind hpq]

 theorem dk_pow (k n : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ k) n = Titch.dk k n := by
  have hc (j : ℕ) :
      (((ArithmeticFunction.zeta ^ j : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) =
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ArithmeticFunction.natCoe_mul, ih, pow_succ]
  rw [← hc k]
  rfl

@[simp] theorem sub_apply (f g : ArithmeticFunction ℂ) (n : ℕ) :
    (f - g) n = f n - g n := rfl

noncomputable def localValue (h : ℤ) (q n : ℕ) : ℝ :=
  if (q : ℤ) ∣ h then (if n.Coprime q then 1 else 0)
  else 1 - (1 / ((q : ℝ) - 1)) * (if n.Coprime q then 1 else 0)

 theorem cut_product (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) (k : ℕ) (h : ℤ) :
    cut q (∏ p ∈ S, DkPlan.Ufac k h p) = ∏ p ∈ S, DkPlan.Ufac k h p := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  apply cut_Ufac
  exact (Nat.coprime_primes (hS p hp) hq).mpr (by intro he; subst p; exact hqS hp)

 theorem factor_step (k : ℕ) (h : ℤ) (q : ℕ) (hq : q.Prime)
    (P : ArithmeticFunction ℂ) (hP : cut q P = P) (n : ℕ) :
    (((ArithmeticFunction.zeta : ArithmeticFunction ℂ)^k * P) * DkPlan.Ufac k h q) n =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℂ)^k * P) n *
        ((q : ℂ) / ((q : ℂ) - 1) * (localValue h q n : ℂ)) := by
  let B := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)^k * P
  have hc : cut q B = B * (1 - DkPlan.ind q)^k := by
    dsimp [B]
    rw [map_mul, map_pow, cut_zeta hq, mul_pow, hP]
    exact mul_right_comm _ _ _
  change (B * DkPlan.Ufac k h q) n = B n * _
  unfold DkPlan.Ufac
  split_ifs with hqh
  · rw [mul_left_comm, ← hc, cst_mul_apply, cut_apply]
    by_cases hnq : n.Coprime q
    · simp only [localValue, ite_eq_left hqh, ite_eq_left hnq, Complex.ofReal_one, mul_one]
      exact mul_comm _ _
    · simp only [localValue, ite_eq_left hqh, ite_eq_right hnq, Complex.ofReal_zero,
        mul_zero, zero_mul]
  · rw [mul_left_comm, mul_sub, mul_one,
      mul_left_comm B (DkPlan.cst (1 / ((q : ℂ) - 1))), ← hc,
      cst_mul_apply, sub_apply, cst_mul_apply, cut_apply]
    by_cases hnq : n.Coprime q
    · simp only [localValue, ite_eq_right hqh, ite_eq_left hnq, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one, mul_one]
      exact scalar_sub _ _ _
    · simp only [localValue, ite_eq_right hqh, ite_eq_right hnq, mul_zero, sub_zero,
        Complex.ofReal_one, mul_one]
      exact mul_comm _ _

 theorem product_identity (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (k : ℕ) (h : ℤ) (n : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ)^k * ∏ q ∈ S, DkPlan.Ufac k h q) n =
      Titch.dk k n * ∏ q ∈ S,
        ((q : ℂ) / ((q : ℂ) - 1) * (localValue h q n : ℂ)) := by
  induction S using Finset.induction_on with
  | empty => simp [dk_pow]
  | @insert q S hqS ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self _ _)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqS, Finset.prod_insert hqS]
    rw [← mul_assoc, mul_right_comm _ (DkPlan.Ufac k h q)]
    rw [factor_step k h q hq _ (cut_product S hS' hq hqS k h), ih hS']
    ac_rfl

end S5aPf1345
