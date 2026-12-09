import S5aCore1345

set_option backward.isDefEq.respectTransparency false
open Finset ArithmeticFunction
namespace S5aPf1345

 theorem prime_coverage (h : ℤ) (w : ℝ) (hh : h ≠ 0)
    (hw : ((|h| : ℤ) : ℝ) < w) {p : ℕ} (hp : p.Prime) (hph : (p : ℤ) ∣ h) :
    p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime := by
  have habs : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
  have hpabs : p ≤ h.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero habs) (Int.natCast_dvd.mp hph)
  have hreal : (p : ℝ) < w := by
    have he : (h.natAbs : ℝ) = ((|h| : ℤ) : ℝ) := by
      rw [← Int.natCast_natAbs h, Int.cast_natCast]
    rw [← he] at hw
    exact lt_of_le_of_lt (by exact_mod_cast hpabs) hw
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hreal.le⟩, hp⟩

 theorem mask_equiv (h : ℤ) (w : ℝ) (hh : h ≠ 0)
    (hw : ((|h| : ℤ) : ℝ) < w) (n : ℕ) :
    (∀ q ∈ ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter (fun q : ℕ => (q : ℤ) ∣ h),
      n.Coprime q) ↔ n.Coprime h.natAbs := by
  constructor
  · intro hm
    apply Nat.coprime_of_dvd'
    intro q hq hqn hqh
    have hqi : (q : ℤ) ∣ h := Int.natCast_dvd.mpr hqh
    have hnq := hm q (mem_filter.mpr ⟨prime_coverage h w hh hw hq hqi, hqi⟩)
    exact ((hq.coprime_iff_not_dvd.mp hnq.symm) hqn).elim
  · intro hn q hq
    have hqh : q ∣ h.natAbs := Int.natCast_dvd.mp (mem_filter.mp hq).2
    exact hn.of_dvd_right hqh

 theorem local_product (h : ℤ) (w : ℝ) (hh : h ≠ 0)
    (hw : ((|h| : ℤ) : ℝ) < w) (n : ℕ) :
    (∏ q ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, localValue h q n) =
      (if n.Coprime h.natAbs then 1 else 0) *
        ∏ q ∈ (DkPlan.PP w h).filter (fun q : ℕ => ¬q ∣ n),
          (1 - 1 / ((q : ℝ) - 1)) := by
  let S := (Icc 1 ⌊w⌋₊).filter Nat.Prime
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q : ℕ => (q : ℤ) ∣ h)]
  have hleft : (∏ q ∈ S.filter (fun q : ℕ => (q : ℤ) ∣ h), localValue h q n) =
      if n.Coprime h.natAbs then 1 else 0 := by
    calc
      _ = ∏ q ∈ S.filter (fun q : ℕ => (q : ℤ) ∣ h),
          (if n.Coprime q then (1 : ℝ) else 0) := by
        apply Finset.prod_congr rfl
        intro q hq
        simp only [localValue, ite_eq_left (mem_filter.mp hq).2]
      _ = _ := by rw [Finset.prod_boole]; congr 1; exact propext (mask_equiv h w hh hw n)
  rw [hleft]
  congr 1
  change (∏ q ∈ DkPlan.PP w h, localValue h q n) = _
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro q hq
  have hqh : ¬(q : ℤ) ∣ h := (mem_filter.mp hq).2
  have hprime : q.Prime := (mem_filter.mp (mem_filter.mp hq).1).2
  have hc : n.Coprime q ↔ ¬ q ∣ n := Nat.coprime_comm.trans hprime.coprime_iff_not_dvd
  by_cases hqn : q ∣ n <;> simp [localValue, hqh, hc, hqn]

 theorem product_eq_vw (h : ℤ) (w : ℝ) (hh : h ≠ 0)
    (hw : ((|h| : ℤ) : ℝ) < w) (n : ℕ) :
    (∏ q ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime,
      ((q : ℂ) / ((q : ℂ) - 1) * (localValue h q n : ℂ))) =
      (DkPlan.vw h w n : ℂ) := by
  rw [Finset.prod_mul_distrib]
  have hc : (∏ q ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (q : ℂ) / ((q : ℂ) - 1)) =
      (DkModel.cZ w : ℂ) := by
    simp only [DkModel.cZ, Complex.ofReal_prod, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
  rw [hc, ← Complex.ofReal_prod, local_product h w hh hw n]
  simp only [DkPlan.vw, Complex.ofReal_mul, mul_assoc]

 theorem main : DkPlan.S5a := by
  intro k h w n hh hw hn
  have hS : ∀ q ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, q.Prime :=
    fun q hq => (mem_filter.mp hq).2
  have hid := product_identity ((Icc 1 ⌊w⌋₊).filter Nat.Prime) hS k h n
  rw [product_eq_vw h w hh hw n] at hid
  convert hid using 1
  rw [ArithmeticFunction.mul_apply]
  have hs := Nat.sum_divisorsAntidiagonal
    (fun a b => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ)^k) a * DkPlan.Uw k h w b)
    (n := n)
  simpa only [dk_pow, DkPlan.Uw] using hs.symm

end S5aPf1345
