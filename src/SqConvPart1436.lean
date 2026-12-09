import SqConvCut1436

noncomputable section
open Finset ArithmeticFunction Classical
namespace SqConv1436

open Classical in
def part (P : ℕ → Prop) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter P, p ^ n.factorization p

theorem part_pos (P : ℕ → Prop) (n : ℕ) : 0 < part P n := by
  classical
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem part_mul (P : ℕ → Prop) {n : ℕ} (hn : n ≠ 0) :
    part P n * part (fun p => ¬ P p) n = n := by
  classical
  rw [part, part, prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem part_dvd (P : ℕ → Prop) {n : ℕ} (hn : n ≠ 0) : part P n ∣ n :=
  ⟨part (fun p => ¬ P p) n, (part_mul P hn).symm⟩

theorem part_div (P : ℕ → Prop) {n : ℕ} (hn : n ≠ 0) :
    n / part P n = part (fun p => ¬ P p) n := by
  exact Nat.div_eq_of_eq_mul_right (part_pos P n) (part_mul P hn).symm

theorem part_factorization (P : ℕ → Prop) (n p : ℕ) :
    (part P n).factorization p = if P p then n.factorization p else 0 := by
  classical
  rw [part, Nat.factorization_prod_apply]
  · by_cases hp : p ∈ n.primeFactors.filter P
    · rw [sum_eq_single p]
      · rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).factorization_pow]
        simp [(mem_filter.mp hp).2]
      · intro q hq hqp
        rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).factorization_pow]
        simp [Finsupp.single_apply, hqp]
      · exact fun hn => (hn hp).elim
    · have hz : (if P p then n.factorization p else 0) = 0 := by
        by_cases hP : P p
        · have hpn : p ∉ n.primeFactors := fun h => hp (mem_filter.mpr ⟨h, hP⟩)
          have hz : n.factorization p = 0 := by
            simpa [← Nat.support_factorization] using hpn
          simp [hP, hz]
        · simp [hP]
      rw [hz]
      apply sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).factorization_pow]
      simp [Finsupp.single_apply, hqp]
  · intro q hq
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).ne_zero

theorem smooth_part (P : ℕ → Prop) (n : ℕ) : Smooth P (part P n) := by
  classical
  intro p hp
  by_contra hP
  have hpos : (part P n).factorization p ≠ 0 := by
    simpa [← Nat.support_factorization] using hp
  exact hpos (by simp [part_factorization, hP])

theorem part_primeFactors (P : ℕ → Prop) (n : ℕ) :
    (part P n).primeFactors = n.primeFactors.filter P := by
  ext p
  simp only [mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff,
    part_factorization]
  by_cases hp : P p <;> simp [hp]

theorem unique_part {P : ℕ → Prop} {a b n : ℕ} (hn : n ≠ 0) (hab : a * b = n)
    (ha : Smooth P a) (hb : Smooth (fun p => ¬ P p) b) : a = part P n := by
  classical
  have ha0 : a ≠ 0 := by intro h; simp [h] at hab; exact hn hab.symm
  have hb0 : b ≠ 0 := by intro h; simp [h] at hab; exact hn hab.symm
  apply Nat.eq_of_factorization_eq ha0 (part_pos P n).ne'
  intro p
  rw [part_factorization]
  by_cases hP : P p
  · have hbf : b.factorization p = 0 := by
      by_contra h
      have hp : p ∈ b.primeFactors := by simpa [← Nat.support_factorization] using h
      exact hb p hp hP
    simp only [hP, ite_true]
    rw [← hab, Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hbf, add_zero]
  · have haf : a.factorization p = 0 := by
      by_contra h
      have hp : p ∈ a.primeFactors := by simpa [← Nat.support_factorization] using h
      exact hP (ha p hp)
    simp [hP, haf]

theorem part_coprime (P : ℕ → Prop) (n : ℕ) :
    Nat.Coprime (part P n) (part (fun p => ¬ P p) n) := by
  apply Nat.coprime_of_dvd' (fun p hp ha hb => ?_)
  have hpa : p ∈ (part P n).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, ha, (part_pos _ _).ne'⟩
  have hpb : p ∈ (part (fun p => ¬ P p) n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hb, (part_pos _ _).ne'⟩
  exact (smooth_part _ _ p hpb (smooth_part _ _ p hpa)).elim

theorem split_convolution (P : ℕ → Prop) (a b : ArithmeticFunction ℂ) {n : ℕ} (hn : n ≠ 0) :
    (cut P a * cut (fun p => ¬ P p) b) n = a (part P n) * b (part (fun p => ¬ P p) n) := by
  classical
  rw [conv_apply, sum_eq_single (part P n)]
  · rw [cut_apply, cut_apply, part_div P hn]
    simp only [smooth_part, ite_true]
  · intro d hd hdP
    have hdn := Nat.dvd_of_mem_divisors hd
    rw [cut_apply, cut_apply]
    by_cases hs : Smooth P d
    · have ht : ¬ Smooth (fun p => ¬ P p) (n / d) := by
        intro ht
        exact hdP (unique_part hn (Nat.mul_div_cancel' hdn) hs ht)
      simp [hs, ht]
    · simp [hs]
  · intro hp
    exact (hp (Nat.mem_divisors.mpr ⟨part_dvd P hn, hn⟩)).elim

end SqConv1436
