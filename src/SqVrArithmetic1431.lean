import SqVrExact1431

noncomputable section
open Classical Finset ArithmeticFunction
namespace SqVrArithmetic1431

lemma pfr_dvd {ν : ℤ} {w : ℝ} {r e : ℕ} (hd : r ∣ e)
    (he : Cof2Plan.Pfr 1 ν w e) : Cof2Plan.Pfr 1 ν w r := by
  refine ⟨he.1.squarefree_of_dvd hd, he.2.1.of_dvd_left hd, ?_⟩
  intro p hp
  exact he.2.2 p (Nat.primeFactors_mono hd he.1.ne_zero hp)

lemma vr_ineligible (y : ℝ) (ν : ℤ) (w : ℝ) (r N : ℕ)
    (hr : ¬ (Cof2Plan.Pfr 1 ν w r ∧ Nat.Coprime r N)) :
    TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊
      (fun e => ((Cof2Plan.Wmod y 1 ν w e : ℝ) : ℂ)) r N = 0 := by
  unfold TypeI.Vr
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨_, hre, heN⟩ := Finset.mem_filter.mp he
  have hbad : ¬ Cof2Plan.Pfr 1 ν w e := fun h => hr ⟨pfr_dvd hre h, heN.of_dvd_left hre⟩
  simp [Cof2Plan.Wmod, Cof2Plan.muE, hbad]

lemma vr_real (y : ℝ) (hy : 1 ≤ y) (ν : ℤ) (w : ℝ) (r N : ℕ) :
    TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊
      (fun e => ((Cof2Plan.Wmod y 1 ν w e : ℝ) : ℂ)) r N =
    ((Rough.cZ w * ∑ e ∈ (Icc 1 ⌊y ^ (1 / 100 : ℝ)⌋₊).filter
      (fun e => Cof2Plan.Pfr 1 ν w e ∧ r ∣ e ∧ Nat.Coprime e N),
        Cof2Plan.mu e / (e.totient : ℝ) : ℝ) : ℂ) := by
  have hcut : ⌊y ^ (1 / 100 : ℝ)⌋₊ ≤ ⌊y ^ (9 / 20 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hy (by norm_num))
  have hterm : ∀ e : ℕ, (((Cof2Plan.Wmod y 1 ν w e : ℝ) : ℂ) /
      ((e.totient : ℝ) : ℂ)) =
      if Cof2Plan.Pfr 1 ν w e ∧ (e : ℝ) ≤ y ^ (1 / 100 : ℝ) then
        ((Rough.cZ w * (Cof2Plan.mu e / (e.totient : ℝ)) : ℝ) : ℂ) else 0 := by
    intro e
    simp only [Cof2Plan.Wmod, Cof2Plan.muE]
    split_ifs <;> push_cast <;> ring
  unfold TypeI.Vr
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hs : ((Icc 1 ⌊y ^ (9 / 20 : ℝ)⌋₊).filter
      (fun e => r ∣ e ∧ Nat.Coprime e N)).filter
      (fun e => Cof2Plan.Pfr 1 ν w e ∧ (e : ℝ) ≤ y ^ (1 / 100 : ℝ)) =
      (Icc 1 ⌊y ^ (1 / 100 : ℝ)⌋₊).filter
      (fun e => Cof2Plan.Pfr 1 ν w e ∧ r ∣ e ∧ Nat.Coprime e N) := by
    ext e
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨he1, _⟩, hr, hN⟩, hp, he⟩
      exact ⟨⟨he1, Nat.le_floor he⟩, hp, hr, hN⟩
    · rintro ⟨⟨he1, he⟩, hp, hr, hN⟩
      exact ⟨⟨⟨he1, he.trans hcut⟩, hr, hN⟩, hp,
        (Nat.le_floor_iff' (by omega)).mp he⟩
  rw [hs, Finset.mul_sum]
  simp only [Complex.ofReal_sum]

def muf : ArithmeticFunction ℝ := ⟨fun n => Cof2Plan.mu n / (n.totient : ℝ), by simp [Cof2Plan.mu]⟩

lemma mu_mul {a b : ℕ} (h : Nat.Coprime a b) :
    Cof2Plan.mu (a*b) = Cof2Plan.mu a * Cof2Plan.mu b := by
  unfold Cof2Plan.mu
  rw [isMultiplicative_moebius.2 h, Int.cast_mul]

lemma muf_mult : muf.IsMultiplicative := by
  constructor
  · norm_num [muf, Cof2Plan.mu]
  · intro a b h
    change Cof2Plan.mu (a*b) / ((a*b).totient : ℝ) =
      (Cof2Plan.mu a / (a.totient : ℝ)) * (Cof2Plan.mu b / (b.totient : ℝ))
    rw [mu_mul h, Nat.totient_mul h, Nat.cast_mul]
    ring

lemma euler_mu {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, Cof2Plan.mu d / (d.totient : ℝ) =
      ∏ p ∈ n.primeFactors, (1 - 1 / ((p : ℝ) - 1)) := by
  change ∑ d ∈ n.divisors, muf d = _
  rw [← muf_mult.prodPrimeFactors_one_add_of_squarefree hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hp := Nat.prime_of_mem_primeFactors hp
  simp [muf, Cof2Plan.mu, moebius_apply_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le, sub_eq_add_neg, neg_div]

def powf (σ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)^σ / (n.totient : ℝ), by simp⟩

lemma powf_mult (σ : ℝ) : (powf σ).IsMultiplicative := by
  constructor
  · norm_num [powf]
  · intro a b h
    change ((a*b : ℕ) : ℝ)^σ / ((a*b).totient : ℝ) =
      ((a : ℝ)^σ / (a.totient : ℝ)) * ((b : ℝ)^σ / (b.totient : ℝ))
    rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    ring

lemma euler_pow {n : ℕ} (hn : Squarefree n) (σ : ℝ) :
    ∑ d ∈ n.divisors, (d : ℝ)^σ / (d.totient : ℝ) =
      ∏ p ∈ n.primeFactors, (1 + (p : ℝ)^σ / ((p : ℝ) - 1)) := by
  change ∑ d ∈ n.divisors, powf σ d = _
  rw [← (powf_mult σ).prodPrimeFactors_one_add_of_squarefree hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hp := Nat.prime_of_mem_primeFactors hp
  simp [powf, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]

end SqVrArithmetic1431
