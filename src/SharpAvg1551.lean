import SharpDefs

namespace SharpAvg1551
open Finset

/-- A real sign at every natural index; only prime indices are used. -/
def Signs (s : ℕ → ℝ) : Prop := ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1

/-- Completely multiplicative on positive inputs; the empty product gives value 1 at 0. -/
noncomputable def signFun (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  n.factorization.prod (fun p k => s p ^ k)

@[simp] theorem signFun_zero (s : ℕ → ℝ) : signFun s 0 = 1 := by
  simp [signFun]

@[simp] theorem signFun_one (s : ℕ → ℝ) : signFun s 1 = 1 := by
  simp [signFun]

theorem signFun_prime (s : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : signFun s p = s p := by
  simp [signFun, hp.factorization]

theorem signFun_mul (s : ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    signFun s (m * n) = signFun s m * signFun s n := by
  simp only [signFun, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem signFun_mul_coprime (s : ℕ → ℝ) {m n : ℕ} (h : m.Coprime n) :
    signFun s (m * n) = signFun s m * signFun s n := by
  simp only [signFun, Nat.factorization_mul_of_coprime h]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem signFun_sq (s : ℕ → ℝ) (hs : Signs s) (n : ℕ) : (signFun s n) ^ 2 = 1 := by
  rw [signFun, Finsupp.prod, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro p hp
  have hprime : p.Prime := (Nat.mem_primeFactors.mp (by simpa using hp)).1
  rcases hs p hprime with h | h
  · simp [h]
  · rw [h, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num

theorem signFun_sign (s : ℕ → ℝ) (hs : Signs s) (n : ℕ) :
    signFun s n = 1 ∨ signFun s n = -1 := by
  have h := signFun_sq s hs n
  have hmul : (signFun s n - 1) * (signFun s n + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hmul with h | h
  · left; linarith
  · right; linarith

theorem signFun_square (s : ℕ → ℝ) (hs : Signs s) (m : ℕ) : signFun s (m ^ 2) = 1 := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [pow_two, signFun_mul s hm hm, ← pow_two, signFun_sq s hs]

theorem signFun_SignMult (s : ℕ → ℝ) (hs : Signs s) :
    Sharp.SignMult (fun n => (signFun s n : ℂ)) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro m n h
    simp [signFun_mul_coprime s h]
  · intro n
    rcases signFun_sign s hs n with h | h <;> simp [h]

def eps (S : Finset ℕ) (p : ℕ) : ℝ := if p ∈ S then -1 else 1

theorem eps_signs (S : Finset ℕ) : Signs (eps S) := by
  intro p _
  by_cases hp : p ∈ S <;> simp [eps, hp]

theorem pattern_prod (P S : Finset ℕ) (hS : S ⊆ P) (e : ℕ → ℕ) :
    (∏ p ∈ P, eps S p ^ e p) = ∏ p ∈ S, (-1 : ℝ) ^ e p := by
  calc
    (∏ p ∈ P, eps S p ^ e p) = ∏ p ∈ P, if p ∈ S then (-1 : ℝ) ^ e p else 1 := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ S <;> simp [eps, hp]
    _ = _ := by rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hS]

theorem sum_patterns_product (P : Finset ℕ) (e : ℕ → ℕ) :
    (∑ S ∈ P.powerset, ∏ p ∈ P, eps S p ^ e p) =
      ∏ p ∈ P, (1 + (-1 : ℝ) ^ e p) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S hS
  exact pattern_prod P S (Finset.mem_powerset.mp hS) e

theorem sum_patterns (P : Finset ℕ) (e : ℕ → ℕ) :
    (∑ S ∈ P.powerset, ∏ p ∈ P, eps S p ^ e p) =
      if ∀ p ∈ P, Even (e p) then (2 : ℝ) ^ P.card else 0 := by
  classical
  rw [sum_patterns_product]
  split_ifs with h
  · calc
      (∏ p ∈ P, (1 + (-1 : ℝ) ^ e p)) = ∏ _p ∈ P, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [(h p hp).neg_one_pow]
        norm_num
      _ = _ := by simp
  · obtain ⟨p, hp, he⟩ := by simpa only [not_forall, exists_prop] using h
    apply Finset.prod_eq_zero hp
    have ho : Odd (e p) := (Nat.even_or_odd (e p)).resolve_left he
    rw [ho.neg_one_pow]
    norm_num

theorem signFun_eps (S : Finset ℕ) (n : ℕ) :
    signFun (eps S) n = ∏ p ∈ S, (-1 : ℝ) ^ n.factorization p := by
  rw [signFun, Nat.prod_factorization_eq_prod_primeFactors]
  calc
    (∏ p ∈ n.primeFactors, eps S p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, if p ∈ S then (-1 : ℝ) ^ n.factorization p else 1 := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ S <;> simp [eps, hp]
    _ = ∏ p ∈ n.primeFactors ∩ S, (-1 : ℝ) ^ n.factorization p := Finset.prod_ite_mem _ _ _
    _ = _ := by
      apply Finset.prod_subset Finset.inter_subset_right
      intro p hp hpn
      have hnot : p ∉ n.factorization.support := by simpa [hp] using hpn
      rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]

theorem signFun_pointwise_mul (s t : ℕ → ℝ) (n : ℕ) :
    signFun (fun p => s p * t p) n = signFun s n * signFun t n := by
  simp only [signFun, mul_pow, Finsupp.prod_mul]

theorem sum_signFun (P : Finset ℕ) (s : ℕ → ℝ) (n : ℕ) :
    (∑ S ∈ P.powerset, signFun (fun p => eps S p * s p) n) =
      (if ∀ p ∈ P, Even (n.factorization p) then (2 : ℝ) ^ P.card else 0) * signFun s n := by
  simp_rw [signFun_pointwise_mul, signFun_eps]
  rw [← Finset.sum_mul, ← Finset.prod_one_add]
  have h := sum_patterns P n.factorization
  rw [sum_patterns_product] at h
  rw [h]

theorem exists_ge_mean {ι : Type*} (T : Finset ι) (hT : T.Nonempty) (v : ι → ℝ) :
    ∃ t ∈ T, (∑ u ∈ T, v u) / T.card ≤ v t := by
  apply Finset.exists_le_of_sum_le hT
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hc : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_ne_zero
  rw [mul_div_cancel₀ _ hc]

noncomputable def atIntR (f : ℕ → ℝ) (m : ℤ) : ℝ := if 0 < m then f m.toNat else 0

noncomputable def weighted (a f : ℕ → ℝ) (ν : ℤ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n * atIntR f ((n : ℤ) + ν)

noncomputable def weightCram (w : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then Real.log n else 0) - Moduli.Lw w n

theorem atInt_cast (f : ℕ → ℝ) (m : ℤ) :
    Sharp.atInt (fun n => (f n : ℂ)) m = (atIntR f m : ℂ) := by
  by_cases hm : 0 < m <;> simp [Sharp.atInt, atIntR, hm]

theorem weighted_cast (a f : ℕ → ℝ) (ν : ℤ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (a n : ℂ) * Sharp.atInt (fun m => (f m : ℂ)) ((n : ℤ) + ν)) =
      (weighted a f ν x : ℂ) := by
  simp [weighted, atInt_cast]

theorem mobSum_cast (f : ℕ → ℝ) (ν : ℤ) (x : ℝ) :
    Sharp.mobSum (fun n => (f n : ℂ)) ν x =
      (weighted (fun n => (ArithmeticFunction.moebius n : ℝ)) f ν x : ℂ) := by
  simpa [Sharp.mobSum] using weighted_cast (fun n => (ArithmeticFunction.moebius n : ℝ)) f ν x

theorem cramDiff_cast (f : ℕ → ℝ) (w : ℝ) (ν : ℤ) (x : ℝ) :
    Sharp.cramDiff (fun n => (f n : ℂ)) w ν x = (weighted (weightCram w) f ν x : ℂ) := by
  rw [Sharp.cramDiff, ← weighted_cast]
  simp only [weightCram, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Prime <;> simp [hn]

theorem mobSum_as_sum (f : ℕ → ℂ) (ν : ℤ) (x : ℝ) :
    Sharp.mobSum f ν x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℝ) : ℂ) * Sharp.atInt f ((n : ℤ) + ν) := by
  simp [Sharp.mobSum]

theorem cramDiff_as_sum (f : ℕ → ℂ) (w : ℝ) (ν : ℤ) (x : ℝ) :
    Sharp.cramDiff f w ν x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, (weightCram w n : ℂ) * Sharp.atInt f ((n : ℤ) + ν) := by
  simp only [Sharp.cramDiff, weightCram, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Prime <;> simp [hn]

theorem SignMult_eq_cast_re {f : ℕ → ℂ} (hf : Sharp.SignMult f) :
    (fun n => ((f n).re : ℂ)) = f := by
  funext n
  rcases hf.2.2 n with h | h <;> simp [h]

theorem mobSum_cast_of_SignMult {f : ℕ → ℂ} (hf : Sharp.SignMult f) (ν : ℤ) (x : ℝ) :
    Sharp.mobSum f ν x =
      (weighted (fun n => (ArithmeticFunction.moebius n : ℝ)) (fun n => (f n).re) ν x : ℂ) := by
  have h := mobSum_cast (fun n => (f n).re) ν x
  rw [SignMult_eq_cast_re hf] at h
  exact h

theorem cramDiff_cast_of_SignMult {f : ℕ → ℂ} (hf : Sharp.SignMult f) (w : ℝ) (ν : ℤ) (x : ℝ) :
    Sharp.cramDiff f w ν x = (weighted (weightCram w) (fun n => (f n).re) ν x : ℂ) := by
  have h := cramDiff_cast (fun n => (f n).re) w ν x
  rw [SignMult_eq_cast_re hf] at h
  exact h

@[simp] theorem atIntR_nonpos (f : ℕ → ℝ) {m : ℤ} (hm : m ≤ 0) : atIntR f m = 0 := by
  simp [atIntR, not_lt.mpr hm]

theorem negative_shift_omits (a f : ℕ → ℝ) (ν : ℤ) (n : ℕ) (hn : (n : ℤ) + ν ≤ 0) :
    a n * atIntR f ((n : ℤ) + ν) = 0 := by simp [atIntR_nonpos f hn]

def smallPrimes (B : ℕ) : Finset ℕ := (Icc 1 B).filter Nat.Prime

def largePrimes (B M : ℕ) : Finset ℕ := (Icc (B + 1) M).filter Nat.Prime

@[simp] theorem mem_smallPrimes {B p : ℕ} : p ∈ smallPrimes B ↔ p.Prime ∧ p ≤ B := by
  simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => ⟨h.2, h.1.2⟩
  · exact fun h => ⟨⟨h.1.one_lt.le, h.2⟩, h.1⟩

@[simp] theorem mem_largePrimes {B M p : ℕ} :
    p ∈ largePrimes B M ↔ p.Prime ∧ B < p ∧ p ≤ M := by
  simp only [largePrimes, Finset.mem_filter, Finset.mem_Icc]
  simp only [Nat.lt_iff_add_one_le]
  tauto

theorem prime_not_square {p : ℕ} (hp : p.Prime) : ¬ IsSquare p := by
  intro h
  have h2 := Nat.isSquare_iff_even_factorization.mp h p hp
  simpa [hp.factorization] using h2

theorem even_small_iff {B M N : ℕ} (hB : 2 ≤ B) (hM : M < 3 * (B + 1))
    (hN : 0 < N) (hNM : N ≤ M) :
    (∀ p ∈ smallPrimes B, Even (N.factorization p)) ↔
      IsSquare N ∨ N ∈ largePrimes B M := by
  constructor
  · intro he
    by_cases hQ : N ∈ largePrimes B M
    · exact Or.inr hQ
    left
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    by_cases hpB : p ≤ B
    · exact he p (mem_smallPrimes.mpr ⟨hp, hpB⟩)
    have hpgt : B < p := by omega
    have hpd : ¬ p ∣ N := by
      intro hd
      obtain ⟨k, hk⟩ := hd
      have hkpos : 0 < k := by nlinarith [hp.pos]
      have hklt : k < 3 := by nlinarith
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · apply hQ
        have hNp : N = p := by simpa using hk
        exact mem_largePrimes.mpr ⟨hNp ▸ hp, by omega, hNM⟩
      · have hp2 : p ≠ 2 := by omega
        have h2 := he 2 (mem_smallPrimes.mpr ⟨Nat.prime_two, hB⟩)
        rw [hk, Nat.factorization_mul hp.ne_zero (by decide), Finsupp.add_apply,
          hp.factorization, Nat.prime_two.factorization] at h2
        simpa [hp2, Ne.symm hp2] using h2
    rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    exact Even.zero
  · rintro (h | h) p hp
    · exact Nat.isSquare_iff_even_factorization.mp h p (mem_smallPrimes.mp hp).1
    · obtain ⟨hNprime, hBN, _⟩ := mem_largePrimes.mp h
      have hpN : p ≠ N := by have := (mem_smallPrimes.mp hp).2; omega
      simp [hNprime.factorization, hpN, Ne.symm hpN]

noncomputable def prescribed (B M : ℕ) (s : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p ∈ largePrimes B M then s p else 1

theorem prescribed_signs (B M : ℕ) (s : ℕ → ℝ)
    (hs : ∀ q ∈ largePrimes B M, s q = 1 ∨ s q = -1) : Signs (prescribed B M s) := by
  intro p _
  by_cases hp : p ∈ largePrimes B M <;> simp [prescribed, hp, hs p]

noncomputable def randomFun (B M : ℕ) (s : ℕ → ℝ) (S : Finset ℕ) : ℕ → ℝ :=
  signFun (fun p => eps S p * prescribed B M s p)

theorem randomFun_signs (B M : ℕ) (s : ℕ → ℝ)
    (hs : ∀ q ∈ largePrimes B M, s q = 1 ∨ s q = -1) (S : Finset ℕ) :
    Signs (fun p => eps S p * prescribed B M s p) := by
  intro p hp
  rcases eps_signs S p hp with h | h <;>
    rcases prescribed_signs B M s hs p hp with h' | h' <;> simp [h, h']

theorem randomFun_SignMult (B M : ℕ) (s : ℕ → ℝ)
    (hs : ∀ q ∈ largePrimes B M, s q = 1 ∨ s q = -1) (S : Finset ℕ) :
    Sharp.SignMult (fun n => (randomFun B M s S n : ℂ)) :=
  signFun_SignMult _ (randomFun_signs B M s hs S)

theorem randomFun_small_prime {B M p : ℕ} (s : ℕ → ℝ) (S : Finset ℕ)
    (hp : p ∈ smallPrimes B) : randomFun B M s S p = eps S p := by
  have hp' := mem_smallPrimes.mp hp
  have hpQ : p ∉ largePrimes B M := by simp; omega
  rw [randomFun, signFun_prime _ hp'.1]
  simp [prescribed, hpQ]

theorem randomFun_large_prime {B M q : ℕ} (s : ℕ → ℝ) (S : Finset ℕ)
    (hS : S ⊆ smallPrimes B) (hq : q ∈ largePrimes B M) : randomFun B M s S q = s q := by
  have hq' := mem_largePrimes.mp hq
  have hqn : q ∉ S := by
    intro h
    have := (mem_smallPrimes.mp (hS h)).2
    omega
  rw [randomFun, signFun_prime _ hq'.1]
  simp [eps, hqn, prescribed, hq]

theorem randomFun_square (B M : ℕ) (s : ℕ → ℝ)
    (hs : ∀ q ∈ largePrimes B M, s q = 1 ∨ s q = -1) (S : Finset ℕ) (m : ℕ) :
    randomFun B M s S (m ^ 2) = 1 :=
  signFun_square _ (randomFun_signs B M s hs S) m

/-- Exact unnormalised mean, including N = 2q. -/
theorem sum_randomFun {B M N : ℕ} (hB : 2 ≤ B) (hM : M < 3 * (B + 1))
    (hN : 0 < N) (hNM : N ≤ M) (s : ℕ → ℝ)
    (hs : ∀ q ∈ largePrimes B M, s q = 1 ∨ s q = -1) :
    (∑ S ∈ (smallPrimes B).powerset, randomFun B M s S N) =
      (2 : ℝ) ^ (smallPrimes B).card *
        (if IsSquare N then 1 else if N ∈ largePrimes B M then s N else 0) := by
  classical
  by_cases hsq : IsSquare N
  · rw [if_pos hsq]
    obtain ⟨m, hm⟩ := hsq
    have hm' : N = m ^ 2 := by simpa [pow_two] using hm
    simp [hm', randomFun_square B M s hs]
  · by_cases hQ : N ∈ largePrimes B M
    · rw [Finset.sum_congr rfl (fun S hS =>
        randomFun_large_prime s S (Finset.mem_powerset.mp hS) hQ)]
      simp [hsq, hQ, Finset.card_powerset]
    · have he : ¬ ∀ p ∈ smallPrimes B, Even (N.factorization p) := by
        rw [even_small_iff hB hM hN hNM]
        exact not_or.mpr ⟨hsq, hQ⟩
      simp only [randomFun]
      rw [sum_signFun]
      simp only [if_neg he, if_neg hsq, if_neg hQ, zero_mul, mul_zero]

/-- The integer subtraction is performed before conversion to a natural number. -/
def back (ν : ℤ) (N : ℕ) : ℕ := ((N : ℤ) - ν).toNat

def upper (X : ℕ) (ν : ℤ) : ℕ := ((X : ℤ) + ν).toNat

def shiftedValues (X : ℕ) (ν : ℤ) : Finset ℕ :=
  (Icc 1 (upper X ν)).filter (fun N => 1 ≤ (N : ℤ) - ν)

/-- Positive square roots whose translated square lies in [1,X]. -/
def rootSet (X : ℕ) (ν : ℤ) : Finset ℕ :=
  (Icc 1 (upper X ν)).filter
    (fun m => 1 ≤ ((m ^ 2 : ℕ) : ℤ) - ν ∧ ((m ^ 2 : ℕ) : ℤ) - ν ≤ (X : ℤ))

theorem mem_shiftedValues {X N : ℕ} {ν : ℤ} :
    N ∈ shiftedValues X ν ↔ 1 ≤ N ∧ 1 ≤ (N : ℤ) - ν ∧ (N : ℤ) - ν ≤ X := by
  simp only [shiftedValues, Finset.mem_filter, Finset.mem_Icc, upper]
  omega

theorem mem_rootSet {X m : ℕ} {ν : ℤ} :
    m ∈ rootSet X ν ↔ 1 ≤ m ∧
      1 ≤ ((m ^ 2 : ℕ) : ℤ) - ν ∧ ((m ^ 2 : ℕ) : ℤ) - ν ≤ X := by
  simp only [rootSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · tauto
  · rintro ⟨hm, hlo, hhi⟩
    refine ⟨⟨hm, ?_⟩, hlo, hhi⟩
    have hsq : m ≤ m ^ 2 := by nlinarith
    unfold upper
    omega

theorem weighted_eq_shifted (a f : ℕ → ℝ) (ν : ℤ) (x : ℝ) :
    weighted a f ν x = ∑ N ∈ shiftedValues ⌊x⌋₊ ν, a (back ν N) * f N := by
  calc
    weighted a f ν x =
        ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν), a n * f ((n : ℤ) + ν).toNat := by
      simp [weighted, atIntR, Finset.sum_filter, mul_ite]
    _ = _ := by
      apply Finset.sum_bij (fun (n : ℕ) _ => ((n : ℤ) + ν).toNat)
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [mem_shiftedValues]
        omega
      · intro n hn m hm hnm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn hm
        omega
      · intro N hN
        rw [mem_shiftedValues] at hN
        refine ⟨back ν N, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc, back]
          omega
        · unfold back
          omega
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        have hback : back ν ((n : ℤ) + ν).toNat = n := by unfold back; omega
        rw [hback]

theorem largePrimes_subset_shifted {B X : ℕ} {ν : ℤ} (hν : ν ≤ (B : ℤ)) :
    largePrimes B (upper X ν) ⊆ shiftedValues X ν := by
  intro q hq
  obtain ⟨hp, hBq, hqM⟩ := mem_largePrimes.mp hq
  rw [mem_shiftedValues]
  unfold upper at hqM
  have := hp.two_le
  omega

theorem sum_prime_part {B X : ℕ} {ν : ℤ} (hν : ν ≤ (B : ℤ)) (a s : ℕ → ℝ) :
    (∑ N ∈ shiftedValues X ν, if N ∈ largePrimes B (upper X ν) then a (back ν N) * s N else 0) =
      ∑ q ∈ largePrimes B (upper X ν), a (back ν q) * s q := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext N
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨largePrimes_subset_shifted hν h, h⟩⟩

theorem sum_square_part (X : ℕ) (ν : ℤ) (a : ℕ → ℝ) :
    (∑ N ∈ shiftedValues X ν, if IsSquare N then a (back ν N) else 0) =
      ∑ m ∈ rootSet X ν, a (back ν (m ^ 2)) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => m ^ 2)
  · intro m hm
    obtain ⟨hm1, hlo, hhi⟩ := mem_rootSet.mp hm
    simp only [Finset.mem_filter, mem_shiftedValues]
    exact ⟨⟨by nlinarith, hlo, hhi⟩, ⟨m, by ring⟩⟩
  · intro m _ k _ hmk
    nlinarith
  · intro N hN
    simp only [Finset.mem_filter, mem_shiftedValues] at hN
    obtain ⟨m, hm⟩ := hN.2
    refine ⟨m, ?_, by nlinarith [hm]⟩
    rw [mem_rootSet]
    have hm1 : 1 ≤ m := by nlinarith [hN.1.1, hm]
    have hm2 : m ^ 2 = N := by nlinarith [hm]
    exact ⟨hm1, by simpa [hm2] using hN.1.2⟩
  · intro m _
    rfl

theorem sum_random_weighted {B : ℕ} (hB : 2 ≤ B) (ν : ℤ) (x : ℝ)
    (hM : upper ⌊x⌋₊ ν < 3 * (B + 1)) (hν : ν ≤ (B : ℤ))
    (a s : ℕ → ℝ) (hs : ∀ q ∈ largePrimes B (upper ⌊x⌋₊ ν), s q = 1 ∨ s q = -1) :
    (∑ S ∈ (smallPrimes B).powerset, weighted a (randomFun B (upper ⌊x⌋₊ ν) s S) ν x) =
      (2 : ℝ) ^ (smallPrimes B).card *
        ((∑ q ∈ largePrimes B (upper ⌊x⌋₊ ν), a (back ν q) * s q) +
         ∑ m ∈ rootSet ⌊x⌋₊ ν, a (back ν (m ^ 2))) := by
  classical
  simp_rw [weighted_eq_shifted]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    (∑ N ∈ shiftedValues ⌊x⌋₊ ν, a (back ν N) *
        ∑ S ∈ (smallPrimes B).powerset, randomFun B (upper ⌊x⌋₊ ν) s S N) =
      ∑ N ∈ shiftedValues ⌊x⌋₊ ν, (2 : ℝ) ^ (smallPrimes B).card *
        ((if IsSquare N then a (back ν N) else 0) +
         (if N ∈ largePrimes B (upper ⌊x⌋₊ ν) then a (back ν N) * s N else 0)) := by
      apply Finset.sum_congr rfl
      intro N hN
      have hN' := Finset.mem_filter.mp hN
      obtain ⟨hNpos, hNle⟩ := Finset.mem_Icc.mp hN'.1
      rw [sum_randomFun hB hM (by omega) hNle s hs]
      by_cases hsq : IsSquare N
      · have hQ : N ∉ largePrimes B (upper ⌊x⌋₊ ν) := by
          intro h
          exact prime_not_square (mem_largePrimes.mp h).1 hsq
        simp [hsq, hQ, mul_comm]
      · by_cases hQ : N ∈ largePrimes B (upper ⌊x⌋₊ ν) <;> simp [hsq, hQ] <;> ring
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_square_part, sum_prime_part hν]
      ring

theorem averaging_finite {B : ℕ} (hB : 2 ≤ B) (ν : ℤ) (x : ℝ)
    (hM : upper ⌊x⌋₊ ν < 3 * (B + 1)) (hν : ν ≤ (B : ℤ))
    (a s : ℕ → ℝ) (hs : ∀ q ∈ largePrimes B (upper ⌊x⌋₊ ν), s q = 1 ∨ s q = -1) :
    ∃ f : ℕ → ℂ, Sharp.SignMult f ∧
      (∑ q ∈ largePrimes B (upper ⌊x⌋₊ ν), a (back ν q) * s q) -
        (∑ m ∈ rootSet ⌊x⌋₊ ν, |a (back ν (m ^ 2))|) ≤
      (∑ n ∈ Icc 1 ⌊x⌋₊, (a n : ℂ) * Sharp.atInt f ((n : ℤ) + ν)).re := by
  obtain ⟨S, hS, havg⟩ := exists_ge_mean (smallPrimes B).powerset
    ⟨∅, Finset.empty_mem_powerset _⟩ (fun S => weighted a (randomFun B (upper ⌊x⌋₊ ν) s S) ν x)
  rw [sum_random_weighted hB ν x hM hν a s hs, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat] at havg
  have hc : (2 : ℝ) ^ (smallPrimes B).card ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_cancel_left₀ _ hc] at havg
  refine ⟨fun n => (randomFun B (upper ⌊x⌋₊ ν) s S n : ℂ),
    randomFun_SignMult B (upper ⌊x⌋₊ ν) s hs S, ?_⟩
  rw [weighted_cast, Complex.ofReal_re]
  have hcost : -(∑ m ∈ rootSet ⌊x⌋₊ ν, |a (back ν (m ^ 2))|) ≤
      ∑ m ∈ rootSet ⌊x⌋₊ ν, a (back ν (m ^ 2)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun _ _ => neg_abs_le _)
  linarith

noncomputable def Q (ν : ℤ) (x : ℝ) : Finset ℕ :=
  largePrimes ⌊x / 2⌋₊ (upper ⌊x⌋₊ ν)

theorem mem_Q {ν : ℤ} {x : ℝ} {q : ℕ} : q ∈ Q ν x ↔
    q.Prime ∧ x / 2 < (q : ℝ) ∧ (q : ℤ) ≤ (⌊x⌋₊ : ℤ) + ν := by
  simp only [Q, mem_largePrimes, upper]
  constructor
  · rintro ⟨hp, hB, hM⟩
    refine ⟨hp, (Nat.floor_lt' hp.ne_zero).mp hB, ?_⟩
    have := hp.two_le
    omega
  · rintro ⟨hp, hB, hM⟩
    refine ⟨hp, (Nat.floor_lt' hp.ne_zero).mpr hB, ?_⟩
    omega

/-- A single explicit threshold, depending only on the integer shift. -/
theorem threshold_conditions (ν : ℤ) {x : ℝ} (hx : 2 * ((ν.natAbs : ℝ) + 2) ≤ x) :
    2 ≤ ⌊x / 2⌋₊ ∧ upper ⌊x⌋₊ ν < 3 * (⌊x / 2⌋₊ + 1) ∧ ν ≤ (⌊x / 2⌋₊ : ℤ) := by
  have ha : (0 : ℝ) ≤ ν.natAbs := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := by linarith
  have hνabs : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
  have hνabsR : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (le_abs_self (ν : ℝ))
  have hB : 2 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
  have habsB : ν.natAbs ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith)
  refine ⟨hB, ?_, by omega⟩
  have hfx := Nat.floor_le hx0
  have hhalf := Nat.lt_floor_add_one (x / 2)
  have hreal : (⌊x⌋₊ : ℝ) + (ν : ℝ) < 3 * ((⌊x / 2⌋₊ : ℝ) + 1) := by linarith
  have hint : (⌊x⌋₊ : ℤ) + ν < 3 * ((⌊x / 2⌋₊ : ℤ) + 1) := by exact_mod_cast hreal
  unfold upper
  omega

theorem mean_random_at (ν : ℤ) {x : ℝ} (hx : 2 * ((ν.natAbs : ℝ) + 2) ≤ x)
    (s : ℕ → ℝ) (hs : ∀ q ∈ Q ν x, s q = 1 ∨ s q = -1)
    {N : ℕ} (hN : 1 ≤ N) (hNM : (N : ℤ) ≤ (⌊x⌋₊ : ℤ) + ν) :
    (∑ S ∈ (smallPrimes ⌊x / 2⌋₊).powerset,
      randomFun ⌊x / 2⌋₊ (upper ⌊x⌋₊ ν) s S N) /
      ((smallPrimes ⌊x / 2⌋₊).powerset.card : ℝ) =
      if IsSquare N then 1 else if N ∈ Q ν x then s N else 0 := by
  have ht := threshold_conditions ν hx
  have hnM : N ≤ upper ⌊x⌋₊ ν := by unfold upper; omega
  rw [sum_randomFun ht.1 ht.2.1 (by omega) hnM s hs,
    Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))

theorem averaging_at (ν : ℤ) {x : ℝ} (hx : 2 * ((ν.natAbs : ℝ) + 2) ≤ x)
    (a s : ℕ → ℝ) (hs : ∀ q ∈ Q ν x, s q = 1 ∨ s q = -1) :
    ∃ f : ℕ → ℂ, Sharp.SignMult f ∧
      (∑ q ∈ Q ν x, a (back ν q) * s q) -
        (∑ m ∈ rootSet ⌊x⌋₊ ν, |a (back ν (m ^ 2))|) ≤
      (∑ n ∈ Icc 1 ⌊x⌋₊, (a n : ℂ) * Sharp.atInt f ((n : ℤ) + ν)).re := by
  have ht := threshold_conditions ν hx
  exact averaging_finite ht.1 ν x ht.2.1 ht.2.2 a s hs

/-- No number-theoretic input. The conclusion also holds for nu = 0. -/
theorem averaging : ∀ ν : ℤ, ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
    ∀ a s : ℕ → ℝ, (∀ q ∈ Q ν x, s q = 1 ∨ s q = -1) →
    ∃ f : ℕ → ℂ, Sharp.SignMult f ∧
      (∑ q ∈ Q ν x, a (back ν q) * s q) -
        (∑ m ∈ rootSet ⌊x⌋₊ ν, |a (back ν (m ^ 2))|) ≤
      (∑ n ∈ Icc 1 ⌊x⌋₊, (a n : ℂ) * Sharp.atInt f ((n : ℤ) + ν)).re := by
  intro ν
  exact ⟨2 * ((ν.natAbs : ℝ) + 2), fun _ hx a s hs => averaging_at ν hx a s hs⟩

theorem averaging_mobSum (ν : ℤ) {x : ℝ} (hx : 2 * ((ν.natAbs : ℝ) + 2) ≤ x)
    (s : ℕ → ℝ) (hs : ∀ q ∈ Q ν x, s q = 1 ∨ s q = -1) :
    ∃ f : ℕ → ℂ, Sharp.SignMult f ∧
      (∑ q ∈ Q ν x, (ArithmeticFunction.moebius (back ν q) : ℝ) * s q) -
        (∑ m ∈ rootSet ⌊x⌋₊ ν, |(ArithmeticFunction.moebius (back ν (m ^ 2)) : ℝ)|) ≤
      (Sharp.mobSum f ν x).re := by
  obtain ⟨f, hf, h⟩ := averaging_at ν hx (fun n => (ArithmeticFunction.moebius n : ℝ)) s hs
  exact ⟨f, hf, by simpa only [mobSum_as_sum] using h⟩

theorem averaging_cramDiff (ν : ℤ) {x : ℝ} (hx : 2 * ((ν.natAbs : ℝ) + 2) ≤ x)
    (w : ℝ) (s : ℕ → ℝ) (hs : ∀ q ∈ Q ν x, s q = 1 ∨ s q = -1) :
    ∃ f : ℕ → ℂ, Sharp.SignMult f ∧
      (∑ q ∈ Q ν x, weightCram w (back ν q) * s q) -
        (∑ m ∈ rootSet ⌊x⌋₊ ν, |weightCram w (back ν (m ^ 2))|) ≤
      (Sharp.cramDiff f w ν x).re := by
  obtain ⟨f, hf, h⟩ := averaging_at ν hx (weightCram w) s hs
  exact ⟨f, hf, by simpa only [cramDiff_as_sum] using h⟩

end SharpAvg1551
