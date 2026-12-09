import SqTwistDefs

/-!
# Audit proofs of the seven pins of SqTwistDefs (SqTwist)
-/

namespace OwnerSqPins

open Sq

theorem isTwoSq_iff (n : ℕ) :
    IsTwoSq n ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) :=
  Nat.eq_sq_add_sq_iff

theorem b_of {n : ℕ} (h : IsTwoSq n) : b n = 1 := by
  classical
  unfold b; simp [h]

theorem b_of_not {n : ℕ} (h : ¬ IsTwoSq n) : b n = 0 := by
  classical
  unfold b; simp [h]

theorem b_eq_one_iff (n : ℕ) : b n = 1 ↔ IsTwoSq n := by
  constructor
  · intro h
    by_contra hn
    rw [b_of_not hn] at h
    exact zero_ne_one h
  · exact b_of

theorem intPin : IntPin := by
  intro n
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨u, v, by exact_mod_cast h⟩
  · rintro ⟨x, y, h⟩
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
      push_cast
      rw [sq_abs, sq_abs]
    exact_mod_cast h.trans this.symm

theorem isTwoSq_mul_iff {m n : ℕ} (h : Nat.Coprime m n) :
    IsTwoSq (m * n) ↔ IsTwoSq m ∧ IsTwoSq n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn : n = 1 := by simpa using h
    subst hn
    simp only [zero_mul]
    exact ⟨fun h0 => ⟨h0, 1, 0, by norm_num⟩, fun h0 => h0.1⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm1 : m = 1 := by simpa using h
    subst hm1
    simp only [mul_zero]
    exact ⟨fun h0 => ⟨⟨1, 0, by norm_num⟩, h0⟩, fun h0 => h0.2⟩
  have hm0 : m ≠ 0 := hm.ne'
  have hn0 : n ≠ 0 := hn.ne'
  rw [isTwoSq_iff, isTwoSq_iff, isTwoSq_iff]
  constructor
  · intro H
    constructor
    · intro q hq h3
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have : Fact q.Prime := ⟨hqp⟩
      have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
      have hqn : ¬ q ∣ n := fun hd => hqp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hqm hd)
      have := H q (by rw [Nat.mem_primeFactors]; exact ⟨hqp, hqm.mul_right n, mul_ne_zero hm0 hn0⟩) h3
      rwa [padicValNat.mul hm0 hn0, padicValNat.eq_zero_of_not_dvd hqn, add_zero] at this
    · intro q hq h3
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have : Fact q.Prime := ⟨hqp⟩
      have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
      have hqm : ¬ q ∣ m := fun hd => hqp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hd hqn)
      have := H q (by rw [Nat.mem_primeFactors]; exact ⟨hqp, hqn.mul_left m, mul_ne_zero hm0 hn0⟩) h3
      rwa [padicValNat.mul hm0 hn0, padicValNat.eq_zero_of_not_dvd hqm, zero_add] at this
  · rintro ⟨Hm, Hn⟩ q hq h3
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqp⟩
    rw [padicValNat.mul hm0 hn0]
    have e1 : Even (padicValNat q m) := by
      by_cases hd : q ∣ m
      · exact Hm q (by rw [Nat.mem_primeFactors]; exact ⟨hqp, hd, hm0⟩) h3
      · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Even.zero
    have e2 : Even (padicValNat q n) := by
      by_cases hd : q ∣ n
      · exact Hn q (by rw [Nat.mem_primeFactors]; exact ⟨hqp, hd, hn0⟩) h3
      · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Even.zero
    exact e1.add e2

theorem b_nonneg (n : ℕ) : 0 ≤ b n := by
  by_cases h : IsTwoSq n
  · rw [b_of h]; norm_num
  · rw [b_of_not h]

theorem multPin : MultPin := by
  refine ⟨b_of ⟨1, 0, by norm_num⟩, ?_, b_nonneg⟩
  intro m n h
  by_cases hm : IsTwoSq m
  · by_cases hn : IsTwoSq n
    · rw [b_of hm, b_of hn, b_of ((isTwoSq_mul_iff h).2 ⟨hm, hn⟩)]; norm_num
    · rw [b_of_not hn, b_of_not (fun hh => hn ((isTwoSq_mul_iff h).1 hh).2)]; simp
  · rw [b_of_not hm, b_of_not (fun hh => hm ((isTwoSq_mul_iff h).1 hh).1)]; simp

theorem lePin : LePin := by
  intro n
  by_cases h : IsTwoSq n
  · rw [b_of h]
  · rw [b_of_not h]; norm_num

theorem isTwoSq_prime_pow (p k : ℕ) (hp : p.Prime) :
    IsTwoSq (p ^ k) ↔ (p % 4 = 3 → Even k) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isTwoSq_iff]
  constructor
  · intro H h3
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Even.zero
    have := H p (by rw [Nat.mem_primeFactors]; exact ⟨hp, dvd_pow_self p hk.ne', pow_ne_zero k hp.ne_zero⟩) h3
    rwa [padicValNat.prime_pow] at this
  · intro H q hq h3
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ p ^ k := Nat.dvd_of_mem_primeFactors hq
    have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).1 (hqp.dvd_of_dvd_pow hqd)
    subst hqe
    rw [padicValNat.prime_pow]
    exact H h3

theorem primePin : PrimePin := by
  refine ⟨b_of ⟨1, 1, by norm_num⟩, ?_, ?_⟩
  · intro p hp h1
    have := (isTwoSq_prime_pow p 1 hp).2 (fun h3 => by omega)
    rw [pow_one] at this
    exact b_of this
  · intro p hp h3
    apply b_of_not
    intro h
    rw [← pow_one p] at h
    have := (isTwoSq_prime_pow p 1 hp).1 h h3
    exact absurd this (by decide)

theorem powPin : PowPin := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact b_of ((isTwoSq_prime_pow 2 k Nat.prime_two).2 (fun h3 => by omega))
  · intro p k hp h1
    exact b_of ((isTwoSq_prime_pow p k hp).2 (fun h3 => by omega))
  · intro p k hp h3
    by_cases hk : Even k
    · simp only [hk, if_true]
      exact b_of ((isTwoSq_prime_pow p k hp).2 (fun _ => hk))
    · simp only [hk, if_false]
      exact b_of_not (fun h => hk ((isTwoSq_prime_pow p k hp).1 h h3))

theorem not_isTwoSq_of_three_mul {n p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (hn : n ≠ 0)
    (hv : padicValNat p n = 1) : ¬ IsTwoSq n := by
  intro h
  rw [isTwoSq_iff] at h
  have hd : p ∣ n := by
    by_contra hnd
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValNat.eq_zero_of_not_dvd hnd] at hv
    exact zero_ne_one hv
  have := h p (by rw [Nat.mem_primeFactors]; exact ⟨hp, hd, hn⟩) h3
  rw [hv] at this
  exact absurd this (by decide)

theorem valPin : ValPin := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have v6 : padicValNat 3 6 = 1 := by
    have : (6 : ℕ) = 3 * 2 := by norm_num
    rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
  have v21 : padicValNat 3 21 = 1 := by
    have : (21 : ℕ) = 3 * 7 := by norm_num
    rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
  refine ⟨b_of ⟨1, 0, by norm_num⟩, b_of ⟨1, 1, by norm_num⟩, ?_, b_of ⟨2, 0, by norm_num⟩,
    b_of ⟨2, 1, by norm_num⟩, ?_, ?_, b_of ⟨2, 2, by norm_num⟩, b_of ⟨3, 0, by norm_num⟩,
    b_of ⟨3, 1, by norm_num⟩, ?_, b_of ⟨6, 3, by norm_num⟩, b_of ⟨7, 0, by norm_num⟩,
    b_of ⟨8, 1, by norm_num⟩⟩
  · exact b_of_not (not_isTwoSq_of_three_mul Nat.prime_three (by norm_num) (by norm_num) padicValNat_self)
  · exact b_of_not (not_isTwoSq_of_three_mul Nat.prime_three (by norm_num) (by norm_num) v6)
  · exact b_of_not (not_isTwoSq_of_three_mul (p := 7) (by norm_num) (by norm_num) (by norm_num) padicValNat_self)
  · exact b_of_not (not_isTwoSq_of_three_mul Nat.prime_three (by norm_num) (by norm_num) v21)

theorem level_two (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  ext a
  have : a = 1 := Subsingleton.elim _ _
  subst this
  simp

theorem admPin : AdmPin := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq h
    have : NeZero q := ⟨by omega⟩
    exact h.1 DirichletCharacter.conductor_one
  · intro h
    set χ : DirichletCharacter ℂ 4 := (ZMod.χ₄).ringHomComp (Int.castRingHom ℂ) with hχ
    have hd : χ.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level χ
    have hle : χ.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have h0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
    have h2 : χ.conductor ≠ 2 := by
      intro h2
      obtain ⟨h', χ₀, he⟩ := DirichletCharacter.factorsThrough_conductor χ
      have key : ∀ (d : ℕ) (hd : d ∣ 4) (ψ : DirichletCharacter ℂ d), d = 2 →
          DirichletCharacter.changeLevel hd ψ = 1 := by
        intro d hd ψ hd2
        subst hd2
        rw [level_two ψ, DirichletCharacter.changeLevel_one]
      have h1 : χ = 1 := he.trans (key _ h' χ₀ h2)
      exact h.1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).1 h1)
    have h3 : χ.conductor ≠ 3 := by
      intro h3; rw [h3] at hd; norm_num at hd
    have := h.1; have := h.2
    omega
  · intro p χ hp h3 hχ
    have : NeZero p := ⟨hp.ne_zero⟩
    have hd : χ.conductor ∣ p := DirichletCharacter.conductor_dvd_level χ
    have h1 : χ.conductor ≠ 1 := fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 h)
    refine ⟨h1, ?_⟩
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exact absurd h h1
    · rw [h]; intro h4; rw [h4] at hp; norm_num at hp

end OwnerSqPins
