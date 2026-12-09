import SieveOne1018

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
namespace SieveProbe1018

def twoPoly {R : Type*} [Ring R] (a1 a2 : ℕ) (b1 b2 : ℤ) (x : R) : R :=
  ((a1 : R) * x + b1) * ((a2 : R) * x + b2)

def RootType (d a1 a2 : ℕ) (b1 b2 : ℤ) :=
  {x : ZMod d // twoPoly a1 a2 b1 b2 x = 0}

theorem root_card_mul (m n a1 a2 : ℕ) (b1 b2 : ℤ) (hmn : Nat.Coprime m n) :
    Nat.card (RootType (m * n) a1 a2 b1 b2) =
      Nat.card (RootType m a1 a2 b1 b2) * Nat.card (RootType n a1 a2 b1 b2) := by
  let e := ZMod.chineseRemainder hmn
  have heval : ∀ x : ZMod (m * n), e (twoPoly a1 a2 b1 b2 x) =
      (twoPoly a1 a2 b1 b2 (e x).1, twoPoly a1 a2 b1 b2 (e x).2) := by
    intro x
    simp only [twoPoly, map_mul, map_add, map_natCast, map_intCast]
    rfl
  have E : RootType (m * n) a1 a2 b1 b2 ≃
      RootType m a1 a2 b1 b2 × RootType n a1 a2 b1 b2 := by
    refine (Equiv.subtypeEquiv e.toEquiv (fun x => ?_)).trans Equiv.subtypeProdEquivProd
    change twoPoly a1 a2 b1 b2 x = 0 ↔
      twoPoly a1 a2 b1 b2 (e x).1 = 0 ∧ twoPoly a1 a2 b1 b2 (e x).2 = 0
    constructor
    · intro hx
      have hh := congrArg e hx
      rw [heval, map_zero] at hh
      exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
    · rintro ⟨hx, hy⟩
      apply e.injective
      rw [heval, map_zero, hx, hy]
      rfl
  exact (Nat.card_congr E).trans (Nat.card_prod _ _)

theorem field_root_card {K : Type*} [Field K] (a c b e : K)
    (h : a * c * (a * e - c * b) ≠ 0) :
    Nat.card {x : K // (a * x + b) * (c * x + e) = 0} = 2 := by
  classical
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hc : c ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hd : a * e - c * b ≠ 0 := right_ne_zero_of_mul h
  let u := -b / a
  let v := -e / c
  have hu : a * u + b = 0 := by dsimp [u]; field_simp; ring
  have hv : c * v + e = 0 := by dsimp [v]; field_simp; ring
  have huv : u ≠ v := by
    intro heq
    have hu' : a * v + b = 0 := heq ▸ hu
    apply hd
    linear_combination a * hv - c * hu'
  have hlin1 : ∀ x : K, a * x + b = 0 ↔ x = u := by
    intro x
    constructor
    · intro hh
      apply (mul_left_cancel₀ ha)
      linear_combination hh - hu
    · intro hx; rw [hx]; exact hu
  have hlin2 : ∀ x : K, c * x + e = 0 ↔ x = v := by
    intro x
    constructor
    · intro hh
      apply (mul_left_cancel₀ hc)
      linear_combination hh - hv
    · intro hx; rw [hx]; exact hv
  have E : {x : K // (a * x + b) * (c * x + e) = 0} ≃
      {x : K // x ∈ ({u, v} : Finset K)} :=
    Equiv.subtypeEquivRight (fun x => by simp only [mul_eq_zero, hlin1, hlin2, Finset.mem_insert, Finset.mem_singleton])
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_pair huv]

theorem root_card_prime (p a1 a2 : ℕ) (b1 b2 : ℤ) (hp : p.Prime)
    (hnot : ¬ (p : ℤ) ∣ (a1 : ℤ) * a2 * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1)) :
    Nat.card (RootType p a1 a2 b1 b2) = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  apply field_root_card
  intro hh
  apply hnot
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact hh

theorem root_card_product (S : Finset ℕ) (a1 a2 : ℕ) (b1 b2 : ℤ)
    (hs : ∀ p ∈ S, p.Prime ∧
      ¬ (p : ℤ) ∣ (a1 : ℤ) * a2 * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1)) :
    Nat.card (RootType (∏ p ∈ S, p) a1 a2 b1 b2) = 2 ^ S.card := by
  revert hs
  induction S using Finset.induction_on with
  | empty =>
    intro hs
    have hu : Unique (RootType 1 a1 a2 b1 b2) :=
      { default := ⟨0, Subsingleton.elim _ _⟩
        uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
    letI := hu
    simp [Nat.card_unique]
  | @insert p S hp ih =>
    intro hs
    have hpp := (hs p (Finset.mem_insert_self p S)).1
    have hsub : ∀ q ∈ S, q.Prime ∧
        ¬ (q : ℤ) ∣ (a1 : ℤ) * a2 * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1) :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpp (hsub q hq).1).mpr (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp, root_card_mul _ _ _ _ _ _ hcop,
      root_card_prime p a1 a2 b1 b2 hpp (hs p (Finset.mem_insert_self p S)).2,
      ih hsub, Finset.card_insert_of_notMem hp, pow_succ]
    omega

end SieveProbe1018
