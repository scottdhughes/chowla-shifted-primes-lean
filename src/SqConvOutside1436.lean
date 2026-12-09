import SqConvPart1436

noncomputable section
open Finset ArithmeticFunction Classical
namespace SqConv1436

def spike (α : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else if k = ell p then α p else 0

def sparse (α : ℕ → ℂ) : ArithmeticFunction ℂ := fromLocal (spike α)

theorem sparse_mult (α : ℕ → ℂ) : (sparse α).IsMultiplicative := fromLocal_mult _

@[simp] theorem sparse_one (α : ℕ → ℂ) : sparse α 1 = 1 := fromLocal_one _

theorem sparse_pow (α : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sparse α (p ^ k) = spike α p k := fromLocal_pow _ (by intro p; simp [spike]) hp

theorem sparse_mul_base_pow {r : ℕ} (ψ : DirichletCharacter ℂ r)
    (α : ℕ → ℂ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (sparse α * base ψ) (p ^ k) =
      if ell p ∣ k then ψ p ^ k + α p * ψ p ^ (k - ell p) else 0 := by
  rw [prime_conv _ _ hp k]
  simp_rw [sparse_pow α hp]
  by_cases he : ell p ≤ k
  · have h0 : 0 ∈ range (k + 1) := by simp
    have hel : ell p ∈ range (k + 1) := by simpa using Nat.lt_succ_of_le he
    rw [sum_eq_add_of_mem 0 (ell p) h0 hel (by have := ell_pos p; omega)]
    · simp only [spike, ite_true, pow_zero, Nat.sub_zero, one_mul]
      have he0 : ell p ≠ 0 := (ell_pos p).ne'
      simp only [he0, ite_false, ite_true]
      rw [base_pow ψ hp, base_pow ψ hp]
      have hd : ell p ∣ k - ell p ↔ ell p ∣ k := Nat.dvd_sub_iff_left he (dvd_refl _)
      by_cases hd' : ell p ∣ k
      · simp [hd', hd.mpr hd']
      · simp [hd', hd]
    · intro i hi hne
      simp [spike, hne.1, hne.2]
  · have hnd : ¬ ell p ∣ k := fun hd => he (Nat.le_of_dvd (by omega) hd)
    rw [sum_eq_single 0]
    · simp [spike, base_pow ψ hp, hnd]
    · intro i hi hi0
      have hie : i ≠ ell p := by have := mem_range.mp hi; omega
      simp [spike, hi0, hie]
    · simp

def active (M r : ℕ) (w : ℝ) (p : ℕ) : Prop := (p : ℝ) ≤ w ∧ ¬ p ∣ M * r

def multiplier (M r : ℕ) (w : ℝ) (p : ℕ) : ℂ :=
  if active M r w p then (((p : ℝ) - 1) / ((p : ℝ) - 2) : ℝ) else 1

def alpha {r : ℕ} (M D : ℕ) (ψ : DirichletCharacter ℂ r) (w : ℝ) (p : ℕ) : ℂ :=
  if p ∣ D then -(ψ p ^ ell p)
  else if active M r w p then ψ p ^ ell p / ((p : ℂ) - 2) else 0

def targetLocal {r : ℕ} (M D : ℕ) (ψ : DirichletCharacter ℂ r) (w : ℝ)
    (p k : ℕ) : ℂ :=
  if k = 0 then 1 else if p ∣ D then 0 else base ψ (p ^ k) * multiplier M r w p

def outside {r : ℕ} (M D : ℕ) (ψ : DirichletCharacter ℂ r) (w : ℝ) : ArithmeticFunction ℂ :=
  fromLocal (targetLocal M D ψ w)

theorem active_ne_two {M r p : ℕ} {w : ℝ} (hM : 2 ∣ M) (ha : active M r w p) : p ≠ 2 := by
  intro hp
  exact ha.2 (hp ▸ dvd_mul_of_dvd_left hM r)

theorem multiplier_eq {M r p : ℕ} {w : ℝ} (hM : 2 ∣ M) (ha : active M r w p) :
    multiplier M r w p = 1 + 1 / ((p : ℂ) - 2) := by
  rw [multiplier, if_pos ha]
  push_cast
  have hp : (p : ℂ) - 2 ≠ 0 := by
    intro h
    have h' : (p : ℂ) = 2 := sub_eq_zero.mp h
    have : p = 2 := by exact_mod_cast h'
    exact active_ne_two hM ha this
  field_simp
  ring

theorem sparse_mul_base {r : ℕ} (M D : ℕ) (ψ : DirichletCharacter ℂ r) (w : ℝ)
    (hM : 2 ∣ M) : sparse (alpha M D ψ w) * base ψ = outside M D ψ w := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((sparse_mult _).mul (base_mult ψ)) _ (fromLocal_mult _)).mpr
  intro p k hp
  change (sparse (alpha M D ψ w) * base ψ) (p ^ k) =
    fromLocal (targetLocal M D ψ w) (p ^ k)
  rw [fromLocal_pow _ (by intro p; simp [targetLocal]) hp]
  by_cases hk : k = 0
  · simp [hk, targetLocal, OwnerSqPins.multPin.1]
  rw [sparse_mul_base_pow ψ _ hp hk]
  simp only [targetLocal, hk, ite_false]
  have he0 := ell_pos p
  by_cases hd : ell p ∣ k
  · have he : ell p ≤ k := Nat.le_of_dvd (by omega) hd
    have hpow : ψ p ^ ell p * ψ p ^ (k - ell p) = ψ p ^ k := by
      rw [← pow_add, Nat.add_sub_of_le he]
    simp only [hd, ite_true]
    by_cases hpD : p ∣ D
    · simp only [alpha, hpD, ite_true, neg_mul, hpow, add_neg_cancel]
    · simp only [hpD, ite_false, base_pow ψ hp, hd, ite_true, alpha]
      by_cases ha : active M r w p
      · rw [if_pos ha, multiplier_eq hM ha]
        calc
          ψ p ^ k + ψ p ^ ell p / ((p : ℂ) - 2) * ψ p ^ (k - ell p)
            = ψ p ^ k + (ψ p ^ ell p * ψ p ^ (k - ell p)) / ((p : ℂ) - 2) := by ring
          _ = ψ p ^ k * (1 + 1 / ((p : ℂ) - 2)) := by rw [hpow]; ring
      · simp [ha, multiplier]
  · simp [hd, base_pow ψ hp]

theorem outside_apply {r : ℕ} (M D : ℕ) (ψ : DirichletCharacter ℂ r) (w : ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    outside M D ψ w n = if ∀ p ∈ n.primeFactors, ¬ p ∣ D then
      base ψ n * ∏ p ∈ n.primeFactors, multiplier M r w p else 0 := by
  simp only [outside, fromLocal, af_apply hn]
  by_cases hD : ∀ p ∈ n.primeFactors, ¬ p ∣ D
  · rw [if_pos hD]
    have he : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := by
      intro p hp; simpa [← Nat.support_factorization] using hp
    calc
      _ = ∏ p ∈ n.primeFactors, base ψ (p ^ n.factorization p) * multiplier M r w p := by
        apply prod_congr rfl
        intro p hp
        simp [targetLocal, he p hp, hD p hp]
      _ = _ := by
        rw [prod_mul_distrib]
        congr 1
        exact ((base_mult ψ).multiplicative_factorization _ hn).symm
  · rw [if_neg hD]
    push_neg at hD
    obtain ⟨p, hp, hpD⟩ := hD
    apply prod_eq_zero hp
    have he : n.factorization p ≠ 0 := by simpa [← Nat.support_factorization] using hp
    simp [targetLocal, he, hpD]

end SqConv1436
