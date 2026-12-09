import SharpLogLower
import SharpLogArith
import SelbergPackBridge

/-!
# Selberg sieve upper bound on `∑_{q ∈ (X/2, X], A_q > 0} B_q` (Proposition 4, second sentence)

For `1 ≤ m1, m2 < 2 M`, let `T(m1, m2)` count primes `q ∈ (X/2, X]` with `m1 q - ν` prime and
`P^-(m2 q - ν) > w`. Using Mellendijk's Selberg sieve (`SelbergPackBridge.fundamental`) via the
divisor-tag representation on `support = P.divisors` at level `z^2 = X^{2/5}`:
- `|rem d| ≤ 3^{ω(d)}` for all `d ∣ P`, so `remSum ≤ z^2 (1 + log(z^2))^9 ≤ X^{1/2}`;
- `selbergBoundingSum ≥ c_G (φ(K)/K)^3 (log 2v) (log X)^2` via the squarefree/squarefull
 factorization and `SharpLogArith.sum_tau3_squarefull_le` + `coprime_harmonic_ge`;
- Summing over `m1, m2 < 2M` using `SharpLogArith.sum_F_le` and `sum_F_triple_le` gives
 `∑_{q ∈ Qint X, A_q > 0} B_q ≤ C2(ν) (x / L^{3/2} + M x / L^2)`.
-/

namespace SharpLogUpper

open Finset Filter SharpLogLower SharpLogArith Classical
open scoped ArithmeticFunction.omega

/-- Primes `q ∈ (X/2, X]` with `m1 q - ν` prime and `P^-(m2 q - ν) > w`. -/
noncomputable def Tset (ν : ℤ) (X w : ℝ) (m1 m2 : ℕ) : Finset ℕ :=
  (Qint X).filter (fun q =>
    (shiftM m1 ν q).Prime ∧ ∀ p ∈ (shiftM m2 ν q).primeFactors, w < (p : ℝ))

/-- Modulus `K` of excluded small primes for the pair `(m1, m2)`. -/
def Kval (ν : ℤ) (m1 m2 : ℕ) : ℕ :=
  if m1 = m2 then 6 * m1 * ν.natAbs
  else 6 * m1 * m2 * Int.natAbs ((m1 : ℤ) - (m2 : ℤ)) * ν.natAbs

/-- Cutoff `v`: `1` on the diagonal `m1 = m2`, `w` off the diagonal. -/
def vval (w : ℝ) (m1 m2 : ℕ) : ℝ :=
  if m1 = m2 then 1 else w

/-- Local sieve density numerator `ρ(r) = 3` for `r ≤ v` and `2` otherwise. -/
noncomputable def rho (v : ℝ) (r : ℕ) : ℝ :=
  if (r : ℝ) ≤ v then 3 else 2

/-- Multiplicative local density `ν(n) = ∏_{p ∣ n} ρ(p) / p` (on positive `n`). -/
noncomputable def nuFn (v : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, (rho v p / (p : ℝ)), by simp⟩

lemma nuFn_isMultiplicative (v : ℝ) : (nuFn v).IsMultiplicative := by
  refine ⟨by simp [nuFn], ?_⟩
  intro a b hcop
  by_cases ha : a = 0
  · subst ha; simp [nuFn]
  by_cases hb : b = 0
  · subst hb; simp [nuFn]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [nuFn, ArithmeticFunction.coe_mk, ite_eq_right ha, ite_eq_right hb, ite_eq_right hab]
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]

/-- Sifting primes `r < z` not dividing `K`. -/
noncomputable def sievePrimes (K : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range ⌈z⌉₊).filter (fun r => r.Prime ∧ ¬ r ∣ K)

/-- Product `P` of all sifting primes. -/
noncomputable def Pval (K : ℕ) (z : ℝ) : ℕ := ∏ r ∈ sievePrimes K z, r

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq]
    have hqP := hS q (mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ S, p) :=
      Nat.Coprime.prod_right (fun p hp =>
        (Nat.coprime_primes hqP (hS' p hp)).mpr (fun heq => hq (heq ▸ hp)))
    exact (Nat.squarefree_mul hcop).mpr ⟨hqP.squarefree, ih hS'⟩

lemma Pval_squarefree (K : ℕ) (z : ℝ) : Squarefree (Pval K z) :=
  squarefree_prod_primes _ (fun _ hr => (mem_filter.mp hr).2.1)

lemma Pval_primeFactors (K : ℕ) (z : ℝ) : (Pval K z).primeFactors = sievePrimes K z :=
  primeFactors_prod_of_primes (fun _ hr => (mem_filter.mp hr).2.1)

lemma prime_dvd_Pval_iff {K p : ℕ} {z : ℝ} (hp : p.Prime) :
    p ∣ Pval K z ↔ p ∈ sievePrimes K z := by
  rw [← Pval_primeFactors K z, Nat.mem_primeFactors]
  exact ⟨fun h => ⟨hp, h, (Pval_squarefree K z).ne_zero⟩, fun h => h.2.1⟩

lemma mem_sievePrimes_ge_five {K r : ℕ} {z : ℝ} (h6 : 6 ∣ K) (hr : r ∈ sievePrimes K z) :
    5 ≤ r := by
  obtain ⟨_, hrP, hrK⟩ := mem_filter.mp hr
  have h2 : r ≠ 2 := fun h => hrK (h ▸ (show 2 ∣ 6 by decide).trans h6)
  have h3 : r ≠ 3 := fun h => hrK (h ▸ (show 3 ∣ 6 by decide).trans h6)
  have h4 : r ≠ 4 := fun h => by subst h; norm_num at hrP
  have := hrP.two_le
  omega

/-- Excluded congruence predicate modulo a prime `r`. -/
def Bad (ν : ℤ) (v : ℝ) (m1 m2 r q : ℕ) : Prop :=
  (r : ℤ) ∣ (q : ℤ) ∨ (r : ℤ) ∣ ((m1 : ℤ) * (q : ℤ) - ν) ∨
    ((r : ℝ) ≤ v ∧ (r : ℤ) ∣ ((m2 : ℤ) * (q : ℤ) - ν))

lemma Bad_mod_iff (ν : ℤ) (v : ℝ) (m1 m2 r q : ℕ) :
    Bad ν v m1 m2 r q ↔ Bad ν v m1 m2 r (q % r) := by
  have hmod : (r : ℤ) ∣ (q : ℤ) - ((q % r : ℕ) : ℤ) := by
    refine ⟨(q / r : ℕ), ?_⟩
    have hdiv := Nat.div_add_mod q r
    have hZ : ((r : ℤ) * (q / r : ℕ) + ((q % r : ℕ) : ℤ)) = (q : ℤ) := by exact_mod_cast hdiv
    linarith
  have hd1 : (r : ℤ) ∣ (q : ℤ) ↔ (r : ℤ) ∣ ((q % r : ℕ) : ℤ) := by
    constructor
    · intro h; convert dvd_sub h hmod using 1; ring
    · intro h; convert dvd_add h hmod using 1; ring
  have hd2 : ∀ m : ℕ, (r : ℤ) ∣ ((m : ℤ) * (q : ℤ) - ν) ↔
      (r : ℤ) ∣ ((m : ℤ) * ((q % r : ℕ) : ℤ) - ν) := by
    intro m
    have hm : (r : ℤ) ∣ ((m : ℤ) * (q : ℤ) - ν) - ((m : ℤ) * ((q % r : ℕ) : ℤ) - ν) := by
      have : ((m : ℤ) * (q : ℤ) - ν) - ((m : ℤ) * ((q % r : ℕ) : ℤ) - ν) =
          (m : ℤ) * ((q : ℤ) - ((q % r : ℕ) : ℤ)) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hmod _
    constructor
    · intro h; convert dvd_sub h hm using 1; ring
    · intro h; convert dvd_add h hm using 1; ring
  simp only [Bad, hd1, hd2]

/-- Exactly `ρ(r)` residue classes modulo `r` satisfy `Bad` for every sifting prime `r`. -/
lemma card_bad_mod_prime {ν : ℤ} (_hν : ν ≠ 0) {w z : ℝ} {m1 m2 r : ℕ}
    (_hm1 : 1 ≤ m1) (_hm2 : 1 ≤ m2)
    (hr : r ∈ sievePrimes (Kval ν m1 m2) z) :
    (((range r).filter (fun c => Bad ν (vval w m1 m2) m1 m2 r c)).card : ℝ) =
      rho (vval w m1 m2) r := by
  have h6K : 6 ∣ Kval ν m1 m2 := by
    unfold Kval; split_ifs
    · exact dvd_mul_of_dvd_left (dvd_mul_right 6 m1) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 6 m1) _) _) _
  have hrP : r.Prime := (mem_filter.mp hr).2.1
  have hrK : ¬ r ∣ Kval ν m1 m2 := (mem_filter.mp hr).2.2
  have hr5 : 5 ≤ r := mem_sievePrimes_ge_five h6K hr
  have : Fact r.Prime := ⟨hrP⟩
  have hrm1 : ¬ r ∣ m1 := fun h => hrK (by
    unfold Kval; split_ifs
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 6) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 6) _) _) _)
  have hrm2 : ¬ r ∣ m2 := fun h => hrK (by
    unfold Kval; split_ifs with heq
    · subst heq; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 6) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hrν : ¬ r ∣ ν.natAbs := fun h => hrK (by
    unfold Kval; split_ifs <;> exact dvd_mul_of_dvd_right h _)
  have hrνZ : ¬ (r : ℤ) ∣ ν := fun h => hrν (Int.natCast_dvd.mp h)
  have hm1_ne : ((m1 : ℕ) : ZMod r) ≠ 0 := by
    intro h; exact hrm1 ((ZMod.natCast_eq_zero_iff m1 r).mp h)
  have hm2_ne : ((m2 : ℕ) : ZMod r) ≠ 0 := by
    intro h; exact hrm2 ((ZMod.natCast_eq_zero_iff m2 r).mp h)
  have hν_ne : (ν : ZMod r) ≠ 0 := by
    intro h; exact hrνZ ((ZMod.intCast_zmod_eq_zero_iff_dvd ν r).mp h)
  let c1 : ℕ := ((ν : ZMod r) * ((m1 : ℕ) : ZMod r)⁻¹).val
  have hc1_lt : c1 < r := ZMod.val_lt _
  have hc1_ne0 : c1 ≠ 0 := by
    intro h0
    have hz : ((ν : ZMod r) * ((m1 : ℕ) : ZMod r)⁻¹) = 0 := by
      rw [← ZMod.natCast_zmod_val ((ν : ZMod r) * ((m1 : ℕ) : ZMod r)⁻¹)]
      change ((c1 : ℕ) : ZMod r) = 0; simp [h0]
    exact hν_ne (by rcases mul_eq_zero.mp hz with h | h; exact h; exact (inv_ne_zero hm1_ne h).elim)
  have hlin : ∀ (m c : ℕ), ((m : ℕ) : ZMod r) ≠ 0 → c < r →
      ((r : ℤ) ∣ ((m : ℤ) * (c : ℤ) - ν) ↔ c = ((ν : ZMod r) * ((m : ℕ) : ZMod r)⁻¹).val) := by
    intro m c hm_ne hcr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    constructor
    · intro h
      have heq : (c : ZMod r) = (ν : ZMod r) * ((m : ℕ) : ZMod r)⁻¹ := by
        calc (c : ZMod r) = ((m : ℕ) : ZMod r) * (c : ZMod r) * ((m : ℕ) : ZMod r)⁻¹ := by
              rw [mul_comm ((m : ℕ) : ZMod r), mul_assoc, mul_inv_cancel₀ hm_ne, mul_one]
          _ = (ν : ZMod r) * ((m : ℕ) : ZMod r)⁻¹ := by rw [h]
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hcr] at hv
    · intro h
      rw [h, ZMod.natCast_zmod_val]
      rw [mul_comm ((ν : ZMod r)), ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  by_cases hrv : (r : ℝ) ≤ vval w m1 m2
  · have hne : m1 ≠ m2 := by
      intro heq; subst heq
      unfold vval at hrv; rw [ite_eq_left rfl] at hrv
      have : (5 : ℝ) ≤ r := by exact_mod_cast hr5
      linarith
    have hrdiff : ¬ r ∣ Int.natAbs ((m1 : ℤ) - (m2 : ℤ)) := fun h => hrK (by
      unfold Kval; rw [ite_eq_right hne]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    let c2 : ℕ := ((ν : ZMod r) * ((m2 : ℕ) : ZMod r)⁻¹).val
    have hc2_lt : c2 < r := ZMod.val_lt _
    have hc2_ne0 : c2 ≠ 0 := by
      intro h0
      have hz : ((ν : ZMod r) * ((m2 : ℕ) : ZMod r)⁻¹) = 0 := by
        rw [← ZMod.natCast_zmod_val ((ν : ZMod r) * ((m2 : ℕ) : ZMod r)⁻¹)]
        change ((c2 : ℕ) : ZMod r) = 0; simp [h0]
      exact hν_ne (by rcases mul_eq_zero.mp hz with h | h; exact h; exact (inv_ne_zero hm2_ne h).elim)
    have hc12 : c1 ≠ c2 := by
      intro heq
      have hZ : ((ν : ZMod r) * ((m1 : ℕ) : ZMod r)⁻¹) = ((ν : ZMod r) * ((m2 : ℕ) : ZMod r)⁻¹) := by
        rw [← ZMod.natCast_zmod_val ((ν : ZMod r) * ((m1 : ℕ) : ZMod r)⁻¹),
            ← ZMod.natCast_zmod_val ((ν : ZMod r) * ((m2 : ℕ) : ZMod r)⁻¹)]
        exact congrArg (fun k : ℕ => (k : ZMod r)) heq
      have hinv : ((m1 : ℕ) : ZMod r)⁻¹ = ((m2 : ℕ) : ZMod r)⁻¹ := mul_left_cancel₀ hν_ne hZ
      have hm_eq : ((m1 : ℕ) : ZMod r) = ((m2 : ℕ) : ZMod r) := inv_injective hinv
      have hsub0 : (((m1 : ℤ) - (m2 : ℤ) : ℤ) : ZMod r) = 0 := by
        push_cast; exact sub_eq_zero.mpr hm_eq
      have hdvdZ : (r : ℤ) ∣ ((m1 : ℤ) - (m2 : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp hsub0
      exact hrdiff (Int.natCast_dvd.mp hdvdZ)
    have hset : (Finset.range r).filter (fun c => Bad ν (vval w m1 m2) m1 m2 r c) = ({0, c1, c2} : Finset ℕ) := by
      apply Finset.ext
      intro c
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      unfold Bad
      constructor
      · rintro ⟨hcr, h0 | h1 | ⟨_, h2⟩⟩
        · left
          have hd : r ∣ c := Int.natCast_dvd_natCast.mp h0
          exact Nat.eq_zero_of_dvd_of_lt hd hcr
        · right; left; exact (hlin m1 c hm1_ne hcr).mp h1
        · right; right; exact (hlin m2 c hm2_ne hcr).mp h2
      · rintro (rfl | rfl | rfl)
        · exact ⟨hrP.pos, Or.inl (dvd_zero _)⟩
        · exact ⟨hc1_lt, Or.inr (Or.inl ((hlin m1 c1 hm1_ne hc1_lt).mpr rfl))⟩
        · exact ⟨hc2_lt, Or.inr (Or.inr ⟨hrv, (hlin m2 c2 hm2_ne hc2_lt).mpr rfl⟩)⟩
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · unfold rho; rw [ite_eq_left hrv]; norm_num
    · simp [hc12]
    · simp [hc1_ne0.symm, hc2_ne0.symm]
  · have hset : (Finset.range r).filter (fun c => Bad ν (vval w m1 m2) m1 m2 r c) = ({0, c1} : Finset ℕ) := by
      apply Finset.ext
      intro c
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      unfold Bad
      constructor
      · rintro ⟨hcr, h0 | h1 | ⟨hle, _⟩⟩
        · left
          have hd : r ∣ c := Int.natCast_dvd_natCast.mp h0
          exact Nat.eq_zero_of_dvd_of_lt hd hcr
        · right; exact (hlin m1 c hm1_ne hcr).mp h1
        · exact (hrv hle).elim
      · rintro (rfl | rfl)
        · exact ⟨hrP.pos, Or.inl (dvd_zero _)⟩
        · exact ⟨hc1_lt, Or.inr (Or.inl ((hlin m1 c1 hm1_ne hc1_lt).mpr rfl))⟩
    rw [hset, Finset.card_insert_of_notMem, Finset.card_singleton]
    · unfold rho; rw [ite_eq_right hrv]; norm_num
    · simp [hc1_ne0.symm]

/-- CRT residue count modulo `d = ∏ r ∈ S, r` for any subset `S ⊆ sievePrimes K z`. -/
lemma card_bad_mod_dvd {ν : ℤ} (hν : ν ≠ 0) {w z : ℝ} {m1 m2 d : ℕ}
    (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (hd : d ∣ Pval (Kval ν m1 m2) z) :
    (((range d).filter (fun c => ∀ r ∈ d.primeFactors, Bad ν (vval w m1 m2) m1 m2 r c)).card : ℝ) =
      ∏ r ∈ d.primeFactors, rho (vval w m1 m2) r := by
  classical
  have hPsq : Squarefree (Pval (Kval ν m1 m2) z) := Pval_squarefree _ _
  have hdSq : Squarefree d := hPsq.squarefree_of_dvd hd
  have hsub : d.primeFactors ⊆ sievePrimes (Kval ν m1 m2) z := by
    rw [← Pval_primeFactors]
    exact Nat.primeFactors_mono hd hPsq.ne_zero
  -- Prove for arbitrary `S ⊆ sievePrimes` with `d = ∏ r ∈ S, r`.
  have hgen : ∀ S : Finset ℕ, S ⊆ sievePrimes (Kval ν m1 m2) z →
      let m := ∏ r ∈ S, r
      (((range m).filter (fun c => ∀ r ∈ S, Bad ν (vval w m1 m2) m1 m2 r c)).card : ℝ) =
        ∏ r ∈ S, rho (vval w m1 m2) r := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simp
    | @insert q S hq ih =>
      have hqS : q ∈ sievePrimes (Kval ν m1 m2) z := hS (mem_insert_self q S)
      have hS' : S ⊆ sievePrimes (Kval ν m1 m2) z := fun r hr => hS (mem_insert_of_mem hr)
      have hqP : q.Prime := (mem_filter.mp hqS).2.1
      let m' := ∏ r ∈ S, r
      have hm'_pos : 0 < m' := Finset.prod_pos (fun r hr => (mem_filter.mp (hS' hr)).2.1.pos)
      have hcop : Nat.Coprime q m' :=
        Nat.Coprime.prod_right (fun r hr =>
          (Nat.coprime_primes hqP (mem_filter.mp (hS' hr)).2.1).mpr (fun heq => hq (heq ▸ hr)))
      have hcard_mul :
          ((range (q * m')).filter (fun c => ∀ r ∈ insert q S, Bad ν (vval w m1 m2) m1 m2 r c)).card =
          ((range q).filter (fun c => Bad ν (vval w m1 m2) m1 m2 q c)).card *
          ((range m').filter (fun c => ∀ r ∈ S, Bad ν (vval w m1 m2) m1 m2 r c)).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun c _ => (c % q, c % m')) ?_ ?_ ?_
        · intro c hc
          obtain ⟨_, hbad⟩ := mem_filter.mp hc
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt c hqP.pos), ?_⟩,
            mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt c hm'_pos), ?_⟩⟩
          · exact (Bad_mod_iff _ _ _ _ q c).mp (hbad q (mem_insert_self q S))
          · intro r hr
            have hrdvd : r ∣ m' := Finset.dvd_prod_of_mem _ hr
            have hmod : (c % m') % r = c % r := Nat.mod_mod_of_dvd c hrdvd
            rw [Bad_mod_iff, hmod, ← Bad_mod_iff]
            exact hbad r (mem_insert_of_mem hr)
        · intro c1 hc1 c2 hc2 heq
          have h1 : c1 < q * m' := mem_range.mp (mem_filter.mp hc1).1
          have h2 : c2 < q * m' := mem_range.mp (mem_filter.mp hc2).1
          have hmq : c1 ≡ c2 [MOD q] := congrArg Prod.fst heq
          have hmm : c1 ≡ c2 [MOD m'] := congrArg Prod.snd heq
          have hmul : c1 ≡ c2 [MOD q * m'] :=
            (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmq, hmm⟩
          change c1 % (q * m') = c2 % (q * m') at hmul
          rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmul
        · intro ⟨a, b⟩ hab
          obtain ⟨ha, hb⟩ := mem_product.mp hab
          obtain ⟨haR, haBad⟩ := mem_filter.mp ha
          obtain ⟨hbR, hbBad⟩ := mem_filter.mp hb
          have ha_lt : a < q := mem_range.mp haR
          have hb_lt : b < m' := mem_range.mp hbR
          obtain ⟨c, hca, hcb⟩ := Nat.chineseRemainder hcop a b
          let c' : ℕ := c % (q * m')
          have hc'q : c' % q = a := by
            calc c' % q = c % q := Nat.mod_mod_of_dvd c (dvd_mul_right q m')
              _ = a % q := hca
              _ = a := Nat.mod_eq_of_lt ha_lt
          have hc'm : c' % m' = b := by
            calc c' % m' = c % m' := Nat.mod_mod_of_dvd c (dvd_mul_left m' q)
              _ = b % m' := hcb
              _ = b := Nat.mod_eq_of_lt hb_lt
          refine ⟨c', mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt c (Nat.mul_pos hqP.pos hm'_pos)), ?_⟩,
            Prod.ext hc'q hc'm⟩
          intro r hr
          rcases mem_insert.mp hr with rfl | hrS
          · rw [Bad_mod_iff, hc'q]; exact haBad
          · have hrdvd : r ∣ m' := Finset.dvd_prod_of_mem _ hrS
            have hmod : c' % r = b % r := by rw [← hc'm, Nat.mod_mod_of_dvd c' hrdvd]
            rw [Bad_mod_iff, hmod, ← Bad_mod_iff]
            exact hbBad r hrS
      change (((range (∏ r ∈ insert q S, r)).filter _).card : ℝ) = _
      rw [Finset.prod_insert hq, Finset.prod_insert hq]
      change (((range (q * m')).filter _).card : ℝ) = _
      rw [hcard_mul, Nat.cast_mul, card_bad_mod_prime hν hm1 hm2 hqS, ih hS']
  have hrec := hgen d.primeFactors hsub
  rwa [Nat.prod_primeFactors_of_squarefree hdSq] at hrec

/-- Divisor-tag map `tag(q) = ∏_{r ∈ sievePrimes, Bad r q} r`. -/
noncomputable def tag (ν : ℤ) (v : ℝ) (m1 m2 K : ℕ) (z : ℝ) (q : ℕ) : ℕ :=
  ∏ r ∈ (sievePrimes K z).filter (fun r => Bad ν v m1 m2 r q), r

lemma tag_mem_divisors (ν : ℤ) (v : ℝ) (m1 m2 K : ℕ) (z : ℝ) (q : ℕ) :
    tag ν v m1 m2 K z q ∈ (Pval K z).divisors := by
  refine Nat.mem_divisors.mpr ⟨?_, (Pval_squarefree K z).ne_zero⟩
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma dvd_tag_iff {ν : ℤ} {v z : ℝ} {m1 m2 K d q : ℕ}
    (hd : d ∣ Pval K z) :
    d ∣ tag ν v m1 m2 K z q ↔ ∀ r ∈ d.primeFactors, Bad ν v m1 m2 r q := by
  classical
  have hPsq : Squarefree (Pval K z) := Pval_squarefree K z
  have hdSq : Squarefree d := hPsq.squarefree_of_dvd hd
  have htag_pf : (tag ν v m1 m2 K z q).primeFactors =
      (sievePrimes K z).filter (fun r => Bad ν v m1 m2 r q) :=
    primeFactors_prod_of_primes (fun r hr => (mem_filter.mp (mem_filter.mp hr).1).2.1)
  have htag_ne : tag ν v m1 m2 K z q ≠ 0 :=
    (Finset.prod_pos (fun r hr => (mem_filter.mp (mem_filter.mp hr).1).2.1.pos)).ne'
  constructor
  · intro hdt r hr
    have hr_in : r ∈ (tag ν v m1 m2 K z q).primeFactors :=
      Nat.primeFactors_mono hdt htag_ne hr
    rw [htag_pf] at hr_in
    exact (mem_filter.mp hr_in).2
  · intro hbad
    have hsub : d.primeFactors ⊆ (sievePrimes K z).filter (fun r => Bad ν v m1 m2 r q) := by
      intro r hr
      have hrP : r ∈ sievePrimes K z := by
        rw [← Pval_primeFactors]
        exact Nat.primeFactors_mono hd hPsq.ne_zero hr
      exact mem_filter.mpr ⟨hrP, hbad r hr⟩
    rw [← Nat.prod_primeFactors_of_squarefree hdSq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

/-- Construct the `SelbergPack.SelbergSieve` for the pair `(m1, m2)` on `I = Ioc ⌊X/2⌋₊ ⌊X⌋₊`. -/
noncomputable def mkSieve (ν : ℤ) (w X z : ℝ) (m1 m2 : ℕ)
    (h6 : 6 ∣ Kval ν m1 m2) (hz1 : 1 ≤ z) : SelbergPack.SelbergSieve := by
  classical
  let K := Kval ν m1 m2
  let v := vval w m1 m2
  let I := Ioc ⌊X / 2⌋₊ ⌊X⌋₊
  exact
    { support := (Pval K z).divisors
      prodPrimes := Pval K z
      prodPrimes_squarefree := Pval_squarefree K z
      weights := fun d => ((I.filter (fun q => tag ν v m1 m2 K z q = d)).card : ℝ)
      weights_nonneg := fun _ => Nat.cast_nonneg _
      totalMass := (I.card : ℝ)
      nu := nuFn v
      nu_mult := nuFn_isMultiplicative v
      nu_pos_of_prime := fun p hp hpd => by
        simp only [nuFn, ArithmeticFunction.coe_mk, ite_eq_right hp.ne_zero, hp.primeFactors,
          Finset.prod_singleton]
        have hpos : 0 < rho v p := by unfold rho; split_ifs <;> norm_num
        exact div_pos hpos (by exact_mod_cast hp.pos)
      nu_lt_one_of_prime := fun p hp hpd => by
        simp only [nuFn, ArithmeticFunction.coe_mk, ite_eq_right hp.ne_zero, hp.primeFactors,
          Finset.prod_singleton]
        have hp5 : 5 ≤ p := mem_sievePrimes_ge_five h6 ((prime_dvd_Pval_iff hp).mp hpd)
        have hpr : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        have hle : rho v p ≤ 3 := by unfold rho; split_ifs <;> norm_num
        exact (div_lt_one (by linarith)).mpr (by linarith)
      level := z ^ 2
      one_le_level := one_le_pow₀ hz1 }

/-- `Tset ν X w m1 m2` is bounded by `(mkSieve ...).siftedSum` once `X/2 > z` and `X/2 > |ν| + z`. -/
lemma Tset_le_siftedSum {ν : ℤ} {w X z : ℝ} {m1 m2 : ℕ}
    (hm1 : 1 ≤ m1) (h6 : 6 ∣ Kval ν m1 m2) (hz1 : 1 ≤ z)
    (hX_big : z + (ν.natAbs : ℝ) < X / 2) :
    ((Tset ν X w m1 m2).card : ℝ) ≤ (mkSieve ν w X z m1 m2 h6 hz1).siftedSum := by
  classical
  let K := Kval ν m1 m2
  let v := vval w m1 m2
  let I := Ioc ⌊X / 2⌋₊ ⌊X⌋₊
  let s := mkSieve ν w X z m1 m2 h6 hz1
  have h1mem : 1 ∈ s.support := Nat.one_mem_divisors.mpr (Pval_squarefree K z).ne_zero
  have hsift : s.siftedSum = s.weights 1 := by
    unfold SelbergPack.Sieve.siftedSum
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d hd hd1
      have hdP : d ∣ Pval K z := (Nat.mem_divisors.mp hd).1
      have hnotcop : ¬ Nat.Coprime s.prodPrimes d := by
        intro hc
        have hdP' : d ∣ s.prodPrimes := hdP
        have : d ∣ 1 := by
          have := Nat.dvd_gcd hdP' dvd_rfl
          rwa [hc] at this
        exact hd1 (Nat.dvd_one.mp this)
      rw [ite_eq_right hnotcop]
    · intro h; exact (h h1mem).elim
  change ((Tset ν X w m1 m2).card : ℝ) ≤ s.siftedSum
  rw [hsift]
  dsimp [s, mkSieve]
  have hsub : Tset ν X w m1 m2 ⊆ I.filter (fun q => tag ν v m1 m2 K z q = 1) := by
    intro q hq
    obtain ⟨hqQ, hprime1, hrough2⟩ := mem_filter.mp hq
    obtain ⟨hqP, hqlo, hqhi⟩ := mem_Qint.mp hqQ
    have hqI : q ∈ I := by
      refine mem_Ioc.mpr ⟨?_, ?_⟩
      · exact (Nat.floor_lt (by linarith)).mpr hqlo
      · exact (Nat.le_floor_iff (by linarith)).mpr hqhi
    refine mem_filter.mpr ⟨hqI, ?_⟩
    unfold tag
    apply Finset.prod_eq_one
    intro r hr
    obtain ⟨hrS, hbad⟩ := mem_filter.mp hr
    obtain ⟨hrLt, hrP, hrK⟩ := mem_filter.mp hrS
    have hr_lt_z : (r : ℝ) < z := Nat.lt_ceil.mp (mem_range.mp hrLt)
    have hq_gt_r : r < q := by
      have : (r : ℝ) < (q : ℝ) := by linarith
      exact_mod_cast this
    exfalso
    rcases hbad with hrq | hrm1 | ⟨hrv, hrm2⟩
    · have hd : r ∣ q := Int.natCast_dvd_natCast.mp hrq
      have := (hqP.eq_one_or_self_of_dvd r hd).resolve_left hrP.ne_one
      omega
    · have hpos1 : (r : ℤ) < (m1 : ℤ) * (q : ℤ) - ν := by
        have h1 : (1 : ℤ) ≤ (m1 : ℤ) := by exact_mod_cast hm1
        have h2 : (r : ℝ) + (ν.natAbs : ℝ) < (q : ℝ) := by linarith
        have h3 : (r : ℤ) + (ν.natAbs : ℤ) < (q : ℤ) := by exact_mod_cast h2
        have h4 : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
        nlinarith [hqP.pos]
      have hcast1 : ((shiftM m1 ν q : ℕ) : ℤ) = (m1 : ℤ) * (q : ℤ) - ν :=
        Int.toNat_of_nonneg (by omega)
      have hd1 : r ∣ shiftM m1 ν q := by
        rw [← Int.natCast_dvd_natCast, hcast1]; exact hrm1
      have heq1 := (hprime1.eq_one_or_self_of_dvd r hd1).resolve_left hrP.ne_one
      omega
    · have hr5 : 5 ≤ r := mem_sievePrimes_ge_five h6 hrS
      have hne : m1 ≠ m2 := by
        intro heq; subst heq
        dsimp [v] at hrv; unfold vval at hrv; rw [ite_eq_left rfl] at hrv
        have : (5 : ℝ) ≤ r := by exact_mod_cast hr5
        linarith
      have hvw : v = w := by dsimp [v]; unfold vval; rw [ite_eq_right hne]
      have hpos2 : (0 : ℤ) < (m2 : ℤ) * (q : ℤ) - ν := by
        have h2_ge : 1 ≤ m2 := by
          -- Derive `1 ≤ m2` from `¬ r ∣ Kval ν m1 m2`: if `m2 = 0`, `Kval = 0`, contradicting `¬ r ∣ Kval`!
          by_contra hm0; push Not at hm0
          have hm20 : m2 = 0 := by omega
          subst hm20
          have hK0 : K = 0 := by dsimp [K]; unfold Kval; rw [ite_eq_right hne]; ring
          exact hrK (hK0 ▸ dvd_zero r)
        have h1 : (1 : ℤ) ≤ (m2 : ℤ) := by exact_mod_cast h2_ge
        have h2 : (ν.natAbs : ℝ) < (q : ℝ) := by linarith
        have h3 : (ν.natAbs : ℤ) < (q : ℤ) := by exact_mod_cast h2
        have h4 : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
        nlinarith [hqP.pos]
      have hcast2 : ((shiftM m2 ν q : ℕ) : ℤ) = (m2 : ℤ) * (q : ℤ) - ν :=
        Int.toNat_of_nonneg hpos2.le
      have hd2 : r ∣ shiftM m2 ν q := by
        rw [← Int.natCast_dvd_natCast, hcast2]; exact hrm2
      have hne2 : shiftM m2 ν q ≠ 0 := by omega
      have hgt := hrough2 r (Nat.mem_primeFactors.mpr ⟨hrP, hd2, hne2⟩)
      rw [hvw] at hrv
      linarith
  exact_mod_cast Finset.card_le_card hsub

/-- Remainder bound `|s.rem d| ≤ 3^{ω(d)}` for every `d ∣ Pval K z`. -/
lemma rem_abs_le {ν : ℤ} (hν : ν ≠ 0) {w X z : ℝ} {m1 m2 d : ℕ}
    (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (h6 : 6 ∣ Kval ν m1 m2) (hz1 : 1 ≤ z) (hX0 : 0 ≤ X)
    (hd : d ∣ Pval (Kval ν m1 m2) z) :
    |(mkSieve ν w X z m1 m2 h6 hz1).rem d| ≤ (3 : ℝ) ^ (ω d) := by
  classical
  let K := Kval ν m1 m2
  let v := vval w m1 m2
  let I := Ioc ⌊X / 2⌋₊ ⌊X⌋₊
  let s := mkSieve ν w X z m1 m2 h6 hz1
  have hPsq : Squarefree (Pval K z) := Pval_squarefree K z
  have hdSq : Squarefree d := hPsq.squarefree_of_dvd hd
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hdSq.ne_zero
  -- 1. Identify `s.multSum d` with `#{q ∈ I : ∀ r ∈ d.primeFactors, Bad r q}`.
  have hmult : s.multSum d =
      ((I.filter (fun q => ∀ r ∈ d.primeFactors, Bad ν v m1 m2 r q)).card : ℝ) := by
    unfold SelbergPack.Sieve.multSum
    dsimp [s, mkSieve]
    have hsum1 : (∑ n ∈ (Pval K z).divisors,
        if d ∣ n then ((I.filter (fun q => tag ν v m1 m2 K z q = n)).card : ℝ) else 0) =
        ∑ q ∈ I, if d ∣ tag ν v m1 m2 K z q then (1 : ℝ) else 0 := by
      have hcard_sum : ∀ n ∈ (Pval K z).divisors,
          (if d ∣ n then ((I.filter (fun q => tag ν v m1 m2 K z q = n)).card : ℝ) else 0) =
          ∑ q ∈ I, if tag ν v m1 m2 K z q = n ∧ d ∣ n then (1 : ℝ) else 0 := by
        intro n _
        by_cases hdn : d ∣ n
        · rw [ite_eq_left hdn]
          simp only [hdn, and_true, Finset.sum_boole]
        · rw [ite_eq_right hdn]
          simp only [hdn, and_false, ite_false, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hcard_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_eq_single (tag ν v m1 m2 K z q)]
      · simp
      · intro n _ hne; rw [ite_eq_right (fun h => hne h.1.symm)]
      · intro hnot; exact (hnot (tag_mem_divisors ν v m1 m2 K z q)).elim
    rw [hsum1, Finset.sum_boole]
    congr 2
    ext q
    simp only [mem_filter]
    exact ⟨fun ⟨hq, h⟩ => ⟨hq, (dvd_tag_iff hd).mp h⟩, fun ⟨hq, h⟩ => ⟨hq, (dvd_tag_iff hd).mpr h⟩⟩
  -- 2. Partition `I.filter (∀ r ∣ d, Bad r q)` by residue `c = q % d ∈ E_d`.
  let Ed := (range d).filter (fun c => ∀ r ∈ d.primeFactors, Bad ν v m1 m2 r c)
  have hpart : ((I.filter (fun q => ∀ r ∈ d.primeFactors, Bad ν v m1 m2 r q)).card : ℝ) =
      ∑ c ∈ Ed, ((I.filter (fun q => q % d = c)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1
      ext q
      simp only [mem_filter, mem_biUnion, Ed, mem_range]
      constructor
      · rintro ⟨hqI, hbad⟩
        refine ⟨q % d, ⟨Nat.mod_lt q hd_pos, fun r hr => ?_⟩, hqI, rfl⟩
        have hmod : (q % d) % r = q % r := Nat.mod_mod_of_dvd q (Nat.dvd_of_mem_primeFactors hr)
        rw [Bad_mod_iff, hmod, ← Bad_mod_iff]
        exact hbad r hr
      · rintro ⟨c, ⟨_, hcBad⟩, hqI, hqmod⟩
        refine ⟨hqI, fun r hr => ?_⟩
        have hmod : q % r = c % r := by rw [← hqmod, Nat.mod_mod_of_dvd q (Nat.dvd_of_mem_primeFactors hr)]
        rw [Bad_mod_iff, hmod, ← Bad_mod_iff]
        exact hcBad r hr
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  -- 3. Identify `s.nu d * s.totalMass = ∑ c ∈ Ed, I.card / d`.
  have hnu_eq : s.nu d * s.totalMass = ∑ _c ∈ Ed, ((I.card : ℝ) / (d : ℝ)) := by
    have hEd_card : (Ed.card : ℝ) = ∏ r ∈ d.primeFactors, rho v r := card_bad_mod_dvd hν hm1 hm2 hd
    have hd_prod : (d : ℝ) = ∏ r ∈ d.primeFactors, (r : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hdSq]
    have hsnu : s.nu d = (Ed.card : ℝ) / (d : ℝ) := by
      dsimp [s, mkSieve, nuFn]
      rw [ite_eq_right hdSq.ne_zero, Finset.prod_div_distrib, ← hEd_card, ← hd_prod]
    rw [hsnu, Finset.sum_const, nsmul_eq_mul]
    dsimp [s, mkSieve]
    ring
  -- 4. Triangle inequality + `card_Ioc_mod_err`.
  have hle_fl : ⌊X / 2⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by linarith)
  unfold SelbergPack.Sieve.rem
  rw [hmult, hpart, hnu_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ c ∈ Ed, (((I.filter (fun q => q % d = c)).card : ℝ) - (I.card : ℝ) / (d : ℝ))|
        ≤ ∑ c ∈ Ed, |((I.filter (fun q => q % d = c)).card : ℝ) - (I.card : ℝ) / (d : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ Ed, (1 : ℝ) :=
      Finset.sum_le_sum (fun c hc =>
        card_Ioc_mod_err ⌊X / 2⌋₊ ⌊X⌋₊ d c hle_fl hd_pos (mem_range.mp (mem_filter.mp hc).1))
    _ = (Ed.card : ℝ) := by simp
    _ = ∏ r ∈ d.primeFactors, rho v r := card_bad_mod_dvd hν hm1 hm2 hd
    _ ≤ ∏ _r ∈ d.primeFactors, (3 : ℝ) :=
      Finset.prod_le_prod₀ (fun r _ => by unfold rho; split_ifs <;> norm_num)
        (fun r _ => by unfold rho; split_ifs <;> norm_num)
    _ = (3 : ℝ) ^ (ω d) := by rw [Finset.prod_const, omega_eq_card_primeFactors]

/-- Count of triples `(a, b1, b2)` multiplying to a squarefree `u` with `∀ p ∣ a, p ≤ v` is at most
`∏_{p ∣ u} ρ_v(p)`. -/
lemma card_triple_squarefree_le (v : ℝ) {u : ℕ} (hu : Squarefree u) :
    ((((u.divisors ×ˢ u.divisors) ×ˢ u.divisors).filter
      (fun t => t.1.1 * t.1.2 * t.2 = u ∧ ∀ p : ℕ, p ∈ t.1.1.primeFactors → (p : ℝ) ≤ v)).card : ℝ) ≤
      ∏ p ∈ u.primeFactors, rho v p := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (((( (∏ p ∈ S, p).divisors ×ˢ (∏ p ∈ S, p).divisors) ×ˢ (∏ p ∈ S, p).divisors).filter
        (fun t => t.1.1 * t.1.2 * t.2 = (∏ p ∈ S, p) ∧
          ∀ p : ℕ, p ∈ t.1.1.primeFactors → (p : ℝ) ≤ v)).card : ℝ) ≤
        ∏ p ∈ S, rho v p := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      have hsub : (((1 : ℕ).divisors ×ˢ (1 : ℕ).divisors) ×ˢ (1 : ℕ).divisors).filter
          (fun t => t.1.1 * t.1.2 * t.2 = 1 ∧
            ∀ p : ℕ, p ∈ t.1.1.primeFactors → (p : ℝ) ≤ v) ⊆ {((1, 1), 1)} := by
        intro ⟨⟨a, b⟩, c⟩ ht
        have h1 : a * b * c = 1 := (mem_filter.mp ht).2.1
        have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right (by linarith : a * (b * c) = 1)
        have hbc : b * c = 1 := by simpa [ha1] using h1
        exact mem_singleton.mpr (Prod.ext (Prod.ext ha1 (Nat.eq_one_of_mul_eq_one_right hbc))
          (Nat.eq_one_of_mul_eq_one_left hbc))
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    | @insert q S hq ih =>
      have hqP := hS q (mem_insert_self q S)
      have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
      let m' := ∏ p ∈ S, p
      have hm'0 : m' ≠ 0 := (Finset.prod_pos (fun p hp => (hS' p hp).pos)).ne'
      let T' := ((m'.divisors ×ˢ m'.divisors) ×ˢ m'.divisors).filter
        (fun t => t.1.1 * t.1.2 * t.2 = m' ∧ ∀ p : ℕ, p ∈ t.1.1.primeFactors → (p : ℝ) ≤ v)
      let T := (((q * m').divisors ×ˢ (q * m').divisors) ×ˢ (q * m').divisors).filter
        (fun t => t.1.1 * t.1.2 * t.2 = q * m' ∧ ∀ p : ℕ, p ∈ t.1.1.primeFactors → (p : ℝ) ≤ v)
      let I1 : Finset ((ℕ × ℕ) × ℕ) := if (q : ℝ) ≤ v then T'.image (fun t => ((q * t.1.1, t.1.2), t.2)) else ∅
      let I2 : Finset ((ℕ × ℕ) × ℕ) := T'.image (fun t => ((t.1.1, q * t.1.2), t.2))
      let I3 : Finset ((ℕ × ℕ) × ℕ) := T'.image (fun t => ((t.1.1, t.1.2), q * t.2))
      have hcover : T ⊆ I1 ∪ I2 ∪ I3 := by
        intro ⟨⟨a, b⟩, c⟩ ht
        obtain ⟨_, hmul, haV⟩ := mem_filter.mp ht
        dsimp only at hmul haV
        have hq_dvd : q ∣ a * b * c := ⟨m', hmul⟩
        have hdiv : q ∣ a ∨ q ∣ b ∨ q ∣ c := by
          rcases hqP.dvd_mul.mp hq_dvd with hab | hc
          · rcases hqP.dvd_mul.mp hab with ha | hb
            · exact Or.inl ha
            · exact Or.inr (Or.inl hb)
          · exact Or.inr (Or.inr hc)
        rcases hdiv with ha | hb | hc
        · have ha0 : a ≠ 0 := by
            intro h
            have hqm0 : q * m' = 0 := by simpa [h] using hmul.symm
            exact mul_ne_zero hqP.ne_zero hm'0 hqm0
          have hqv : (q : ℝ) ≤ v := haV q (Nat.mem_primeFactors.mpr ⟨hqP, ha, ha0⟩)
          refine mem_union_left _ (mem_union_left _ ?_)
          dsimp [I1]; rw [ite_eq_left hqv]
          have hmul' : (a / q) * b * c = m' := by
            have h1 : q * ((a / q) * b * c) = q * m' := by
              calc q * ((a / q) * b * c) = (q * (a / q)) * b * c := by ring
                _ = a * b * c := by rw [Nat.mul_div_cancel' ha]
                _ = q * m' := hmul
            exact Nat.eq_of_mul_eq_mul_left hqP.pos h1
          have ha'V : ∀ p : ℕ, p ∈ (a / q).primeFactors → (p : ℝ) ≤ v := fun p hp =>
            haV p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd ha) ha0 hp)
          refine mem_image.mpr ⟨((a / q, b), c), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨⟨b * c, by linarith⟩, hm'0⟩,
             Nat.mem_divisors.mpr ⟨⟨(a / q) * c, by linarith⟩, hm'0⟩⟩,
             Nat.mem_divisors.mpr ⟨⟨(a / q) * b, by linarith⟩, hm'0⟩⟩, hmul', ha'V⟩, ?_⟩
          exact Prod.ext (Prod.ext (Nat.mul_div_cancel' ha) rfl) rfl
        · refine mem_union_left _ (mem_union_right _ ?_)
          have hmul' : a * (b / q) * c = m' := by
            have h1 : q * (a * (b / q) * c) = q * m' := by
              calc q * (a * (b / q) * c) = a * (q * (b / q)) * c := by ring
                _ = a * b * c := by rw [Nat.mul_div_cancel' hb]
                _ = q * m' := hmul
            exact Nat.eq_of_mul_eq_mul_left hqP.pos h1
          refine mem_image.mpr ⟨((a, b / q), c), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨⟨(b / q) * c, by linarith⟩, hm'0⟩,
             Nat.mem_divisors.mpr ⟨⟨a * c, by linarith⟩, hm'0⟩⟩,
             Nat.mem_divisors.mpr ⟨⟨a * (b / q), by linarith⟩, hm'0⟩⟩, hmul', haV⟩, ?_⟩
          exact Prod.ext (Prod.ext rfl (Nat.mul_div_cancel' hb)) rfl
        · refine mem_union_right _ ?_
          have hmul' : a * b * (c / q) = m' := by
            have h1 : q * (a * b * (c / q)) = q * m' := by
              calc q * (a * b * (c / q)) = a * b * (q * (c / q)) := by ring
                _ = a * b * c := by rw [Nat.mul_div_cancel' hc]
                _ = q * m' := hmul
            exact Nat.eq_of_mul_eq_mul_left hqP.pos h1
          refine mem_image.mpr ⟨((a, b), c / q), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨⟨b * (c / q), by linarith⟩, hm'0⟩,
             Nat.mem_divisors.mpr ⟨⟨a * (c / q), by linarith⟩, hm'0⟩⟩,
             Nat.mem_divisors.mpr ⟨⟨a * b, by linarith⟩, hm'0⟩⟩, hmul', haV⟩, ?_⟩
          exact Prod.ext rfl (Nat.mul_div_cancel' hc)
      have hcard_le : (T.card : ℝ) ≤ rho v q * (T'.card : ℝ) := by
        have h1 : T.card ≤ I1.card + I2.card + I3.card :=
          (Finset.card_le_card hcover).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have h2 : I2.card ≤ T'.card := Finset.card_image_le
        have h3 : I3.card ≤ T'.card := Finset.card_image_le
        have h1R : (T.card : ℝ) ≤ (I1.card : ℝ) + (I2.card : ℝ) + (I3.card : ℝ) := by exact_mod_cast h1
        have h2R : (I2.card : ℝ) ≤ (T'.card : ℝ) := by exact_mod_cast h2
        have h3R : (I3.card : ℝ) ≤ (T'.card : ℝ) := by exact_mod_cast h3
        unfold rho
        by_cases hqv : (q : ℝ) ≤ v
        · rw [ite_eq_left hqv]
          have hI1 : (I1.card : ℝ) ≤ (T'.card : ℝ) := by
            dsimp [I1]; rw [ite_eq_left hqv]; exact_mod_cast Finset.card_image_le
          linarith
        · rw [ite_eq_right hqv]
          have hI1 : (I1.card : ℝ) = 0 := by dsimp [I1]; rw [ite_eq_right hqv]; simp
          linarith
      simp only [Finset.prod_insert hq]
      change (T.card : ℝ) ≤ rho v q * ∏ p ∈ S, rho v p
      have hrho0 : 0 ≤ rho v q := by unfold rho; split_ifs <;> norm_num
      exact hcard_le.trans (mul_le_mul_of_nonneg_left (ih hS') hrho0)
  have hrec := hgen u.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  simp only [Nat.prod_primeFactors_of_squarefree hu] at hrec
  exact hrec

/-- Lower bound on `(mkSieve ...).selbergBoundingSum`:
`((K.totient : ℝ) / K)^3 * ((1/2) log(2 v)) * ((1/2) log(z^(1/3)))^2 / exp 48 ≤ selbergBoundingSum`. -/
lemma selbergBoundingSum_ge {ν : ℤ} {w X z : ℝ} {m1 m2 : ℕ}
    (h6 : 6 ∣ Kval ν m1 m2) (hKpos : 1 ≤ Kval ν m1 m2)
    (hz1 : 1 ≤ z) (hv1 : 1 ≤ vval w m1 m2)
    (hvz : vval w m1 m2 ≤ z ^ (1 / 3 : ℝ)) (hz2 : 2 ≤ z ^ (1 / 3 : ℝ)) :
    (((Kval ν m1 m2).totient : ℝ) / (Kval ν m1 m2 : ℝ)) ^ 3 *
      ((1 / 2 : ℝ) * Real.log (2 * vval w m1 m2)) *
      ((1 / 2 : ℝ) * Real.log (z ^ (1 / 3 : ℝ))) ^ 2 ≤
      (mkSieve ν w X z m1 m2 h6 hz1).selbergBoundingSum * Real.exp 48 := by
  classical
  let K := Kval ν m1 m2
  let v := vval w m1 m2
  let s := mkSieve ν w X z m1 m2 h6 hz1
  let Aset := (Icc 1 ⌊v⌋₊).filter (fun a => Nat.Coprime a K)
  let Bset := (Icc 1 ⌊z ^ (1 / 3 : ℝ) / 2⌋₊).filter (fun b => Nat.Coprime b K)
  let Ugood := (Pval K z).divisors.filter (fun u => ((u ^ 2 : ℕ) : ℝ) ≤ z ^ 2)
  let SF := (Icc 1 ⌊z⌋₊).filter Squarefull
  -- 1. Every `s.selbergTerms u ≥ (∏ p ∈ u.primeFactors, rho v p) / u` for `u ∣ Pval K z`.
  have hselb_ge : ∀ u ∈ Ugood,
      (∏ p ∈ u.primeFactors, rho v p) / (u : ℝ) ≤ s.selbergTerms u := by
    intro u hu
    have huD : u ∣ Pval K z := (Nat.mem_divisors.mp (mem_filter.mp hu).1).1
    have huSq : Squarefree u := (Pval_squarefree K z).squarefree_of_dvd huD
    unfold SelbergPack.Sieve.selbergTerms
    rw [ArithmeticFunction.pmul_apply]
    have hnu : s.nu u = (∏ p ∈ u.primeFactors, rho v p) / (u : ℝ) := by
      dsimp [s, mkSieve, nuFn]
      rw [ite_eq_right huSq.ne_zero, Finset.prod_div_distrib]
      congr 1
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree huSq]
    have hge1 : 1 ≤ ArithmeticFunction.prodPrimeFactors (fun p => 1 / (1 - s.nu p)) u := by
      rw [ArithmeticFunction.prodPrimeFactors_apply huSq.ne_zero]
      have h1 : ∀ p ∈ u.primeFactors, 1 ≤ 1 / (1 - s.nu p) := by
        intro p hp
        have hpP := Nat.prime_of_mem_primeFactors hp
        have hpD : p ∣ Pval K z := (Nat.dvd_of_mem_primeFactors hp).trans huD
        have hpos := s.nu_pos_of_prime p hpP hpD
        have hlt := s.nu_lt_one_of_prime p hpP hpD
        exact (one_le_div (by linarith)).mpr (by linarith)
      have hprod1 : ∀ S : Finset ℕ, (∀ p ∈ S, 1 ≤ 1 / (1 - s.nu p)) →
          1 ≤ ∏ p ∈ S, 1 / (1 - s.nu p) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a t ha ih =>
          intro hS
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (hS a (mem_insert_self a t))
            (ih (fun p hp => hS p (mem_insert_of_mem hp)))
      exact hprod1 u.primeFactors h1
    have hnu_nn : 0 ≤ s.nu u := by
      rw [hnu]
      exact div_nonneg (Finset.prod_nonneg (fun _ _ => by unfold rho; split_ifs <;> norm_num))
        (Nat.cast_nonneg u)
    calc (∏ p ∈ u.primeFactors, rho v p) / (u : ℝ)
        = s.nu u * 1 := by rw [hnu, mul_one]
      _ ≤ s.nu u * ArithmeticFunction.prodPrimeFactors (fun p => 1 / (1 - s.nu p)) u :=
        mul_le_mul_of_nonneg_left hge1 hnu_nn
  have hsumU_le : (∑ u ∈ Ugood, (∏ p ∈ u.primeFactors, rho v p) / (u : ℝ)) ≤ s.selbergBoundingSum := by
    unfold SelbergPack.SelbergSieve.selbergBoundingSum
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum hselb_ge
  -- 2. Relate `(∑_{a ∈ Aset} 1/a) * (∑_{b ∈ Bset} 1/b)^2` to `∑_{(u, sf) ∈ Ugood ×ˢ SF}`.
  let triples := (Aset ×ˢ Bset) ×ˢ Bset
  have hprod_eq :
      (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Bset, (1 : ℝ) / (b : ℝ)) ^ 2 =
      ∑ t ∈ triples, (1 : ℝ) / ((t.1.1 * t.1.2 * t.2 : ℕ) : ℝ) := by
    have hab : (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Bset, (1 : ℝ) / (b : ℝ)) =
        ∑ p ∈ Aset ×ˢ Bset, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by dsimp only; push_cast; ring)
    rw [pow_two, ← mul_assoc, hab]
    dsimp only [triples]
    rw [Finset.sum_product (s := Aset ×ˢ Bset) (t := Bset), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b2 _ => by dsimp only; push_cast; ring)
  -- Map each `t = ((a, b1), b2) ∈ triples` to `(uPart (a*b1*b2), sPart (a*b1*b2)) ∈ Ugood ×ˢ SF`.
  let uPart (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p
  let sPart (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ n.factorization p
  have hu_mul_s : ∀ n : ℕ, n ≠ 0 → uPart n * sPart n = n := by
    intro n hn
    dsimp [uPart, sPart]
    have heq1 : (∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p) =
        ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p ^ n.factorization p :=
      Finset.prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2, pow_one])
    have heq2 : n.primeFactors.filter (fun p => 2 ≤ n.factorization p) =
        n.primeFactors.filter (fun p => ¬ n.factorization p = 1) := by
      ext p; simp only [mem_filter]
      constructor
      · rintro ⟨hp, h2⟩; exact ⟨hp, by omega⟩
      · rintro ⟨hp, hne1⟩
        have hpos : 0 < n.factorization p :=
          (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
        exact ⟨hp, by omega⟩
    rw [heq1, heq2, Finset.prod_filter_mul_prod_filter_not,
      ← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hn]
  have hmaps_us : ∀ t ∈ triples, (uPart (t.1.1 * t.1.2 * t.2), sPart (t.1.1 * t.1.2 * t.2)) ∈ Ugood ×ˢ SF := by
    intro ⟨⟨a, b1⟩, b2⟩ ht
    obtain ⟨hab, hb2⟩ := mem_product.mp ht
    obtain ⟨ha, hb1⟩ := mem_product.mp hab
    obtain ⟨haI, haK⟩ := mem_filter.mp ha
    obtain ⟨hb1I, hb1K⟩ := mem_filter.mp hb1
    obtain ⟨hb2I, hb2K⟩ := mem_filter.mp hb2
    obtain ⟨ha1, haV⟩ := mem_Icc.mp haI
    obtain ⟨hb1_1, hb1Z⟩ := mem_Icc.mp hb1I
    obtain ⟨hb2_1, hb2Z⟩ := mem_Icc.mp hb2I
    let n := a * b1 * b2
    have hn_pos : 1 ≤ n := Nat.mul_pos (Nat.mul_pos ha1 hb1_1) hb2_1
    have hn0 : n ≠ 0 := by omega
    have hcop_nK : Nat.Coprime n K := (haK.mul_left hb1K).mul_left hb2K
    have hn_lt_z : (n : ℝ) < z := by
      have haR : (a : ℝ) ≤ v := (Nat.le_floor_iff (by linarith)).mp haV
      have hb1R : (b1 : ℝ) ≤ z ^ (1 / 3 : ℝ) / 2 := (Nat.le_floor_iff (by positivity)).mp hb1Z
      have hb2R : (b2 : ℝ) ≤ z ^ (1 / 3 : ℝ) / 2 := (Nat.le_floor_iff (by positivity)).mp hb2Z
      have hz3 : z ^ (1 / 3 : ℝ) * (z ^ (1 / 3 : ℝ) * z ^ (1 / 3 : ℝ)) = z := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; norm_num
      have h1 : (n : ℝ) ≤ z ^ (1 / 3 : ℝ) * (z ^ (1 / 3 : ℝ) / 2) * (z ^ (1 / 3 : ℝ) / 2) := by
        dsimp [n]; push_cast
        exact mul_le_mul (mul_le_mul (haR.trans hvz) hb1R (Nat.cast_nonneg _) (by positivity))
          hb2R (Nat.cast_nonneg _) (by positivity)
      have h2 : z ^ (1 / 3 : ℝ) * (z ^ (1 / 3 : ℝ) / 2) * (z ^ (1 / 3 : ℝ) / 2) = z / 4 := by
        linarith
      linarith
    have hus := hu_mul_s n hn0
    have hu_pos : 1 ≤ uPart n := Finset.prod_pos (fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)
    have hs_pos : 1 ≤ sPart n := Finset.prod_pos (fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _)
    have hu_le_n : uPart n ≤ n := Nat.le_of_dvd hn_pos ⟨sPart n, hus.symm⟩
    have hs_le_n : sPart n ≤ n := Nat.le_of_dvd hn_pos ⟨uPart n, by rw [Nat.mul_comm]; exact hus.symm⟩
    refine mem_product.mpr ⟨?_, ?_⟩
    · -- `uPart n ∈ Ugood`.
      have hsubP : n.primeFactors.filter (fun p => n.factorization p = 1) ⊆ sievePrimes K z := by
        intro p hp
        have hpF := (mem_filter.mp hp).1
        have hpP := Nat.prime_of_mem_primeFactors hpF
        have hpd := Nat.dvd_of_mem_primeFactors hpF
        have hp_lt_z : (p : ℝ) < z := lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd hn_pos hpd) hn_lt_z
        have hpK : ¬ p ∣ K := fun h => hpP.ne_one (Nat.dvd_one.mp (hcop_nK ▸ Nat.dvd_gcd hpd h))
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hp_lt_z), hpP, hpK⟩
      have hu_dvd : uPart n ∣ Pval K z := Finset.prod_dvd_prod_of_subset _ _ _ hsubP
      have hu_sq : ((uPart n ^ 2 : ℕ) : ℝ) ≤ z ^ 2 := by
        push_cast
        have huR : (uPart n : ℝ) ≤ z := (by exact_mod_cast hu_le_n : (uPart n : ℝ) ≤ n).trans hn_lt_z.le
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) huR 2
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu_dvd, (Pval_squarefree K z).ne_zero⟩, hu_sq⟩
    · -- `sPart n ∈ SF`.
      have hs_le_fl : sPart n ≤ ⌊z⌋₊ :=
        (Nat.le_floor_iff (by linarith)).mpr ((by exact_mod_cast hs_le_n : (sPart n : ℝ) ≤ n).trans hn_lt_z.le)
      have hs_sqf : Squarefull (sPart n) := by
        intro p hp
        have hpP := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨q, hq, hqp⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hpd
        obtain ⟨hqF, hq2⟩ := mem_filter.mp hq
        have hqP := Nat.prime_of_mem_primeFactors hqF
        have hpq : p = q := (hqP.eq_one_or_self_of_dvd p (hpP.dvd_of_dvd_pow hqp)).resolve_left hpP.ne_one
        subst hpq
        have hpow_dvd : p ^ n.factorization p ∣ sPart n := Finset.dvd_prod_of_mem _ hq
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization hpP (by omega : sPart n ≠ 0)).mp hpow_dvd
        omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hs_pos, hs_le_fl⟩, hs_sqf⟩
  -- 3. Fiber bound: for fixed `(u, sf) ∈ Ugood ×ˢ SF`, at most `ρ(u) * τ_3(sf)` triples map to `(u, sf)`.
  have hfiber : ∀ u ∈ Ugood, ∀ sf ∈ SF,
      ((triples.filter (fun t => uPart (t.1.1 * t.1.2 * t.2) = u ∧ sPart (t.1.1 * t.1.2 * t.2) = sf)).card : ℝ) ≤
      (∏ p ∈ u.primeFactors, rho v p) * (tau3 sf : ℝ) := by
    intro u hu sf hsf
    let Fset := triples.filter (fun t => uPart (t.1.1 * t.1.2 * t.2) = u ∧ sPart (t.1.1 * t.1.2 * t.2) = sf)
    by_cases hne : Fset.Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have huSq : Squarefree u := (Pval_squarefree K z).squarefree_of_dvd (Nat.mem_divisors.mp (mem_filter.mp hu).1).1
      have hu0 : u ≠ 0 := huSq.ne_zero
      have hsf0 : sf ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hsf).1).1; omega
      -- `u` and `sf` are coprime (since `u = uPart n0` and `sf = sPart n0`).
      have hcop_us : Nat.Coprime u sf := by
        obtain ⟨_, rfl, rfl⟩ := mem_filter.mp ht0
        refine Nat.coprime_of_dvd (fun p hp hpu hps => ?_)
        obtain ⟨q1, hq1, hqp1⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpu
        obtain ⟨q2, hq2, hqp2⟩ := (hp.prime.dvd_finsetProd_iff _).mp hps
        have hq1P := Nat.prime_of_mem_primeFactors (mem_filter.mp hq1).1
        have hq2P := Nat.prime_of_mem_primeFactors (mem_filter.mp hq2).1
        have he1 : p = q1 := (hq1P.eq_one_or_self_of_dvd p hqp1).resolve_left hp.ne_one
        have he2 : p = q2 := (hq2P.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hqp2)).resolve_left hp.ne_one
        have hf1 := (mem_filter.mp hq1).2
        have hf2 := (mem_filter.mp hq2).2
        subst he1; rw [← he2] at hf2; omega
      let Tu := ((u.divisors ×ˢ u.divisors) ×ˢ u.divisors).filter
        (fun t => t.1.1 * t.1.2 * t.2 = u ∧ ∀ p : ℕ, p ∈ t.1.1.primeFactors → (p : ℝ) ≤ v)
      let Ts := ((sf.divisors ×ˢ sf.divisors) ×ˢ sf.divisors).filter
        (fun t => t.1.1 * t.1.2 * t.2 = sf)
      have hcard_inj : Fset.card ≤ (Tu ×ˢ Ts).card := by
        have hfactor : ∀ w : ℕ, w ∣ u * sf → Nat.gcd w u * Nat.gcd w sf = w := by
          intro w hw
          apply Nat.dvd_antisymm
          · exact ((hcop_us.coprime_dvd_left (Nat.gcd_dvd_right w u)).coprime_dvd_right
              (Nat.gcd_dvd_right w sf)).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left w u) (Nat.gcd_dvd_left w sf)
          · have h1 : w ∣ Nat.gcd w u * sf := by
              rw [← Nat.gcd_mul_right w sf u]; exact Nat.dvd_gcd (dvd_mul_right w sf) hw
            rw [← Nat.gcd_mul_left (Nat.gcd w u) w sf]
            exact Nat.dvd_gcd (dvd_mul_left w (Nat.gcd w u)) h1
        refine Finset.card_le_card_of_injOn
          (fun t => (((Nat.gcd t.1.1 u, Nat.gcd t.1.2 u), Nat.gcd t.2 u),
                     ((Nat.gcd t.1.1 sf, Nat.gcd t.1.2 sf), Nat.gcd t.2 sf))) ?_ ?_
        · intro ⟨⟨a, b1⟩, b2⟩ ht
          obtain ⟨htT, hu_eq, hs_eq⟩ := mem_filter.mp ht
          have ha_mem := (mem_product.mp (mem_product.mp htT).1).1
          have ha_pos : 1 ≤ a := (mem_Icc.mp (mem_filter.mp ha_mem).1).1
          have ha_leV : a ≤ ⌊v⌋₊ := (mem_Icc.mp (mem_filter.mp ha_mem).1).2
          have hb1_pos : 1 ≤ b1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_product.mp htT).1).2).1).1
          have hb2_pos : 1 ≤ b2 := (mem_Icc.mp (mem_filter.mp (mem_product.mp htT).2).1).1
          have hn0 : a * b1 * b2 ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha_pos hb1_pos) hb2_pos).ne'
          have hmul : a * b1 * b2 = u * sf := by
            rw [← hu_eq, ← hs_eq, hu_mul_s _ hn0]
          have hfa := hfactor a ⟨b1 * b2, by linarith⟩
          have hfb1 := hfactor b1 ⟨a * b2, by linarith⟩
          have hfb2 := hfactor b2 ⟨a * b1, by linarith⟩
          have hprod : (Nat.gcd a u * Nat.gcd b1 u * Nat.gcd b2 u) *
              (Nat.gcd a sf * Nat.gcd b1 sf * Nat.gcd b2 sf) = u * sf := by
            calc _ = (Nat.gcd a u * Nat.gcd a sf) * (Nat.gcd b1 u * Nat.gcd b1 sf) *
                  (Nat.gcd b2 u * Nat.gcd b2 sf) := by ring
              _ = a * b1 * b2 := by rw [hfa, hfb1, hfb2]
              _ = u * sf := hmul
          have hcu : Nat.Coprime (Nat.gcd a sf * Nat.gcd b1 sf * Nat.gcd b2 sf) u :=
            ((hcop_us.symm.coprime_dvd_left (Nat.gcd_dvd_right a sf)).mul_left
              (hcop_us.symm.coprime_dvd_left (Nat.gcd_dvd_right b1 sf))).mul_left
              (hcop_us.symm.coprime_dvd_left (Nat.gcd_dvd_right b2 sf))
          have hcs : Nat.Coprime (Nat.gcd a u * Nat.gcd b1 u * Nat.gcd b2 u) sf :=
            ((hcop_us.coprime_dvd_left (Nat.gcd_dvd_right a u)).mul_left
              (hcop_us.coprime_dvd_left (Nat.gcd_dvd_right b1 u))).mul_left
              (hcop_us.coprime_dvd_left (Nat.gcd_dvd_right b2 u))
          have hu_prod : Nat.gcd a u * Nat.gcd b1 u * Nat.gcd b2 u = u := by
            apply Nat.dvd_antisymm
            · exact hcs.dvd_of_dvd_mul_right ⟨Nat.gcd a sf * Nat.gcd b1 sf * Nat.gcd b2 sf, hprod.symm⟩
            · exact hcu.symm.dvd_of_dvd_mul_right ⟨sf, hprod⟩
          have hs_prod : Nat.gcd a sf * Nat.gcd b1 sf * Nat.gcd b2 sf = sf :=
            Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu0) (by rw [hu_prod] at hprod; exact hprod)
          have ha_pf : ∀ p : ℕ, p ∈ (Nat.gcd a u).primeFactors → (p : ℝ) ≤ v := by
            intro p hp
            have hpd : p ∣ a := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left a u)
            have hp_le : p ≤ ⌊v⌋₊ := (Nat.le_of_dvd ha_pos hpd).trans ha_leV
            exact (Nat.le_floor_iff (by linarith)).mp hp_le
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a u, hu0⟩,
             Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b1 u, hu0⟩⟩,
             Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b2 u, hu0⟩⟩, hu_prod, ha_pf⟩,
            mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a sf, hsf0⟩,
             Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b1 sf, hsf0⟩⟩,
             Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b2 sf, hsf0⟩⟩, hs_prod⟩⟩
        · intro ⟨⟨a1, b11⟩, b12⟩ ht1 ⟨⟨a2, b21⟩, b22⟩ ht2 heq
          dsimp only at heq
          have get_mul : ∀ t ∈ Fset, t.1.1 * t.1.2 * t.2 = u * sf := fun t ht => by
            obtain ⟨htT, hu_eq, hs_eq⟩ := mem_filter.mp ht
            have ha_pos : 1 ≤ t.1.1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_product.mp htT).1).1).1).1
            have hb1_pos : 1 ≤ t.1.2 := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_product.mp htT).1).2).1).1
            have hb2_pos : 1 ≤ t.2 := (mem_Icc.mp (mem_filter.mp (mem_product.mp htT).2).1).1
            rw [← hu_eq, ← hs_eq, hu_mul_s _ (Nat.mul_pos (Nat.mul_pos ha_pos hb1_pos) hb2_pos).ne']
          have hm1 := get_mul _ ht1; have hm2 := get_mul _ ht2
          dsimp only at hm1 hm2
          have ha_u : a1.gcd u = a2.gcd u := congrArg (fun p => p.1.1.1) heq
          have ha_s : a1.gcd sf = a2.gcd sf := congrArg (fun p => p.2.1.1) heq
          have hb1_u : b11.gcd u = b21.gcd u := congrArg (fun p => p.1.1.2) heq
          have hb1_s : b11.gcd sf = b21.gcd sf := congrArg (fun p => p.2.1.2) heq
          have hb2_u : b12.gcd u = b22.gcd u := congrArg (fun p => p.1.2) heq
          have hb2_s : b12.gcd sf = b22.gcd sf := congrArg (fun p => p.2.2) heq
          have ha_eq : a1 = a2 := by
            rw [← hfactor a1 ⟨b11 * b12, by linarith⟩, ← hfactor a2 ⟨b21 * b22, by linarith⟩, ha_u, ha_s]
          have hb1_eq : b11 = b21 := by
            rw [← hfactor b11 ⟨a1 * b12, by linarith⟩, ← hfactor b21 ⟨a2 * b22, by linarith⟩, hb1_u, hb1_s]
          have hb2_eq : b12 = b22 := by
            rw [← hfactor b12 ⟨a1 * b11, by linarith⟩, ← hfactor b22 ⟨a2 * b21, by linarith⟩, hb2_u, hb2_s]
          exact Prod.ext (Prod.ext ha_eq hb1_eq) hb2_eq
      rw [Finset.card_product] at hcard_inj
      have hcardR : (Fset.card : ℝ) ≤ (Tu.card : ℝ) * (Ts.card : ℝ) := by exact_mod_cast hcard_inj
      have hTu : (Tu.card : ℝ) ≤ ∏ p ∈ u.primeFactors, rho v p := card_triple_squarefree_le v huSq
      have hTs : (Ts.card : ℝ) = (tau3 sf : ℝ) := rfl
      rw [hTs] at hcardR
      exact hcardR.trans (mul_le_mul_of_nonneg_right hTu (Nat.cast_nonneg _))
    · have hempty : Fset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      change (Fset.card : ℝ) ≤ _
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (Finset.prod_nonneg (fun _ _ => by unfold rho; split_ifs <;> norm_num))
        (Nat.cast_nonneg _)
  -- 4. Sum over fibers `(u, sf) ∈ Ugood ×ˢ SF`.
  have hmain_sum :
      (∑ t ∈ triples, (1 : ℝ) / ((t.1.1 * t.1.2 * t.2 : ℕ) : ℝ)) ≤
      (∑ u ∈ Ugood, (∏ p ∈ u.primeFactors, rho v p) / (u : ℝ)) *
      (∑ sf ∈ SF, (tau3 sf : ℝ) / (sf : ℝ)) := by
    have hfib_sum :
        (∑ t ∈ triples, (1 : ℝ) / ((t.1.1 * t.1.2 * t.2 : ℕ) : ℝ)) =
        ∑ p ∈ Ugood ×ˢ SF,
          ∑ t ∈ triples.filter (fun t => uPart (t.1.1 * t.1.2 * t.2) = p.1 ∧ sPart (t.1.1 * t.1.2 * t.2) = p.2),
            (1 : ℝ) / ((t.1.1 * t.1.2 * t.2 : ℕ) : ℝ) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext t
        simp only [mem_biUnion, mem_filter]
        constructor
        · intro ht
          exact ⟨(uPart (t.1.1 * t.1.2 * t.2), sPart (t.1.1 * t.1.2 * t.2)), hmaps_us t ht, ht, rfl, rfl⟩
        · rintro ⟨_, _, ht, _, _⟩; exact ht
      · intro p1 _ p2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨_, h1a, h1b⟩ := mem_filter.mp ht1
        obtain ⟨_, h2a, h2b⟩ := mem_filter.mp ht2
        exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
    rw [hfib_sum]
    calc
      (∑ p ∈ Ugood ×ˢ SF, _)
          ≤ ∑ p ∈ Ugood ×ˢ SF,
              ((∏ r ∈ p.1.primeFactors, rho v r) / (p.1 : ℝ)) * ((tau3 p.2 : ℝ) / (p.2 : ℝ)) := by
        refine Finset.sum_le_sum (fun ⟨u, sf⟩ hp => ?_)
        obtain ⟨hu, hsf⟩ := mem_product.mp hp
        have hconst : ∀ t ∈ triples.filter (fun t => uPart (t.1.1 * t.1.2 * t.2) = u ∧ sPart (t.1.1 * t.1.2 * t.2) = sf),
            (1 : ℝ) / ((t.1.1 * t.1.2 * t.2 : ℕ) : ℝ) = (1 : ℝ) / ((u * sf : ℕ) : ℝ) := by
          intro t ht
          obtain ⟨htT, hu_eq, hs_eq⟩ := mem_filter.mp ht
          have ha_pos : 1 ≤ t.1.1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_product.mp htT).1).1).1).1
          have hb1_pos : 1 ≤ t.1.2 := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_product.mp htT).1).2).1).1
          have hb2_pos : 1 ≤ t.2 := (mem_Icc.mp (mem_filter.mp (mem_product.mp htT).2).1).1
          have hn0 : t.1.1 * t.1.2 * t.2 ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha_pos hb1_pos) hb2_pos).ne'
          rw [← hu_eq, ← hs_eq, hu_mul_s _ hn0]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hf := hfiber u hu sf hsf
        have hmul_le := mul_le_mul_of_nonneg_right hf (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((u * sf : ℕ) : ℝ))
        dsimp only
        calc _ ≤ (∏ r ∈ u.primeFactors, rho v r) * (tau3 sf : ℝ) * ((1 : ℝ) / ((u * sf : ℕ) : ℝ)) := hmul_le
          _ = ((∏ r ∈ u.primeFactors, rho v r) / (u : ℝ)) * ((tau3 sf : ℝ) / (sf : ℝ)) := by
            push_cast; ring
      _ = (∑ u ∈ Ugood, (∏ r ∈ u.primeFactors, rho v r) / (u : ℝ)) *
            (∑ sf ∈ SF, (tau3 sf : ℝ) / (sf : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm)
  -- 5. Apply `coprime_harmonic_ge` to `Aset` and `Bset`, and `sum_tau3_squarefull_le` to `SF`.
  have hA := coprime_harmonic_ge hKpos hv1
  have hB := coprime_harmonic_ge hKpos (show 1 ≤ z ^ (1 / 3 : ℝ) / 2 by linarith)
  have h2z : 2 * (z ^ (1 / 3 : ℝ) / 2) = z ^ (1 / 3 : ℝ) := by ring
  rw [h2z] at hB
  have hSF := sum_tau3_squarefull_le ⌊z⌋₊
  have hA_nn : 0 ≤ ((K.totient : ℝ) / (K : ℝ)) * ((1 / 2 : ℝ) * Real.log (2 * v)) :=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
  have hB_nn : 0 ≤ ((K.totient : ℝ) / (K : ℝ)) * ((1 / 2 : ℝ) * Real.log (z ^ (1 / 3 : ℝ))) :=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
  have hsumB_nn : 0 ≤ ∑ b ∈ Bset, (1 : ℝ) / (b : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hSF_nn : 0 ≤ ∑ sf ∈ SF, (tau3 sf : ℝ) / (sf : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hselb_nn : 0 ≤ s.selbergBoundingSum := (SelbergPackBridge.boundingSumPos s).le
  have hLHS :
      ((K.totient : ℝ) / (K : ℝ)) ^ 3 * ((1 / 2 : ℝ) * Real.log (2 * v)) *
        ((1 / 2 : ℝ) * Real.log (z ^ (1 / 3 : ℝ))) ^ 2 ≤
      (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Bset, (1 : ℝ) / (b : ℝ)) ^ 2 := by
    have h1 : (((K.totient : ℝ) / (K : ℝ)) * ((1 / 2 : ℝ) * Real.log (2 * v))) *
        (((K.totient : ℝ) / (K : ℝ)) * ((1 / 2 : ℝ) * Real.log (z ^ (1 / 3 : ℝ)))) ^ 2 ≤
        (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Bset, (1 : ℝ) / (b : ℝ)) ^ 2 :=
      mul_le_mul hA (pow_le_pow_left₀ hB_nn hB 2) (sq_nonneg _) (hA_nn.trans hA)
    calc _ = (((K.totient : ℝ) / (K : ℝ)) * ((1 / 2 : ℝ) * Real.log (2 * v))) *
              (((K.totient : ℝ) / (K : ℝ)) * ((1 / 2 : ℝ) * Real.log (z ^ (1 / 3 : ℝ)))) ^ 2 := by ring
      _ ≤ _ := h1
  calc
    _ ≤ (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Bset, (1 : ℝ) / (b : ℝ)) ^ 2 := hLHS
    _ = ∑ t ∈ triples, (1 : ℝ) / ((t.1.1 * t.1.2 * t.2 : ℕ) : ℝ) := hprod_eq
    _ ≤ (∑ u ∈ Ugood, (∏ r ∈ u.primeFactors, rho v r) / (u : ℝ)) *
          (∑ sf ∈ SF, (tau3 sf : ℝ) / (sf : ℝ)) := hmain_sum
    _ ≤ s.selbergBoundingSum * Real.exp 48 :=
      mul_le_mul hsumU_le hSF hSF_nn hselb_nn

/-- Pointwise Selberg upper bound on `T(m1, m2)` for a single pair `(m1, m2)`. -/
theorem T_upper_bound {ν : ℤ} (hν : ν ≠ 0) {w X : ℝ} {m1 m2 : ℕ}
    (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (hw1 : 1 ≤ w)
    (hX_ge : 16 ≤ X)
    (hX_big : X ^ (1 / 5 : ℝ) + (ν.natAbs : ℝ) < X / 2)
    (hw_le : w ≤ X ^ (1 / 15 : ℝ))
    (hX15 : 2 ≤ X ^ (1 / 15 : ℝ))
    (hrem_le : X ^ (2 / 5 : ℝ) * (1 + Real.log (X ^ (2 / 5 : ℝ))) ^ 9 ≤ X ^ (1 / 2 : ℝ)) :
    ((Tset ν X w m1 m2).card : ℝ) ≤
      1800 * Real.exp 48 * F (Kval ν m1 m2) * X / (Real.log (2 * vval w m1 m2) * Real.log X ^ 2) +
        X ^ (1 / 2 : ℝ) := by
  classical
  let K := Kval ν m1 m2
  let v := vval w m1 m2
  let z : ℝ := X ^ (1 / 5 : ℝ)
  have hXpos : 0 < X := by linarith
  have hz1 : 1 ≤ z := Real.one_le_rpow (by linarith) (by norm_num)
  have hz3_eq : z ^ (1 / 3 : ℝ) = X ^ (1 / 15 : ℝ) := by
    dsimp [z]; rw [← Real.rpow_mul hXpos.le]; norm_num
  have hz2_eq : z ^ (2 : ℕ) = X ^ (2 / 5 : ℝ) := by
    dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have h6K : 6 ∣ K := by
    dsimp [K]; unfold Kval; split_ifs
    · exact dvd_mul_of_dvd_left (dvd_mul_right 6 m1) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 6 m1) _) _) _
  have hKpos : 1 ≤ K := by
    have habs : 1 ≤ ν.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)
    dsimp [K]; unfold Kval; split_ifs with heq
    · exact Nat.mul_pos (Nat.mul_pos (by norm_num) hm1) habs
    · have hdiff : 1 ≤ Int.natAbs ((m1 : ℤ) - (m2 : ℤ)) :=
        Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (by omega))
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hm1) hm2) hdiff) habs
  have hv1 : 1 ≤ v := by dsimp [v]; unfold vval; split_ifs <;> linarith
  have hvz : v ≤ z ^ (1 / 3 : ℝ) := by
    rw [hz3_eq]; dsimp [v]; unfold vval; split_ifs
    · linarith
    · exact hw_le
  let s := mkSieve ν w X z m1 m2 h6K hz1
  have hsift := Tset_le_siftedSum (w := w) hm1 h6K hz1 hX_big
  have hfund := SelbergPackBridge.fundamental s
  have hGpos : 0 < s.selbergBoundingSum := SelbergPackBridge.boundingSumPos s
  -- 1. Bound `s.totalMass ≤ X`.
  have hmass_le : s.totalMass ≤ X := by
    dsimp [s, mkSieve]
    rw [Nat.card_Ioc]
    have hfl1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos.le
    have hfl2 : X / 2 - 1 < (⌊X / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor (X / 2)
    have hle : ⌊X / 2⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by linarith)
    rw [Nat.cast_sub hle]
    linarith
  -- 2. Bound `s.totalMass / s.selbergBoundingSum`.
  have hG_ge := selbergBoundingSum_ge (X := X) h6K hKpos hz1 hv1 hvz (hz3_eq ▸ hX15)
  have hlogz3 : Real.log (z ^ (1 / 3 : ℝ)) = (1 / 15 : ℝ) * Real.log X := by
    rw [hz3_eq, Real.log_rpow hXpos]
  rw [hlogz3] at hG_ge
  have hlog2v_pos : 0 < Real.log (2 * v) := Real.log_pos (by linarith)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hphi_pos : (0 : ℝ) < K.totient := by exact_mod_cast Nat.totient_pos.mpr hKpos
  have hKposR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hFK : (((K.totient : ℝ) / (K : ℝ)) ^ 3)⁻¹ = F K := by
    unfold F; rw [← inv_pow, inv_div]
  have hmain_le :
      s.totalMass / s.selbergBoundingSum ≤
        1800 * Real.exp 48 * F K * X / (Real.log (2 * v) * Real.log X ^ 2) := by
    have hlow : (Real.log (2 * v) * Real.log X ^ 2) / (1800 * Real.exp 48 * F K) ≤
        s.selbergBoundingSum := by
      have hFK_pos : 0 < F K := by unfold F; positivity
      rw [div_le_iff₀ (by positivity)]
      have heq : (Real.log (2 * v) * Real.log X ^ 2) =
          1800 * F K * (((K.totient : ℝ) / (K : ℝ)) ^ 3 *
            ((1 / 2 : ℝ) * Real.log (2 * v)) * ((1 / 2 : ℝ) * ((1 / 15 : ℝ) * Real.log X)) ^ 2) := by
        have hF1 : F K * ((K.totient : ℝ) / (K : ℝ)) ^ 3 = 1 := by
          rw [← hFK, inv_mul_cancel₀ (by positivity)]
        calc Real.log (2 * v) * Real.log X ^ 2
            = 1 * (Real.log (2 * v) * Real.log X ^ 2) := (one_mul _).symm
          _ = (F K * ((K.totient : ℝ) / (K : ℝ)) ^ 3) * (Real.log (2 * v) * Real.log X ^ 2) := by rw [hF1]
          _ = _ := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hG_ge (by positivity : (0 : ℝ) ≤ 1800 * F K)
      linarith
    have hlow_pos : 0 < (Real.log (2 * v) * Real.log X ^ 2) / (1800 * Real.exp 48 * F K) := by
      have hFK_pos : 0 < F K := by unfold F; positivity
      positivity
    calc
      s.totalMass / s.selbergBoundingSum
          ≤ X / ((Real.log (2 * v) * Real.log X ^ 2) / (1800 * Real.exp 48 * F K)) :=
        div_le_div₀ hXpos.le hmass_le hlow_pos hlow
      _ = 1800 * Real.exp 48 * F K * X / (Real.log (2 * v) * Real.log X ^ 2) := by
        rw [div_div_eq_mul_div]; ring
  -- 3. Bound the remainder sum by `X^{1/2}`.
  have hrem_sum_le :
      (∑ d ∈ s.prodPrimes.divisors, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ (ω d) * |s.rem d| else 0) ≤
        X ^ (1 / 2 : ℝ) := by
    have h1 :
        (∑ d ∈ s.prodPrimes.divisors, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ (ω d) * |s.rem d| else 0) ≤
        ∑ d ∈ (Icc 1 ⌊z ^ 2⌋₊).filter Squarefree, (9 : ℝ) ^ (ω d) := by
      rw [← Finset.sum_filter]
      have hsub : s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level) ⊆
          (Icc 1 ⌊z ^ 2⌋₊).filter Squarefree := by
        intro d hd
        obtain ⟨hdD, hdL⟩ := mem_filter.mp hd
        have hdP : d ∣ Pval K z := (Nat.mem_divisors.mp hdD).1
        have hdSq : Squarefree d := (Pval_squarefree K z).squarefree_of_dvd hdP
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hdSq.ne_zero
        have hdfl : d ≤ ⌊z ^ 2⌋₊ := (Nat.le_floor_iff (sq_nonneg z)).mpr hdL
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hdfl⟩, hdSq⟩
      calc
        (∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level), (3 : ℝ) ^ (ω d) * |s.rem d|)
            ≤ ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level), (9 : ℝ) ^ (ω d) := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hdP : d ∣ Pval K z := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
          have hrb := rem_abs_le (w := w) hν hm1 hm2 h6K hz1 hXpos.le hdP
          calc (3 : ℝ) ^ (ω d) * |s.rem d|
              ≤ (3 : ℝ) ^ (ω d) * (3 : ℝ) ^ (ω d) := mul_le_mul_of_nonneg_left hrb (by positivity)
            _ = (9 : ℝ) ^ (ω d) := by rw [← mul_pow]; norm_num
        _ ≤ ∑ d ∈ (Icc 1 ⌊z ^ 2⌋₊).filter Squarefree, (9 : ℝ) ^ (ω d) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : (∑ d ∈ (Icc 1 ⌊z ^ 2⌋₊).filter Squarefree, (9 : ℝ) ^ (ω d)) ≤
        z ^ 2 * (1 + Real.log (z ^ 2)) ^ 9 := sum_nine_omega_le (one_le_pow₀ hz1)
    rw [hz2_eq] at h1 h2
    exact (h1.trans h2).trans hrem_le
  exact hsift.trans (hfund.trans (add_le_add hmain_le hrem_sum_le))

private lemma upper_X_growth (ν : ℤ) {K_cw : ℝ} (hKcw_pos : 0 < K_cw) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp 1 ≤ x ∧
      16 ≤ x ∧
      4 * (ν.natAbs : ℝ) + 4 ≤ x ∧
      Real.log (2 * Real.log x) ≤ (1 / 4 : ℝ) * Real.log x ∧
      x ^ (3 / 4 : ℝ) ≤ x / (2 * Real.log x) ∧
      2 ≤ (x ^ (3 / 4 : ℝ)) ^ (1 / 15 : ℝ) ∧
      Real.exp (Real.log x ^ (1 / 2 : ℝ)) ≤ (x ^ (3 / 4 : ℝ)) ^ (1 / 15 : ℝ) ∧
      (x ^ (3 / 4 : ℝ)) ^ (1 / 5 : ℝ) + (ν.natAbs : ℝ) < (x ^ (3 / 4 : ℝ)) / 2 ∧
      (1 + Real.log (2 * x)) ^ 9 ≤ (x ^ (3 / 4 : ℝ)) ^ (1 / 10 : ℝ) ∧
      8 * K_cw * Real.log x ^ (5 / 2 : ℝ) * (2 * x) ^ (1 / 2 : ℝ) ≤ x / Real.log x ^ (3 / 2 : ℝ) := by
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log (2 * Real.log x) ≤ (1 / 4 : ℝ) * Real.log x := by
    have ha := Real.tendsto_log_atTop.eventually
      (ModuliLowAux1533.eventually_mul_log_le 1 (show (0 : ℝ) < 1 / 8 by norm_num))
    have hb := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (8 * Real.log 2)))
    filter_upwards [ha, hb] with x hxa hxb
    have hL2 : 2 ≤ Real.log x := (le_max_left _ _).trans hxb
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ (1 / 8 : ℝ) * Real.log x := by linarith [(le_max_right (2 : ℝ) _).trans hxb]
    linarith
  have h2 : ∀ᶠ x : ℝ in atTop, x ^ (3 / 4 : ℝ) ≤ x / (2 * Real.log x) := by
    have hlo := (isLittleO_log_rpow_atTop (r := (1 / 4 : ℝ)) (by norm_num)).bound
      (c := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [hlo, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    have hL0 : 0 < Real.log x := Real.log_pos hx1
    have hbound : Real.log x ≤ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_pos hL0,
        abs_of_pos (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ))] using hx
    rw [le_div_iff₀ (by positivity)]
    have hmul : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by rw [← Real.rpow_add hx0]; norm_num
    have hx34 : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
    calc x ^ (3 / 4 : ℝ) * (2 * Real.log x)
        ≤ x ^ (3 / 4 : ℝ) * (2 * ((1 / 2 : ℝ) * x ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hx34
      _ = x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by ring
      _ = x := hmul
  have h3 : ∀ᶠ x : ℝ in atTop, 2 ≤ (x ^ (3 / 4 : ℝ)) ^ (1 / 15 : ℝ) := by
    have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).eventually (eventually_ge_atTop (2 : ℝ))
    filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [← Real.rpow_mul (by linarith)]; norm_num; exact hx
  have h4 : ∀ᶠ x : ℝ in atTop, Real.exp (Real.log x ^ (1 / 2 : ℝ)) ≤ (x ^ (3 / 4 : ℝ)) ^ (1 / 15 : ℝ) := by
    have hlo := Real.tendsto_log_atTop.eventually
      (ModuliAuxScale.eventually_add_mul_rpow_le (show (1 / 2 : ℝ) < 1 by norm_num)
        (show (0 : ℝ) < 1 by norm_num) 1 0 (show (0 : ℝ) < 1 / 20 by norm_num))
    filter_upwards [hlo, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    rw [Real.rpow_one] at hx
    rw [← Real.rpow_mul hx0.le, show (3 / 4 : ℝ) * (1 / 15 : ℝ) = 1 / 20 by norm_num,
      Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    linarith
  have h5 : ∀ᶠ x : ℝ in atTop, (x ^ (3 / 4 : ℝ)) ^ (1 / 5 : ℝ) + (ν.natAbs : ℝ) < (x ^ (3 / 4 : ℝ)) / 2 := by
    have ht1 := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).eventually (eventually_ge_atTop (4 : ℝ))
    have ht2 := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually
      (eventually_gt_atTop (4 * (ν.natAbs : ℝ)))
    filter_upwards [ht1, ht2, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hxge
    have hx0 : 0 < x := by linarith
    have hsplit : x ^ (3 / 4 : ℝ) = (x ^ (3 / 4 : ℝ)) ^ (1 / 5 : ℝ) * x ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; norm_num
    have hpos1 : 0 ≤ (x ^ (3 / 4 : ℝ)) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _
    have hle1 : (x ^ (3 / 4 : ℝ)) ^ (1 / 5 : ℝ) * 4 ≤ x ^ (3 / 4 : ℝ) := by
      conv_rhs => rw [hsplit]
      exact mul_le_mul_of_nonneg_left hx1 hpos1
    linarith
  have h6 : ∀ᶠ x : ℝ in atTop, (1 + Real.log (2 * x)) ^ 9 ≤ (x ^ (3 / 4 : ℝ)) ^ (1 / 10 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (r := (1 / 120 : ℝ)) (by norm_num)).bound
      (c := (1 / 2 : ℝ)) (by norm_num)
    have hge := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 120 by norm_num)).eventually
      (eventually_ge_atTop (2 * (1 + Real.log 2)))
    filter_upwards [hlo, hge, eventually_gt_atTop (1 : ℝ)] with x hx hxg hx1
    have hx0 : 0 < x := by linarith
    have hL0 : 0 < Real.log x := Real.log_pos hx1
    have hbound : Real.log x ≤ (1 / 2 : ℝ) * x ^ (1 / 120 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_pos hL0,
        abs_of_pos (Real.rpow_pos_of_pos hx0 (1 / 120 : ℝ))] using hx
    have hlog2x : 1 + Real.log (2 * x) ≤ x ^ (1 / 120 : ℝ) := by
      rw [Real.log_mul (by norm_num) hx0.ne']
      linarith
    have hpow9 : (1 + Real.log (2 * x)) ^ 9 ≤ (x ^ (1 / 120 : ℝ)) ^ 9 :=
      pow_le_pow_left₀ (by linarith [Real.log_pos (show (1 : ℝ) < 2 * x by linarith)]) hlog2x 9
    have hrhs : (x ^ (1 / 120 : ℝ)) ^ 9 = (x ^ (3 / 4 : ℝ)) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have h7 : ∀ᶠ x : ℝ in atTop,
      8 * K_cw * Real.log x ^ (5 / 2 : ℝ) * (2 * x) ^ (1 / 2 : ℝ) ≤ x / Real.log x ^ (3 / 2 : ℝ) := by
    have hlo16 := (isLittleO_log_rpow_atTop (r := (1 / 16 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) zero_lt_one
    have hge14 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually
      (eventually_ge_atTop (16 * K_cw))
    filter_upwards [hlo16, hge14, eventually_gt_atTop (1 : ℝ)] with x hx hxg hx1
    have hx0 : 0 < x := by linarith
    have hL0 : 0 < Real.log x := Real.log_pos hx1
    have hLle : Real.log x ≤ x ^ (1 / 16 : ℝ) := by
      simpa only [Real.norm_eq_abs, one_mul, abs_of_pos hL0,
        abs_of_pos (Real.rpow_pos_of_pos hx0 (1 / 16 : ℝ))] using hx
    have hL4 : Real.log x ^ (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      calc Real.log x ^ (4 : ℝ) ≤ (x ^ (1 / 16 : ℝ)) ^ (4 : ℝ) :=
            Real.rpow_le_rpow hL0.le hLle (by norm_num)
        _ = x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hx0.le]; norm_num
    have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have h2x : (2 * x) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx0.le]
      exact mul_le_mul_of_nonneg_right hsqrt2 (Real.rpow_nonneg hx0.le _)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    have hLcomb : Real.log x ^ (5 / 2 : ℝ) * Real.log x ^ (3 / 2 : ℝ) = Real.log x ^ (4 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    have hxcomb : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
    calc
      8 * K_cw * Real.log x ^ (5 / 2 : ℝ) * (2 * x) ^ (1 / 2 : ℝ) * Real.log x ^ (3 / 2 : ℝ)
          = 8 * K_cw * (Real.log x ^ (5 / 2 : ℝ) * Real.log x ^ (3 / 2 : ℝ)) * (2 * x) ^ (1 / 2 : ℝ) := by ring
      _ = 8 * K_cw * Real.log x ^ (4 : ℝ) * (2 * x) ^ (1 / 2 : ℝ) := by rw [hLcomb]
      _ ≤ 8 * K_cw * x ^ (1 / 4 : ℝ) * (2 * x ^ (1 / 2 : ℝ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL4 (by positivity)) h2x
          (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = (16 * K_cw) * x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) := by ring
      _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxg (Real.rpow_nonneg hx0.le _))
          (Real.rpow_nonneg hx0.le _)
      _ = x := hxcomb
  filter_upwards [eventually_ge_atTop (max (max (Real.exp 1) 16) (4 * (ν.natAbs : ℝ) + 4)),
    h1, h2, h3, h4, h5, h6, h7] with x hx0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hx0),
    (le_max_right _ _).trans ((le_max_left _ _).trans hx0),
    (le_max_right _ _).trans hx0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Upper bound on `∑_{q ∈ Qint X, A_q > 0} B_q`, uniformly in `M ∈ [2 |ν|, log x]` and
`2 |ν| ≤ w ≤ exp((log x)^{1/2})`. -/
theorem upper_sum_AQ_pos_BQ (hBand : Moduli.BandEst) (ν : ℤ) (hν : ν ≠ 0) :
    ∃ C2 x0 : ℝ, 0 < C2 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (M : ℕ), 2 * ν.natAbs ≤ M → (M : ℝ) ≤ Real.log x →
      ∀ (w : ℝ), (2 * ν.natAbs : ℝ) ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        let U : ℕ := ((⌊x⌋₊ : ℤ) + ν).toNat
        let X : ℝ := (U : ℝ) / (M : ℝ)
        (∑ q ∈ Qint X, if 0 < AQ ν x M q then BQ w ν x M q else 0) ≤
          C2 * (x / Real.log x ^ (3 / 2 : ℝ) + (M : ℝ) * x / Real.log x ^ 2) := by
  obtain ⟨CB, hCB, hB⟩ := hBand
  let K_cw : ℝ := Real.exp (CB / Real.log 2 + 3) / Real.log 2
  have hKcw_pos : 0 < K_cw := div_pos (Real.exp_pos _) ModuliAux.log_two_pos
  have hcw_log : ∀ w : ℝ, 2 ≤ w → Moduli.Lw w 1 ≤ K_cw * Real.log (2 * w) := by
    intro w hw
    have h1 := SharpRoughRest1555.cW_upper CB hCB hB hw
    have h2 : Real.log (w + 1) ≤ Real.log (2 * w) := Real.log_le_log (by linarith) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hKcw_pos.le)
  have hcw_sqrt : ∀ x w : ℝ, Real.exp 1 ≤ x → 2 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      Moduli.Lw w 1 ≤ 2 * K_cw * Real.log x ^ (1 / 2 : ℝ) := by
    intro x w hxe hw2 hwhi
    have hL1 : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hxe
      rwa [Real.log_exp] at this
    have hL12 : 1 ≤ Real.log x ^ (1 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have h1 := hcw_log w hw2
    have h2 : Real.log (2 * w) ≤ 2 * Real.log x ^ (1 / 2 : ℝ) := by
      have hle : 2 * w ≤ 2 * Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by linarith
      have hl := Real.log_le_log (by linarith) hle
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hl
      have hl2 : Real.log (2 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have := mul_le_mul_of_nonneg_left h2 hKcw_pos.le
    linarith
  have hX_growth := upper_X_growth ν hKcw_pos
  -- Explicit constant `C2(ν)` independent of `M, w, x`.
  let Cdiag : ℝ := 1800 * Real.exp 48 * F (6 * ν.natAbs) * Real.exp 512 * (32 * K_cw / Real.log 2)
  let Coff : ℝ := 1800 * Real.exp 48 * F (6 * ν.natAbs) * (2 * Real.exp 512) * (64 * K_cw)
  let C2 : ℝ := max (Cdiag + 1) Coff
  have hC2_pos : 0 < C2 := by
    have hFpos : 0 < F (6 * ν.natAbs) := by
      have : 1 ≤ 6 * ν.natAbs := by
        have := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν); omega
      exact lt_of_lt_of_le zero_lt_one (F_ge_one (by omega))
    have hlog2 : 0 < Real.log 2 := ModuliAux.log_two_pos
    have : 0 < Coff := by dsimp [Coff]; positivity
    exact lt_of_lt_of_le this (le_max_right _ _)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hX_growth
  refine ⟨C2, x0, hC2_pos, ?_⟩
  intro x hx M hMlo hMhi w hwlo hwhi U X
  obtain ⟨hxe, hx16, hxν, hlr, hx34, hX15_base, hw_base, hX5_base, hrem_base, herr_base⟩ := hx0 x hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe; rwa [Real.log_exp] at this
  have habs1 : 1 ≤ ν.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hw2 : 2 ≤ w := by
    have : (2 : ℝ) ≤ 2 * (ν.natAbs : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * ν.natAbs)
    linarith
  -- Bounds on `U` and `X = U / M`.
  have hνge : -(ν.natAbs : ℤ) ≤ ν := by rcases Int.natAbs_eq ν with h | h <;> omega
  have hνle : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
  have hU_nonneg : (0 : ℤ) ≤ (⌊x⌋₊ : ℤ) + ν := by
    have h1 : (ν.natAbs : ℝ) + 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.sub_one_lt_floor x]
    have h2 : (ν.natAbs : ℤ) + 1 ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast h1
    omega
  have hUc : (U : ℤ) = (⌊x⌋₊ : ℤ) + ν := Int.toNat_of_nonneg hU_nonneg
  have hUr : (U : ℝ) = (⌊x⌋₊ : ℝ) + (ν : ℝ) := by exact_mod_cast hUc
  have hU_lo : x / 2 ≤ (U : ℝ) := by
    have hfl := Nat.sub_one_lt_floor x
    have hνr : -(ν.natAbs : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hνge
    linarith
  have hU_hi : (U : ℝ) ≤ 2 * x := by
    have hfl := Nat.floor_le hxpos.le
    have hνr : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
      have h' : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ) := Int.cast_le.mpr hνle
      simpa only [Int.cast_natCast] using h'
    linarith
  have hX_lo1 : x / (2 * Real.log x) ≤ X := by
    dsimp [X]
    calc x / (2 * Real.log x) = (x / 2) / Real.log x := by ring
      _ ≤ (U : ℝ) / Real.log x := div_le_div_of_nonneg_right hU_lo hLpos.le
      _ ≤ (U : ℝ) / (M : ℝ) := div_le_div_of_nonneg_left (by positivity) hMpos hMhi
  have hX_lo : x ^ (3 / 4 : ℝ) ≤ X := hx34.trans hX_lo1
  have hX_hi : X ≤ 2 * x := by
    dsimp [X]
    have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    calc (U : ℝ) / (M : ℝ) ≤ (U : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hM1R
      _ = (U : ℝ) := div_one _
      _ ≤ 2 * x := hU_hi
  have hXpos : 0 < X := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hX_lo
  have hX16 : 16 ≤ X := by
    have h1 : (2 : ℝ) ≤ X ^ (1 / 15 : ℝ) :=
      hX15_base.trans (Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hX_lo (by norm_num))
    have h2 : (2 : ℝ) ^ (15 : ℕ) ≤ (X ^ (1 / 15 : ℝ)) ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 15
    have hrhs : (X ^ (1 / 15 : ℝ)) ^ (15 : ℕ) = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    rw [hrhs] at h2
    norm_num at h2
    linarith
  have hlogX_lo : Real.log x / 2 ≤ Real.log X := by
    have h1 := Real.log_le_log (by positivity) hX_lo1
    rw [Real.log_div hxpos.ne' (by positivity)] at h1
    linarith
  have hX15 : 2 ≤ X ^ (1 / 15 : ℝ) :=
    hX15_base.trans (Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hX_lo (by norm_num))
  have hw_le : w ≤ X ^ (1 / 15 : ℝ) :=
    hwhi.trans (hw_base.trans (Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hX_lo (by norm_num)))
  have hX_big : X ^ (1 / 5 : ℝ) + (ν.natAbs : ℝ) < X / 2 := by
    -- Since `t ↦ t/2 - t^{1/5}` is increasing for `t ≥ 16`: `X/2 - X^{1/5} ≥ X_0/2 - X_0^{1/5}`!
    have h1 : X ^ (1 / 5 : ℝ) / X ≤ (x ^ (3 / 4 : ℝ)) ^ (1 / 5 : ℝ) / (x ^ (3 / 4 : ℝ)) := by
      have hx34p : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
      rw [show X ^ (1 / 5 : ℝ) / X = X ^ (-(4 / 5 : ℝ)) by
        conv_lhs => rhs; rw [← Real.rpow_one X]
        rw [← Real.rpow_sub hXpos]; norm_num]
      rw [show (x ^ (3 / 4 : ℝ)) ^ (1 / 5 : ℝ) / (x ^ (3 / 4 : ℝ)) = (x ^ (3 / 4 : ℝ)) ^ (-(4 / 5 : ℝ)) by
        conv_lhs => rhs; rw [← Real.rpow_one (x ^ (3 / 4 : ℝ))]
        rw [← Real.rpow_sub hx34p]; norm_num]
      rw [Real.rpow_neg hXpos.le, Real.rpow_neg hx34p.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx34p _) (Real.rpow_le_rpow hx34p.le hX_lo (by norm_num))
    have hx34p : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have h2 : (x ^ (3 / 4 : ℝ)) ^ (1 / 5 : ℝ) / (x ^ (3 / 4 : ℝ)) + (ν.natAbs : ℝ) / (x ^ (3 / 4 : ℝ)) < 1 / 2 := by
      rw [← add_div, div_lt_iff₀ hx34p]; linarith
    have h3 : (ν.natAbs : ℝ) / X ≤ (ν.natAbs : ℝ) / (x ^ (3 / 4 : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hx34p hX_lo
    have h4 : X ^ (1 / 5 : ℝ) / X + (ν.natAbs : ℝ) / X < 1 / 2 := by linarith
    rw [← add_div, div_lt_iff₀ hXpos] at h4
    linarith
  have hrem_le : X ^ (2 / 5 : ℝ) * (1 + Real.log (X ^ (2 / 5 : ℝ))) ^ 9 ≤ X ^ (1 / 2 : ℝ) := by
    have hlog_le : 1 + Real.log (X ^ (2 / 5 : ℝ)) ≤ 1 + Real.log (2 * x) := by
      have h1 : X ^ (2 / 5 : ℝ) ≤ X := by
        conv_rhs => rw [← Real.rpow_one X]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) (h1.trans hX_hi)
      linarith
    have hpow : (1 + Real.log (X ^ (2 / 5 : ℝ))) ^ 9 ≤ X ^ (1 / 10 : ℝ) := by
      have hnn : 0 ≤ 1 + Real.log (X ^ (2 / 5 : ℝ)) := by
        have := Real.log_nonneg (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ X) (by norm_num : (0 : ℝ) ≤ 2 / 5))
        linarith
      calc (1 + Real.log (X ^ (2 / 5 : ℝ))) ^ 9 ≤ (1 + Real.log (2 * x)) ^ 9 := pow_le_pow_left₀ hnn hlog_le 9
        _ ≤ (x ^ (3 / 4 : ℝ)) ^ (1 / 10 : ℝ) := hrem_base
        _ ≤ X ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hX_lo (by norm_num)
    calc X ^ (2 / 5 : ℝ) * (1 + Real.log (X ^ (2 / 5 : ℝ))) ^ 9
        ≤ X ^ (2 / 5 : ℝ) * X ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hXpos.le _)
      _ = X ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  -- 1. Bound `∑_{q ∈ Qint X, A_q > 0} B_q ≤ c_w * ∑_{m1, m2 < 2M} T(m1, m2)`.
  let N := 2 * M - 1
  have hsum_T :
      (∑ q ∈ Qint X, if 0 < AQ ν x M q then BQ w ν x M q else 0) ≤
      Moduli.Lw w 1 * ∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N, ((Tset ν X w m1 m2).card : ℝ) := by
    have hswap :
        Moduli.Lw w 1 * ∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N, ((Tset ν X w m1 m2).card : ℝ) =
        ∑ q ∈ Qint X, Moduli.Lw w 1 * ∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N,
          if (shiftM m1 ν q).Prime ∧ ∀ p ∈ (shiftM m2 ν q).primeFactors, w < (p : ℝ) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      have h1 : ∀ m1 ∈ Icc 1 N,
          Moduli.Lw w 1 * ∑ m2 ∈ Icc 1 N, ((Tset ν X w m1 m2).card : ℝ) =
          ∑ m2 ∈ Icc 1 N, ∑ q ∈ Qint X, Moduli.Lw w 1 *
            (if (shiftM m1 ν q).Prime ∧ ∀ p ∈ (shiftM m2 ν q).primeFactors, w < (p : ℝ) then (1 : ℝ) else 0) := by
        intro m1 _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m2 _ => ?_)
        rw [Tset, ← Finset.sum_boole, Finset.mul_sum]
      rw [Finset.sum_congr rfl h1]
      trans (∑ m1 ∈ Icc 1 N, ∑ q ∈ Qint X, ∑ m2 ∈ Icc 1 N, Moduli.Lw w 1 *
          (if (shiftM m1 ν q).Prime ∧ ∀ p ∈ (shiftM m2 ν q).primeFactors, w < (p : ℝ) then (1 : ℝ) else 0))
      · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m1 _ => (Finset.mul_sum _ _ _).symm)
    rw [hswap]
    refine Finset.sum_le_sum (fun q hq => ?_)
    by_cases hApos : 0 < AQ ν x M q
    · rw [ite_eq_left hApos]
      -- Since `AQ ν x M q > 0`, some `m1 ∈ Icc 1 N` has `(shiftM m1 ν q).Prime`.
      have hex : ∃ m1 ∈ Icc 1 N, (shiftM m1 ν q).Prime := by
        by_contra hnone; push Not at hnone
        have hA0 : AQ ν x M q = 0 := by
          unfold AQ
          apply Finset.sum_eq_zero
          intro m1 hm1
          have hsh : (((m1 * q : ℕ) : ℤ) - ν).toNat = shiftM m1 ν q := by unfold shiftM; push_cast; rfl
          rw [ite_eq_right (fun h => hnone m1 hm1 (hsh ▸ h.2.2))]
        linarith
      obtain ⟨m1, hm1, hm1P⟩ := hex
      have hterm_le : BQ w ν x M q ≤
          Moduli.Lw w 1 * ∑ m2 ∈ Icc 1 N,
            if (shiftM m1 ν q).Prime ∧ ∀ p ∈ (shiftM m2 ν q).primeFactors, w < (p : ℝ) then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        unfold BQ
        refine Finset.sum_le_sum (fun m2 _ => ?_)
        have hsh : (((m2 * q : ℕ) : ℤ) - ν).toNat = shiftM m2 ν q := by unfold shiftM; push_cast; rfl
        by_cases hc : 1 ≤ ((m2 * q : ℕ) : ℤ) - ν ∧ ((m2 * q : ℕ) : ℤ) - ν ≤ (⌊x⌋₊ : ℤ)
        · rw [ite_eq_left hc, hsh]
          by_cases hr : ∀ p ∈ (shiftM m2 ν q).primeFactors, w < (p : ℝ)
          · rw [ite_eq_left ⟨hm1P, hr⟩, mul_one, SharpRoughRest1555.Lw_of_rough hr]
          · rw [ite_eq_right (fun h => hr h.2), mul_zero]
            unfold Moduli.Lw; rw [ite_eq_right hr, mul_zero]
        · rw [ite_eq_right hc]
          have := (SharpRoughRest1555.Lw_one_pos w).le
          split_ifs <;> linarith
      have hle_sum :
          (∑ m2 ∈ Icc 1 N, if (shiftM m1 ν q).Prime ∧ ∀ p ∈ (shiftM m2 ν q).primeFactors, w < (p : ℝ) then (1 : ℝ) else 0) ≤
          ∑ m1' ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N,
            if (shiftM m1' ν q).Prime ∧ ∀ p ∈ (shiftM m2 ν q).primeFactors, w < (p : ℝ) then (1 : ℝ) else 0 :=
        Finset.single_le_sum
          (f := fun m1' => ∑ m2 ∈ Icc 1 N,
            if (shiftM m1' ν q).Prime ∧ ∀ p ∈ (shiftM m2 ν q).primeFactors, w < (p : ℝ) then (1 : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hm1
      exact hterm_le.trans (mul_le_mul_of_nonneg_left hle_sum (SharpRoughRest1555.Lw_one_pos w).le)
    · rw [ite_eq_right hApos]
      exact mul_nonneg (SharpRoughRest1555.Lw_one_pos w).le
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  -- 2. Apply `T_upper_bound` to every `(m1, m2)` and split diagonal vs off-diagonal.
  have hcw_le1 : Moduli.Lw w 1 ≤ K_cw * Real.log (2 * w) := hcw_log w hw2
  have hcw_le2 : Moduli.Lw w 1 ≤ 2 * K_cw * Real.log x ^ (1 / 2 : ℝ) := hcw_sqrt x w hxe hw2 hwhi
  have hMX_le : (M : ℝ) * X ≤ 2 * x := by
    have : (M : ℝ) * X = (U : ℝ) := by dsimp [X]; field_simp
    linarith
  have hN_le : (N : ℝ) ≤ 2 * (M : ℝ) := by dsimp [N]; exact_mod_cast (by omega : 2 * M - 1 ≤ 2 * M)
  have hlog2 : 0 < Real.log 2 := ModuliAux.log_two_pos
  have hlog2w : 0 < Real.log (2 * w) := Real.log_pos (by linarith)
  have hlogX2 : Real.log x ^ 2 / 4 ≤ Real.log X ^ 2 := by
    have : (Real.log x / 2) ^ 2 ≤ Real.log X ^ 2 := pow_le_pow_left₀ (by positivity) hlogX_lo 2
    linarith
  have h6ν0 : 6 * ν.natAbs ≠ 0 := by omega
  have hT_all : ∀ m1 ∈ Icc 1 N, ∀ m2 ∈ Icc 1 N,
      Moduli.Lw w 1 * ((Tset ν X w m1 m2).card : ℝ) ≤
        (if m1 = m2 then
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X / Real.log x ^ (3 / 2 : ℝ)
        else
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
            (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2) +
        (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ) := by
    intro m1 hm1 m2 hm2
    have hm1_1 : 1 ≤ m1 := (mem_Icc.mp hm1).1
    have hm2_1 : 1 ≤ m2 := (mem_Icc.mp hm2).1
    have hT := T_upper_bound hν hm1_1 hm2_1 (by linarith) hX16 hX_big hw_le hX15 hrem_le
    have hcw_nn := (SharpRoughRest1555.Lw_one_pos w).le
    have h1 := mul_le_mul_of_nonneg_left hT hcw_nn
    rw [mul_add] at h1
    have herr_part : Moduli.Lw w 1 * X ^ (1 / 2 : ℝ) ≤ (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hcw_le2 (Real.rpow_nonneg hXpos.le _)
    have hmain_part :
        Moduli.Lw w 1 * (1800 * Real.exp 48 * F (Kval ν m1 m2) * X /
          (Real.log (2 * vval w m1 m2) * Real.log X ^ 2)) ≤
        if m1 = m2 then
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X / Real.log x ^ (3 / 2 : ℝ)
        else
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
            (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2 := by
      by_cases heq : m1 = m2
      · rw [ite_eq_left heq]
        have hK_le : F (Kval ν m1 m2) ≤ F (6 * ν.natAbs) * F m1 := by
          unfold Kval; rw [ite_eq_left heq]
          rw [show 6 * m1 * ν.natAbs = (6 * ν.natAbs) * m1 by ring]
          exact F_mul_le h6ν0 (by omega)
        have hv_eq : 2 * vval w m1 m2 = 2 := by unfold vval; rw [ite_eq_left heq]; norm_num
        rw [hv_eq]
        have hLsplit : Real.log x ^ (1 / 2 : ℝ) / Real.log x ^ 2 = 1 / Real.log x ^ (3 / 2 : ℝ) := by
          have h2 : Real.log x ^ (2 : ℕ) = Real.log x ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          rw [h2, div_eq_div_iff (Real.rpow_pos_of_pos hLpos _).ne' (Real.rpow_pos_of_pos hLpos _).ne',
            one_mul, ← Real.rpow_add hLpos]; norm_num
        have hden_le : Real.log 2 * (Real.log x ^ 2 / 4) ≤ Real.log 2 * Real.log X ^ 2 :=
          mul_le_mul_of_nonneg_left hlogX2 hlog2.le
        have hFK_nn : 0 ≤ F (Kval ν m1 m2) := by
          unfold Kval; rw [ite_eq_left heq]
          exact le_trans zero_le_one (F_ge_one (Nat.mul_pos (Nat.mul_pos (by norm_num) hm1_1) habs1).ne')
        have hF6_nn : 0 ≤ F (6 * ν.natAbs) := le_trans zero_le_one (F_ge_one h6ν0)
        have hFm1_nn : 0 ≤ F m1 := le_trans zero_le_one (F_ge_one (by omega))
        calc
          Moduli.Lw w 1 * (1800 * Real.exp 48 * F (Kval ν m1 m2) * X / (Real.log 2 * Real.log X ^ 2))
              ≤ (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) *
                (1800 * Real.exp 48 * (F (6 * ν.natAbs) * F m1) * X / (Real.log 2 * (Real.log x ^ 2 / 4))) := by
            apply mul_le_mul hcw_le2 _ (by positivity) (by positivity)
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by positivity)) hXpos.le)
              (by positivity) hden_le
          _ = (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X *
                (Real.log x ^ (1 / 2 : ℝ) / Real.log x ^ 2) := by ring
          _ = (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X /
                Real.log x ^ (3 / 2 : ℝ) := by rw [hLsplit]; ring
      · rw [ite_eq_right heq]
        have hd0 : Int.natAbs ((m1 : ℤ) - (m2 : ℤ)) ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
        have hF6_nn : 0 ≤ F (6 * ν.natAbs) := le_trans zero_le_one (F_ge_one h6ν0)
        have hFm1_nn : 0 ≤ F m1 := le_trans zero_le_one (F_ge_one (by omega))
        have hFm2_nn : 0 ≤ F m2 := le_trans zero_le_one (F_ge_one (by omega))
        have hFd_nn : 0 ≤ F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) := le_trans zero_le_one (F_ge_one hd0)
        have hK_le : F (Kval ν m1 m2) ≤
            F (6 * ν.natAbs) * (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) := by
          unfold Kval; rw [ite_eq_right heq]
          rw [show 6 * m1 * m2 * Int.natAbs ((m1 : ℤ) - (m2 : ℤ)) * ν.natAbs =
              (6 * ν.natAbs) * (m1 * m2 * Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) by ring]
          have hm1_0 : m1 ≠ 0 := by omega
          have hm2_0 : m2 ≠ 0 := by omega
          have h1 := F_mul_le h6ν0 (mul_ne_zero (mul_ne_zero hm1_0 hm2_0) hd0)
          have h2 := F_mul_le (mul_ne_zero hm1_0 hm2_0) hd0
          have h3 := F_mul_le hm1_0 hm2_0
          calc F ((6 * ν.natAbs) * (m1 * m2 * Int.natAbs ((m1 : ℤ) - (m2 : ℤ))))
              ≤ F (6 * ν.natAbs) * F (m1 * m2 * Int.natAbs ((m1 : ℤ) - (m2 : ℤ))) := h1
            _ ≤ F (6 * ν.natAbs) * (F (m1 * m2) * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) :=
                mul_le_mul_of_nonneg_left h2 hF6_nn
            _ ≤ F (6 * ν.natAbs) * (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hFd_nn) hF6_nn
        have hv_eq : 2 * vval w m1 m2 = 2 * w := by unfold vval; rw [ite_eq_right heq]
        rw [hv_eq]
        have hden_le : Real.log (2 * w) * (Real.log x ^ 2 / 4) ≤ Real.log (2 * w) * Real.log X ^ 2 :=
          mul_le_mul_of_nonneg_left hlogX2 hlog2w.le
        have hFK_nn : 0 ≤ F (Kval ν m1 m2) := by
          unfold Kval; rw [ite_eq_right heq]
          exact le_trans zero_le_one (F_ge_one (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (by norm_num) (by omega)) (by omega)) hd0) (by omega)))
        calc
          Moduli.Lw w 1 * (1800 * Real.exp 48 * F (Kval ν m1 m2) * X / (Real.log (2 * w) * Real.log X ^ 2))
              ≤ (K_cw * Real.log (2 * w)) *
                (1800 * Real.exp 48 * (F (6 * ν.natAbs) * (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ))))) * X /
                  (Real.log (2 * w) * (Real.log x ^ 2 / 4))) := by
            apply mul_le_mul hcw_le1 _ (by positivity) (by positivity)
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by positivity)) hXpos.le)
              (by positivity) hden_le
          _ = (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
                (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2 := by
            field_simp [hlog2w.ne']
    linarith
  -- 3. Sum over `m1, m2 ∈ Icc 1 N` using `sum_F_le` and `sum_F_triple_le`.
  have hsum_split :
      Moduli.Lw w 1 * ∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N, ((Tset ν X w m1 m2).card : ℝ) ≤
        Cdiag * (x / Real.log x ^ (3 / 2 : ℝ)) +
        Coff * ((M : ℝ) * x / Real.log x ^ 2) +
        (x / Real.log x ^ (3 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    have hstep1 :
        (∑ m1 ∈ Icc 1 N, Moduli.Lw w 1 * ∑ m2 ∈ Icc 1 N, ((Tset ν X w m1 m2).card : ℝ)) ≤
        (∑ m1 ∈ Icc 1 N,
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X / Real.log x ^ (3 / 2 : ℝ)) +
        (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
            (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2) +
        (∑ _m1 ∈ Icc 1 N, ∑ _m2 ∈ Icc 1 N, (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun m1 hm1 => ?_)
      rw [Finset.mul_sum]
      calc
        (∑ m2 ∈ Icc 1 N, Moduli.Lw w 1 * ((Tset ν X w m1 m2).card : ℝ))
            ≤ ∑ m2 ∈ Icc 1 N,
              ((if m1 = m2 then
                (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X / Real.log x ^ (3 / 2 : ℝ)
              else
                (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
                  (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2) +
              (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum (fun m2 hm2 => hT_all m1 hm1 m2 hm2)
        _ = (∑ m2 ∈ Icc 1 N, if m1 = m2 then
              (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X / Real.log x ^ (3 / 2 : ℝ)
            else
              (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
                (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2) +
            (∑ _m2 ∈ Icc 1 N, (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ)) :=
          Finset.sum_add_distrib
        _ = (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X / Real.log x ^ (3 / 2 : ℝ) +
            (∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
              (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
                (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2) +
            (∑ _m2 ∈ Icc 1 N, (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ)) := by
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun m2 => m1 = m2)]
          have hdiag_f : (Icc 1 N).filter (fun m2 => m1 = m2) = {m1} := by
            ext m2; simp only [mem_filter, mem_singleton]
            exact ⟨fun h => h.2.symm, fun h => by subst h; exact ⟨hm1, rfl⟩⟩
          have hoff_f : (Icc 1 N).filter (fun m2 => ¬ m1 = m2) = (Icc 1 N).filter (· ≠ m1) := by
            ext m2; simp only [mem_filter]; tauto
          rw [hdiag_f, hoff_f, Finset.sum_singleton, ite_eq_left rfl]
          congr 1
          refine Finset.sum_congr rfl (fun m2 hm2 => ?_)
          rw [ite_eq_right (Ne.symm (mem_filter.mp hm2).2)]
    have hdiag_bd :
        (∑ m1 ∈ Icc 1 N,
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X / Real.log x ^ (3 / 2 : ℝ)) ≤
        Cdiag * (x / Real.log x ^ (3 / 2 : ℝ)) := by
      have hfactor :
          (∑ m1 ∈ Icc 1 N,
            (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) * F m1 * X / Real.log x ^ (3 / 2 : ℝ)) =
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) *
            (∑ m1 ∈ Icc 1 N, F m1) * X / Real.log x ^ (3 / 2 : ℝ) := by
        rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor]
      have hFsum : (∑ m1 ∈ Icc 1 N, F m1) ≤ Real.exp 512 * (2 * (M : ℝ)) :=
        (sum_F_le N).trans (mul_le_mul_of_nonneg_left hN_le (Real.exp_pos _).le)
      have hF6 : 0 ≤ F (6 * ν.natAbs) := le_trans zero_le_one (F_ge_one h6ν0)
      have hconst_nn : 0 ≤ 1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2) := by positivity
      calc
        _ ≤ (1800 * Real.exp 48 * F (6 * ν.natAbs) * (8 * K_cw / Real.log 2)) *
              (Real.exp 512 * (2 * (M : ℝ))) * X / Real.log x ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFsum hconst_nn) hXpos.le)
            (Real.rpow_nonneg hLpos.le _)
        _ = (1800 * Real.exp 48 * F (6 * ν.natAbs) * Real.exp 512 * (16 * K_cw / Real.log 2)) *
              ((M : ℝ) * X) / Real.log x ^ (3 / 2 : ℝ) := by ring
        _ ≤ (1800 * Real.exp 48 * F (6 * ν.natAbs) * Real.exp 512 * (16 * K_cw / Real.log 2)) *
              (2 * x) / Real.log x ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMX_le (by positivity))
            (Real.rpow_nonneg hLpos.le _)
        _ = Cdiag * (x / Real.log x ^ (3 / 2 : ℝ)) := by dsimp [Cdiag]; ring
    have hoff_bd :
        (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
            (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2) ≤
        Coff * ((M : ℝ) * x / Real.log x ^ 2) := by
      have hfactor :
          (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
            (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
              (F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2) =
          (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
            (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
              F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) * X / Real.log x ^ 2 := by
        simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor]
      have hFtrip : (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).filter (· ≠ m1),
            F m1 * F m2 * F (Int.natAbs ((m1 : ℤ) - (m2 : ℤ)))) ≤
          2 * Real.exp 512 * (4 * (M : ℝ) ^ 2) := by
        have hsq : (N : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2; linarith
        exact (sum_F_triple_le N).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      have hF6 : 0 ≤ F (6 * ν.natAbs) := le_trans zero_le_one (F_ge_one h6ν0)
      calc
        _ ≤ (1800 * Real.exp 48 * F (6 * ν.natAbs) * (4 * K_cw)) *
              (2 * Real.exp 512 * (4 * (M : ℝ) ^ 2)) * X / Real.log x ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFtrip (by positivity)) hXpos.le)
            (sq_nonneg _)
        _ = (1800 * Real.exp 48 * F (6 * ν.natAbs) * (2 * Real.exp 512) * (16 * K_cw)) *
              ((M : ℝ) * ((M : ℝ) * X)) / Real.log x ^ 2 := by ring
        _ ≤ (1800 * Real.exp 48 * F (6 * ν.natAbs) * (2 * Real.exp 512) * (16 * K_cw)) *
              ((M : ℝ) * (2 * x)) / Real.log x ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMX_le hMpos.le) (by positivity))
            (sq_nonneg _)
        _ = (1800 * Real.exp 48 * F (6 * ν.natAbs) * (2 * Real.exp 512) * (32 * K_cw)) *
              ((M : ℝ) * x / Real.log x ^ 2) := by ring
        _ ≤ Coff * ((M : ℝ) * x / Real.log x ^ 2) := by
          dsimp [Coff]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hnn : 0 ≤ 1800 * Real.exp 48 * F (6 * ν.natAbs) * (2 * Real.exp 512) * K_cw := by positivity
          linarith
    have herr_bd :
        (∑ _m1 ∈ Icc 1 N, ∑ _m2 ∈ Icc 1 N, (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ)) ≤
        x / Real.log x ^ (3 / 2 : ℝ) := by
      have hcardN : ((Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
      simp only [Finset.sum_const, nsmul_eq_mul, hcardN]
      have hNsq : (N : ℝ) * (N : ℝ) ≤ 4 * Real.log x ^ (2 : ℝ) := by
        have h1 : (N : ℝ) ≤ 2 * Real.log x := hN_le.trans (by linarith)
        rw [Real.rpow_two]
        calc (N : ℝ) * (N : ℝ) ≤ (2 * Real.log x) * (2 * Real.log x) :=
              mul_le_mul h1 h1 (Nat.cast_nonneg N) (by positivity)
          _ = 4 * Real.log x ^ 2 := by ring
      have hX12 : X ^ (1 / 2 : ℝ) ≤ (2 * x) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hXpos.le hX_hi (by norm_num)
      have hL52 : Real.log x ^ (2 : ℝ) * Real.log x ^ (1 / 2 : ℝ) = Real.log x ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      calc
        (N : ℝ) * ((N : ℝ) * (2 * K_cw * Real.log x ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)))
            = ((N : ℝ) * (N : ℝ)) * (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ) := by ring
        _ ≤ (4 * Real.log x ^ (2 : ℝ)) * (2 * K_cw * Real.log x ^ (1 / 2 : ℝ)) * (2 * x) ^ (1 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNsq (by positivity)) hX12
            (Real.rpow_nonneg hXpos.le _) (by positivity)
        _ = 8 * K_cw * (Real.log x ^ (2 : ℝ) * Real.log x ^ (1 / 2 : ℝ)) * (2 * x) ^ (1 / 2 : ℝ) := by ring
        _ = 8 * K_cw * Real.log x ^ (5 / 2 : ℝ) * (2 * x) ^ (1 / 2 : ℝ) := by rw [hL52]
        _ ≤ x / Real.log x ^ (3 / 2 : ℝ) := herr_base
    linarith
  have hfinal :
      Cdiag * (x / Real.log x ^ (3 / 2 : ℝ)) + Coff * ((M : ℝ) * x / Real.log x ^ 2) +
        x / Real.log x ^ (3 / 2 : ℝ) ≤
      C2 * (x / Real.log x ^ (3 / 2 : ℝ) + (M : ℝ) * x / Real.log x ^ 2) := by
    have h1 : Cdiag + 1 ≤ C2 := le_max_left _ _
    have h2 : Coff ≤ C2 := le_max_right _ _
    have hp1 : 0 ≤ x / Real.log x ^ (3 / 2 : ℝ) := by positivity
    have hp2 : 0 ≤ (M : ℝ) * x / Real.log x ^ 2 := by positivity
    calc Cdiag * (x / Real.log x ^ (3 / 2 : ℝ)) + Coff * ((M : ℝ) * x / Real.log x ^ 2) +
            x / Real.log x ^ (3 / 2 : ℝ)
        = (Cdiag + 1) * (x / Real.log x ^ (3 / 2 : ℝ)) + Coff * ((M : ℝ) * x / Real.log x ^ 2) := by ring
      _ ≤ C2 * (x / Real.log x ^ (3 / 2 : ℝ)) + C2 * ((M : ℝ) * x / Real.log x ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hp1) (mul_le_mul_of_nonneg_right h2 hp2)
      _ = C2 * (x / Real.log x ^ (3 / 2 : ℝ) + (M : ℝ) * x / Real.log x ^ 2) := by ring
  exact (hsum_T.trans hsum_split).trans hfinal

end SharpLogUpper

