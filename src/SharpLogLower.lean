import SharpLogAvg
import SharpRough1554
import SharpRoughRest1555
import AuditFundLemma

/-!
# Lower bound on `∑_{q ∈ (X/2, X]} B_q` for Proposition 4 (second sentence)

For any `ν ≠ 0`, `M` with `2 |ν| ≤ M`, `X = U / M` large, and `2 |ν| ≤ w ≤ exp((log x)^{1/2})`:
- `admSet ν M = {m ∈ [1, M] : (m, |ν|) = 1, m ≢ ν (mod 2)}` has at least `M / (4 |ν|)` elements;
- For `m ∉ admSet`, `aN w ν x (m * q) = 0`, so `Δ_q = A_q - B_q` and `|Δ_q| ≥ B_q - 1_{A_q > 0} B_q`;
- For each `m ∈ admSet ν M`, the Fundamental Lemma (`AuditFundLemma.lower`) combined with
 Bombieri–Vinogradov (`OwnerBVBridge.bvIn`), Mertens (`OwnerModuliHyps.bandEst`), and dyadic
 primes (`OwnerModuliHyps.dyadicIn`) yields `c_w * #{q ∈ Q_X : P^-(m q - ν) > w} ≥ (c0/8) X / log X`,
 uniformly in `m, M, w`.
- Summing over `m ∈ admSet ν M` gives `∑_{q ∈ Q_X} B_q ≥ c1(ν) * x / log x`.
-/

namespace SharpLogLower

open Finset Filter SharpLogAvg SharpAvg1551

/-- Admissible multipliers `m ∈ [1, M]` with `(m, |ν|) = 1` and `m ≢ ν (mod 2)`. -/
def admSet (ν : ℤ) (M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun m => Nat.Coprime m ν.natAbs ∧ m % 2 ≠ ν.natAbs % 2)

/-- `admSet ν M` has at least `M / (4 |ν|)` elements once `2 |ν| ≤ M`. -/
theorem admSet_card_ge {ν : ℤ} (hν : ν ≠ 0) {M : ℕ} (hM : 2 * ν.natAbs ≤ M) :
    (M : ℝ) / (4 * (ν.natAbs : ℝ)) ≤ ((admSet ν M).card : ℝ) := by
  have habs : 1 ≤ ν.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)
  let r0 : ℕ := if ν.natAbs % 2 = 0 then 1 else 2
  have hr0_pos : 1 ≤ r0 := by dsimp [r0]; split_ifs <;> omega
  have hr0_le : r0 ≤ 2 := by dsimp [r0]; split_ifs <;> omega
  have hr0_par : r0 % 2 ≠ ν.natAbs % 2 := by dsimp [r0]; split_ifs <;> omega
  have hr0_cop : Nat.Coprime r0 ν.natAbs := by
    dsimp [r0]
    split_ifs with he
    · exact Nat.coprime_one_left _
    · exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  let d : ℕ := 2 * ν.natAbs
  let q : ℕ := M / d
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hq_ge : 1 ≤ q := Nat.div_pos hM hd_pos
  have hcard : q ≤ (admSet ν M).card := by
    rw [← Finset.card_range q]
    refine Finset.card_le_card_of_injOn (fun k => r0 + d * k) ?_ ?_
    · intro k hk
      have hklt : k < q := mem_range.mp hk
      have hle : r0 + d * k ≤ M := by
        have h1 : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left d hklt
        have h2 : d * q ≤ M := Nat.mul_div_le M d
        have h3 : r0 ≤ d := by dsimp [d]; omega
        calc r0 + d * k ≤ d + d * k := Nat.add_le_add_right h3 _
          _ = d * (k + 1) := by ring
          _ ≤ M := h1.trans h2
      have hcop : Nat.Coprime (r0 + d * k) ν.natAbs := by
        have : r0 + d * k = r0 + (2 * k) * ν.natAbs := by dsimp [d]; ring
        rw [this]
        exact (Nat.coprime_add_mul_right_left r0 ν.natAbs (2 * k)).mpr hr0_cop
      have hpar : (r0 + d * k) % 2 ≠ ν.natAbs % 2 := by
        have h1 : (r0 + d * k) % 2 = r0 % 2 := by
          rw [show d * k = 2 * (ν.natAbs * k) by dsimp [d]; ring, Nat.add_mul_mod_self_left]
        rw [h1]; exact hr0_par
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_right_of_le hr0_pos, hle⟩, hcop, hpar⟩
    · intro k1 _ k2 _ heq
      change r0 + d * k1 = r0 + d * k2 at heq
      have : d * k1 = d * k2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hd_pos this
  have hM_le : M ≤ 2 * d * q := by
    have hdiv := Nat.div_add_mod M d
    have hmod : M % d < d := Nat.mod_lt M hd_pos
    have : d ≤ d * q := by simpa using Nat.mul_le_mul_left d hq_ge
    dsimp [q] at *
    linarith
  have hMR : (M : ℝ) ≤ 4 * (ν.natAbs : ℝ) * (q : ℝ) := by
    have : (M : ℝ) ≤ ((2 * d * q : ℕ) : ℝ) := by exact_mod_cast hM_le
    push_cast [d] at this
    linarith
  have hcardR : (q : ℝ) ≤ ((admSet ν M).card : ℝ) := by exact_mod_cast hcard
  have hden : (0 : ℝ) < 4 * (ν.natAbs : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

/-- If `m` is not admissible (`¬(Coprime m |ν| ∧ m % 2 ≠ |ν| % 2)`), `w ≥ 2 |ν|`, and `q` is a
prime `> 2 |ν| + 2`, then `m * q - ν` is divisible by a prime `p ≤ w` strictly smaller than it,
so both the prime indicator and `Λ_w` vanish at `m * q - ν`. -/
lemma non_adm_vanish {ν : ℤ} (hν : ν ≠ 0) {w : ℝ} (hw : (2 * ν.natAbs : ℝ) ≤ w)
    {m q : ℕ} (hm : 1 ≤ m) (hqP : q.Prime) (hqBig : 2 * ν.natAbs + 2 < q)
    (hbad : ¬ (Nat.Coprime m ν.natAbs ∧ m % 2 ≠ ν.natAbs % 2)) :
    let n := ((m : ℤ) * (q : ℤ) - ν).toNat
    ¬ n.Prime ∧ Moduli.Lw w n = 0 := by
  intro n
  have hpos : (ν.natAbs + 2 : ℤ) < (m : ℤ) * (q : ℤ) - ν := by
    have hmq : (q : ℤ) ≤ (m : ℤ) * (q : ℤ) := by
      have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      nlinarith [hqP.pos]
    have hνle : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
    have hqb : (2 * ν.natAbs + 2 : ℤ) < (q : ℤ) := by exact_mod_cast hqBig
    omega
  have hn_cast : (n : ℤ) = (m : ℤ) * (q : ℤ) - ν := Int.toNat_of_nonneg (by omega)
  have hn_gt : ν.natAbs + 2 < n := by omega
  have kill : ∀ p : ℕ, p.Prime → p ∣ n → p < n → (p : ℝ) ≤ w → ¬ n.Prime ∧ Moduli.Lw w n = 0 := by
    intro p hp hpd hlt hpw
    refine ⟨fun hnp => ?_, ?_⟩
    · have := (hnp.eq_one_or_self_of_dvd p hpd).resolve_left hp.ne_one; omega
    · unfold Moduli.Lw
      rw [ite_eq_right]
      · ring
      · push Not
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, hpw⟩
  by_cases hcop : Nat.Coprime m ν.natAbs
  · have hpar : m % 2 = ν.natAbs % 2 := by tauto
    have hq_odd : q % 2 = 1 := hqP.eq_two_or_odd.resolve_left (by omega)
    have hd2Z : (2 : ℤ) ∣ (m : ℤ) * (q : ℤ) - ν := by
      have hν2 : (ν % 2) = ((ν.natAbs % 2 : ℕ) : ℤ) := by
        rcases Int.natAbs_eq ν with h | h <;> omega
      have hmq2 : ((m : ℤ) * (q : ℤ)) % 2 = ((m % 2 : ℕ) : ℤ) := by
        have : (m * q) % 2 = m % 2 := by rw [Nat.mul_mod, hq_odd]; omega
        exact_mod_cast this
      omega
    have hd2 : 2 ∣ n := by
      rw [← Int.natCast_dvd_natCast, hn_cast]; exact hd2Z
    have h2w : (2 : ℝ) ≤ w := by
      have : 1 ≤ ν.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)
      have : (2 : ℝ) ≤ 2 * (ν.natAbs : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * ν.natAbs)
      linarith
    exact kill 2 Nat.prime_two hd2 (by omega) h2w
  · let g := Nat.gcd m ν.natAbs
    have hg1 : g ≠ 1 := hcop
    let p := g.minFac
    have hp : p.Prime := Nat.minFac_prime hg1
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hpm : p ∣ m := hpg.trans (Nat.gcd_dvd_left m ν.natAbs)
    have hpν : p ∣ ν.natAbs := hpg.trans (Nat.gcd_dvd_right m ν.natAbs)
    have hpνZ : (p : ℤ) ∣ ν := Int.natCast_dvd.mpr hpν
    have hpmZ : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
    have hpdZ : (p : ℤ) ∣ (m : ℤ) * (q : ℤ) - ν := dvd_sub (dvd_mul_of_dvd_left hpmZ _) hpνZ
    have hpd : p ∣ n := by
      rw [← Int.natCast_dvd_natCast, hn_cast]; exact hpdZ
    have hple : p ≤ ν.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)) hpν
    have hpw : (p : ℝ) ≤ w := by
      have : (p : ℝ) ≤ 2 * (ν.natAbs : ℝ) := by exact_mod_cast (by omega : p ≤ 2 * ν.natAbs)
      linarith
    exact kill p hp hpd (by omega) hpw

/-- The prime-log part `A_q` on the dyadic interval `(X/2, X]`. -/
noncomputable def AQ (ν : ℤ) (x : ℝ) (M q : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (2 * M - 1),
    if 1 ≤ ((m * q : ℕ) : ℤ) - ν ∧ ((m * q : ℕ) : ℤ) - ν ≤ (⌊x⌋₊ : ℤ) ∧
        ((((m * q : ℕ) : ℤ) - ν).toNat).Prime then
      Real.log ((((((m * q : ℕ) : ℤ) - ν).toNat : ℕ) : ℝ))
    else 0

/-- The presieved-model part `B_q` on the dyadic interval `(X/2, X]`. -/
noncomputable def BQ (w : ℝ) (ν : ℤ) (x : ℝ) (M q : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (2 * M - 1),
    if 1 ≤ ((m * q : ℕ) : ℤ) - ν ∧ ((m * q : ℕ) : ℤ) - ν ≤ (⌊x⌋₊ : ℤ) then
      Moduli.Lw w ((((m * q : ℕ) : ℤ) - ν).toNat)
    else 0

lemma AQ_nonneg (ν : ℤ) (x : ℝ) (M q : ℕ) : 0 ≤ AQ ν x M q := by
  unfold AQ
  refine Finset.sum_nonneg (fun m _ => ?_)
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.2.2.one_le)
  · exact le_rfl

lemma BQ_nonneg (w : ℝ) (ν : ℤ) (x : ℝ) (M q : ℕ) : 0 ≤ BQ w ν x M q := by
  unfold BQ
  refine Finset.sum_nonneg (fun m _ => ?_)
  split_ifs
  · unfold Moduli.Lw
    have hpos := SharpRoughRest1555.Lw_one_pos w
    unfold Moduli.Lw at hpos
    simp only [Nat.primeFactors_one, notMem_empty, IsEmpty.forall_iff, implies_true, ite_true,
      mul_one] at hpos
    split_ifs <;> linarith
  · exact le_rfl

/-- For `q ∈ (X/2, X]` prime (with `X = U / M` and `2 M ≤ H0`), `deltaQ = AQ - BQ`,
and hence `BQ - 1_{AQ > 0} BQ ≤ |deltaQ|`. -/
theorem deltaQ_eq_sub {w x : ℝ} {ν : ℤ} {H0 M q : ℕ}
    (hM1 : 1 ≤ M) (hMH : 2 * M ≤ H0)
    (hq_lo : (((((⌊x⌋₊ : ℤ) + ν).toNat : ℕ) : ℝ) / (M : ℝ)) / 2 < (q : ℝ)) :
    deltaQ w ν x H0 q = AQ ν x M q - BQ w ν x M q := by
  classical
  let U : ℕ := ((⌊x⌋₊ : ℤ) + ν).toNat
  unfold deltaQ AQ BQ
  have hsub : Icc 1 (2 * M - 1) ⊆ Icc 1 H0 := by
    intro m hm; simp only [mem_Icc] at hm ⊢; omega
  have htrunc : (∑ m ∈ Icc 1 H0, aN w ν x (m * q)) =
      ∑ m ∈ Icc 1 (2 * M - 1), aN w ν x (m * q) := by
    symm
    refine Finset.sum_subset hsub (fun m hm hnot => ?_)
    have hm_ge : 2 * M ≤ m := by
      simp only [mem_Icc] at hm hnot; omega
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    have hmq_gt : (U : ℝ) < ((m * q : ℕ) : ℝ) := by
      have h1 : (2 * M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      have h2 : (U : ℝ) < (2 * M : ℝ) * (q : ℝ) := by
        have h' : (U : ℝ) / (2 * (M : ℝ)) < (q : ℝ) := by
          simpa only [div_div, mul_comm (M : ℝ) 2] using hq_lo
        rw [div_lt_iff₀ (by positivity)] at h'
        linarith
      have hqpos : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      push_cast
      nlinarith
    have hmq_nat : U < m * q := by exact_mod_cast hmq_gt
    unfold aN
    rw [ite_eq_right]
    intro ⟨_, hle⟩
    dsimp [U] at hmq_nat
    omega
  rw [htrunc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold aN weightCram
  by_cases hc : 1 ≤ ((m * q : ℕ) : ℤ) - ν ∧ ((m * q : ℕ) : ℤ) - ν ≤ (⌊x⌋₊ : ℤ)
  · rw [ite_eq_left hc]
    conv_rhs => rw [ite_eq_left hc]
    by_cases hp : ((((m * q : ℕ) : ℤ) - ν).toNat).Prime
    · rw [ite_eq_left hp]
      conv_rhs => rw [ite_eq_left (show 1 ≤ ((m * q : ℕ) : ℤ) - ν ∧ ((m * q : ℕ) : ℤ) - ν ≤ (⌊x⌋₊ : ℤ) ∧
          ((((m * q : ℕ) : ℤ) - ν).toNat).Prime from ⟨hc.1, hc.2, hp⟩)]
    · rw [ite_eq_right hp]
      conv_rhs => rw [ite_eq_right (show ¬ (1 ≤ ((m * q : ℕ) : ℤ) - ν ∧ ((m * q : ℕ) : ℤ) - ν ≤ (⌊x⌋₊ : ℤ) ∧
          ((((m * q : ℕ) : ℤ) - ν).toNat).Prime) from fun h => hp h.2.2)]
  · rw [ite_eq_right hc]
    conv_rhs =>
      rw [ite_eq_right (show ¬ (1 ≤ ((m * q : ℕ) : ℤ) - ν ∧ ((m * q : ℕ) : ℤ) - ν ≤ (⌊x⌋₊ : ℤ) ∧
          ((((m * q : ℕ) : ℤ) - ν).toNat).Prime) from fun h => hc ⟨h.1, h.2.1⟩)]
      rw [ite_eq_right hc]
    ring

theorem BQ_sub_pos_le_abs_deltaQ {w x : ℝ} {ν : ℤ} {H0 M q : ℕ}
    (hM1 : 1 ≤ M) (hMH : 2 * M ≤ H0)
    (hq_lo : (((((⌊x⌋₊ : ℤ) + ν).toNat : ℕ) : ℝ) / (M : ℝ)) / 2 < (q : ℝ)) :
    BQ w ν x M q - (if 0 < AQ ν x M q then BQ w ν x M q else 0) ≤
      |deltaQ w ν x H0 q| := by
  rw [deltaQ_eq_sub hM1 hMH hq_lo]
  have hA := AQ_nonneg ν x M q
  have hB := BQ_nonneg w ν x M q
  by_cases hpos : 0 < AQ ν x M q
  · rw [ite_eq_left hpos, sub_self]; exact abs_nonneg _
  · have hA0 : AQ ν x M q = 0 := le_antisymm (le_of_not_gt hpos) hA
    rw [ite_eq_right hpos, hA0, zero_sub, abs_neg, abs_of_nonneg hB, sub_zero]

/-! ## Lower bound on `c_w * #{q ∈ Q_X : P^-(m q - ν) > w}` for a single `m ∈ admSet ν M` -/

/-- Shifted value `(m * q - ν).toNat`. -/
def shiftM (m : ℕ) (ν : ℤ) (q : ℕ) : ℕ := ((m : ℤ) * (q : ℤ) - ν).toNat

/-- Primes `q ∈ (X/2, X]`. -/
noncomputable def Qint (X : ℝ) : Finset ℕ :=
  ModuliLowAux1533.apInterval 1 1 (X / 2) X

lemma mem_Qint {X : ℝ} {q : ℕ} :
    q ∈ Qint X ↔ q.Prime ∧ X / 2 < (q : ℝ) ∧ (q : ℝ) ≤ X := by
  simp only [Qint, ModuliLowAux1533.mem_apInterval, Nat.mod_one, and_true]

/-- Rough primes in `(X/2, X]` for multiplier `m`. -/
noncomputable def roughM (m : ℕ) (ν : ℤ) (X w : ℝ) : Finset ℕ :=
  (Qint X).filter (fun q => ∀ p ∈ (shiftM m ν q).primeFactors, w < (p : ℝ))

/-- Modular congruence `d ∣ (m * q - ν)` as a reduced residue class `q % d = r % d` via `ZMod d`. -/
lemma shiftM_residue_class {m d : ℕ} {ν : ℤ}
    (hd : 0 < d) (hcopm : Nat.Coprime d m) (hcopν : Nat.Coprime d ν.natAbs) :
    ∃ r : ℕ, Nat.Coprime r d ∧
      ∀ q : ℕ, 0 ≤ (m : ℤ) * (q : ℤ) - ν →
        (d ∣ shiftM m ν q ↔ q % d = r % d) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hmU : IsUnit ((m : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr hcopm.symm
  obtain ⟨wm, hwm⟩ := hmU
  have hνU : IsUnit ((ν : ℤ) : ZMod d) := by
    have h1 : IsUnit ((ν.natAbs : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime ν.natAbs d).mpr hcopν.symm
    rcases Int.natAbs_eq ν with h | h
    · conv_rhs => rw [h]
      simpa only [Int.cast_natCast] using h1
    · conv_rhs => rw [h]
      simpa only [Int.cast_neg, Int.cast_natCast] using h1.neg
  let u : ZMod d := (ν : ZMod d) * ((wm⁻¹ : (ZMod d)ˣ) : ZMod d)
  have huU : IsUnit u := hνU.mul (wm⁻¹).isUnit
  refine ⟨u.val, ?_, ?_⟩
  · have hcast : ((u.val : ℕ) : ZMod d) = u := ZMod.natCast_zmod_val u
    rw [← ZMod.isUnit_iff_coprime, hcast]
    exact huU
  · intro q hq0
    have hcast : ((shiftM m ν q : ℕ) : ℤ) = (m : ℤ) * (q : ℤ) - ν := Int.toNat_of_nonneg hq0
    have h1 : d ∣ shiftM m ν q ↔ (d : ℤ) ∣ (m : ℤ) * (q : ℤ) - ν := by
      rw [← Int.natCast_dvd_natCast, hcast]
    rw [h1, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    have hmul : ((m : ℕ) : ZMod d) * (q : ZMod d) = (ν : ZMod d) ↔ (q : ZMod d) = u := by
      rw [← hwm]
      constructor
      · intro h
        dsimp [u]
        calc (q : ZMod d) = ((wm⁻¹ : (ZMod d)ˣ) : ZMod d) * ((wm : ZMod d) * (q : ZMod d)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = ((wm⁻¹ : (ZMod d)ˣ) : ZMod d) * (ν : ZMod d) := by rw [h]
          _ = (ν : ZMod d) * ((wm⁻¹ : (ZMod d)ˣ) : ZMod d) := mul_comm _ _
      · intro h
        rw [h]
        dsimp [u]
        calc (wm : ZMod d) * ((ν : ZMod d) * ((wm⁻¹ : (ZMod d)ˣ) : ZMod d))
            = (ν : ZMod d) * ((wm : ZMod d) * ((wm⁻¹ : (ZMod d)ˣ) : ZMod d)) := by ring
          _ = (ν : ZMod d) := by rw [Units.mul_inv, mul_one]
    rw [hmul, ← ZMod.natCast_zmod_val u, ZMod.natCast_eq_natCast_iff']
    change q % d = u.val % d ↔ q % d = ((u.val : ZMod d).val) % d
    rw [ZMod.val_natCast, Nat.mod_mod]

/-- `FundLemma.gm (ModuliAux.sieveG m ν) d = 1 / φ(d)` for squarefree odd `d` coprime to `m |ν|`. -/
lemma gm_sieveG_good {m d : ℕ} {ν : ℤ} (hd : Squarefree d)
    (hodd : ¬ 2 ∣ d) (hg : ∀ p ∈ d.primeFactors, ¬ p ∣ m * ν.natAbs) :
    FundLemma.gm (ModuliAux.sieveG m ν) d = 1 / (d.totient : ℝ) := by
  have ht : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul]
  rw [ht, Nat.cast_prod, FundLemma.gm, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp2 : p ≠ 2 := fun h2 => hodd (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
  have hnot : ¬ (p = 2 ∨ p ∣ m * ν.natAbs) := not_or.mpr ⟨hp2, hg p hp⟩
  rw [ModuliAux.sieveG, ite_eq_right hnot,
    Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one, one_div]

/-- Fiber weight for `(Qint X).image (shiftM m ν)`. -/
noncomputable def siftWM (m : ℕ) (ν : ℤ) (X : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Qint X, if shiftM m ν q = n then (1 : ℝ) else 0

/-- Remainder bound for `siftA = (Qint X).image (shiftM m ν)` from `BV.BVIn`. -/
lemma rem_sieveM (hBV : BV.BVIn) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ (ν : ℤ), ν ≠ 0 → ∀ (m : ℕ), 1 ≤ m → Nat.Coprime m ν.natAbs → m % 2 ≠ ν.natAbs % 2 →
      ∀ (X z D : ℝ), 2 ≤ X → (2 * ν.natAbs + 2 : ℝ) < X / 2 →
        D ≤ Real.sqrt X / Real.log X ^ B →
        FundLemma.Rem ((Qint X).image (shiftM m ν)) (siftWM m ν X)
          ((Qint X).card : ℝ) (ModuliAux.sieveG m ν) z D ≤
          2 * K * X / Real.log X ^ (3 : ℝ) := by
  classical
  obtain ⟨B, hB, K, hBV2⟩ := ModuliLowAux1533.BVIn_two_heights hBV
  refine ⟨B, hB, max K 0, le_max_right _ _, ?_⟩
  intro ν hν m hm1 hcopm hpar X z D hX2 hXν hD
  have hXpos : 0 < X := by linarith
  have hposQ : ∀ q ∈ Qint X, 0 < (m : ℤ) * (q : ℤ) - ν := by
    intro q hq
    obtain ⟨hqP, hqlo, _⟩ := mem_Qint.mp hq
    have h1 : (2 * ν.natAbs + 2 : ℝ) < (q : ℝ) := hXν.trans hqlo
    have h2 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
    have h3 : (2 * ν.natAbs + 2 : ℤ) < (q : ℤ) := by exact_mod_cast h1
    have h4 : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  let goodD : ℕ → Prop := fun d => ¬ 2 ∣ d ∧ ∀ p ∈ d.primeFactors, ¬ p ∣ m * ν.natAbs
  let T : Finset ℕ := (FundLemma.lvl z D).filter goodD
  have hlvl : ∀ d ∈ FundLemma.lvl z D, Squarefree d ∧ (d : ℝ) < D := fun d hd =>
    ⟨(mem_filter.mp hd).2.1, Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hd).1)⟩
  have hT_cop : ∀ d ∈ T, 0 < d ∧ Nat.Coprime d m ∧ Nat.Coprime d ν.natAbs := by
    intro d hd
    have hsq := (hlvl d (mem_filter.mp hd).1).1
    have hgood := (mem_filter.mp hd).2
    refine ⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_, ?_⟩
    · refine Nat.coprime_of_dvd (fun p hp hpd hpm => ?_)
      exact hgood.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩) (dvd_mul_of_dvd_left hpm _)
    · refine Nat.coprime_of_dvd (fun p hp hpd hpν => ?_)
      exact hgood.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩) (dvd_mul_of_dvd_right hpν _)
  -- Choose residue classes `r d` for `d ∈ T`.
  have hr_ex : ∀ d : ℕ, ∃ r : ℕ, d ∈ T → Nat.Coprime r d ∧
      ∀ q : ℕ, 0 ≤ (m : ℤ) * (q : ℤ) - ν → (d ∣ shiftM m ν q ↔ q % d = r % d) := by
    intro d
    by_cases hd : d ∈ T
    · obtain ⟨hdp, hcm, hcν⟩ := hT_cop d hd
      obtain ⟨r, hcr, hiff⟩ := shiftM_residue_class hdp hcm hcν
      exact ⟨r, fun _ => ⟨hcr, hiff⟩⟩
    · exact ⟨1, fun h => (hd h).elim⟩
  choose r hr using hr_ex
  have hQcard : ((Qint X).card : ℝ) = BV.piAP 1 1 X - BV.piAP 1 1 (X / 2) := by
    rw [ModuliLowAux1533.piAP_sub 1 1 (by linarith : X / 2 ≤ X)]; rfl
  have hAd : ∀ d : ℕ,
      FundLemma.Ad ((Qint X).image (shiftM m ν)) (siftWM m ν X) d =
      (((Qint X).filter (fun q => d ∣ shiftM m ν q)).card : ℝ) := by
    intro d
    unfold siftWM
    rw [ModuliAuxSieve.Ad_image_fiber]; simp
  have hterm : ∀ d ∈ FundLemma.lvl z D,
      |FundLemma.Ad ((Qint X).image (shiftM m ν)) (siftWM m ν X) d -
        ((Qint X).card : ℝ) * FundLemma.gm (ModuliAux.sieveG m ν) d| =
      if goodD d then
        |(BV.piAP d (r d) X - BV.piAP d (r d) (X / 2)) -
          (BV.piAP 1 1 X - BV.piAP 1 1 (X / 2)) / (d.totient : ℝ)|
      else 0 := by
    intro d hd
    have hsq := (hlvl d hd).1
    by_cases hg : goodD d
    · rw [ite_eq_left hg, hAd, gm_sieveG_good hsq hg.1 hg.2, hQcard, mul_one_div]
      have hdT : d ∈ T := mem_filter.mpr ⟨hd, hg⟩
      have hfilt : (Qint X).filter (fun q => d ∣ shiftM m ν q) =
          ModuliLowAux1533.apInterval d (r d) (X / 2) X := by
        ext q
        rw [mem_filter, mem_Qint, ModuliLowAux1533.mem_apInterval]
        constructor
        · rintro ⟨⟨hqP, hlo, hhi⟩, hdvd⟩
          have hqQ : q ∈ Qint X := mem_Qint.mpr ⟨hqP, hlo, hhi⟩
          exact ⟨hqP, hlo, hhi, ((hr d hdT).2 q (hposQ q hqQ).le).mp hdvd⟩
        · rintro ⟨hqP, hlo, hhi, hmod⟩
          have hqQ : q ∈ Qint X := mem_Qint.mpr ⟨hqP, hlo, hhi⟩
          exact ⟨⟨hqP, hlo, hhi⟩, ((hr d hdT).2 q (hposQ q hqQ).le).mpr hmod⟩
      rw [hfilt, ← ModuliLowAux1533.piAP_sub d (r d) (by linarith : X / 2 ≤ X)]
    · rw [ite_eq_right hg, hAd]
      -- Both `gm` and the filtered count vanish when `¬ goodD d`.
      have hbadP : ∃ p ∈ d.primeFactors, p = 2 ∨ p ∣ m * ν.natAbs := by
        by_cases h2 : 2 ∣ d
        · exact ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hsq.ne_zero⟩, Or.inl rfl⟩
        · have : ¬ ∀ p ∈ d.primeFactors, ¬ p ∣ m * ν.natAbs := fun h => hg ⟨h2, h⟩
          push Not at this
          obtain ⟨p, hp, hdvd⟩ := this
          exact ⟨p, hp, Or.inr hdvd⟩
      obtain ⟨p, hpF, hpBad⟩ := hbadP
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpF
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hpF
      have hgm0 : FundLemma.gm (ModuliAux.sieveG m ν) d = 0 := by
        apply Finset.prod_eq_zero hpF
        simp [ModuliAux.sieveG, hpBad]
      have hempty : (Qint X).filter (fun q => d ∣ shiftM m ν q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq hdq
        have hpq : p ∣ shiftM m ν q := hpd.trans hdq
        have hcast : ((shiftM m ν q : ℕ) : ℤ) = (m : ℤ) * (q : ℤ) - ν :=
          Int.toNat_of_nonneg (hposQ q hq).le
        have hpZ : (p : ℤ) ∣ (m : ℤ) * (q : ℤ) - ν := by
          rw [← hcast]; exact Int.natCast_dvd_natCast.mpr hpq
        obtain ⟨hqP, hqlo, _⟩ := mem_Qint.mp hq
        have hqgt : 2 * ν.natAbs + 2 < q := by exact_mod_cast hXν.trans hqlo
        rcases hpBad with rfl | hpmν
        · -- `2 ∣ m q - ν`, contradicting `m % 2 ≠ ν.natAbs % 2` and `q` odd.
          have hq_odd : q % 2 = 1 := hqP.eq_two_or_odd.resolve_left (by omega)
          have hν2 : (ν % 2) = ((ν.natAbs % 2 : ℕ) : ℤ) := by
            rcases Int.natAbs_eq ν with h | h <;> omega
          have hmq2 : ((m : ℤ) * (q : ℤ)) % 2 = ((m % 2 : ℕ) : ℤ) := by
            have : (m * q) % 2 = m % 2 := by rw [Nat.mul_mod, hq_odd]; omega
            exact_mod_cast this
          omega
        · rcases hpP.dvd_mul.mp hpmν with hpm | hpν
          · -- `p ∣ m` and `p ∣ m q - ν` implies `p ∣ ν`, contradicting `Coprime m |ν|`.
            have hpmZ : (p : ℤ) ∣ (m : ℤ) * (q : ℤ) :=
              dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm) _
            have hpνZ : (p : ℤ) ∣ ν := by
              have : (p : ℤ) ∣ (m : ℤ) * (q : ℤ) - ((m : ℤ) * (q : ℤ) - ν) := dvd_sub hpmZ hpZ
              simpa using this
            have hpν : p ∣ ν.natAbs := Int.natCast_dvd.mp hpνZ
            have : p ∣ Nat.gcd m ν.natAbs := Nat.dvd_gcd hpm hpν
            rw [hcopm] at this
            exact hpP.ne_one (Nat.dvd_one.mp this)
          · -- `p ∣ |ν|` and `p ∣ m q - ν` implies `p ∣ m q`, impossible since `(m, |ν|) = 1` and `q > |ν|`.
            have hpνZ : (p : ℤ) ∣ ν := Int.natCast_dvd.mpr hpν
            have hpmqZ : (p : ℤ) ∣ (m : ℤ) * (q : ℤ) := by
              have : (p : ℤ) ∣ ((m : ℤ) * (q : ℤ) - ν) + ν := dvd_add hpZ hpνZ
              simpa using this
            have hpmq : p ∣ m * q := Int.natCast_dvd_natCast.mp (by exact_mod_cast hpmqZ)
            rcases hpP.dvd_mul.mp hpmq with hpm | hpq
            · have : p ∣ Nat.gcd m ν.natAbs := Nat.dvd_gcd hpm hpν
              rw [hcopm] at this
              exact hpP.ne_one (Nat.dvd_one.mp this)
            · have hp_eq : p = q := (hqP.eq_one_or_self_of_dvd p hpq).resolve_left hpP.ne_one
              have hple : p ≤ ν.natAbs :=
                Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)) hpν
              omega
      rw [hgm0, hempty]; simp
  unfold FundLemma.Rem
  have hTsub : T ⊆ Icc 1 ⌊Real.sqrt X / Real.log X ^ B⌋₊ :=
    ModuliLowAux1533.level_subset T hD (fun d hd =>
      ⟨(hT_cop d hd).1, (hlvl d (mem_filter.mp hd).1).2⟩)
  calc
    (∑ d ∈ FundLemma.lvl z D, _)
        = ∑ d ∈ T, |(BV.piAP d (r d) X - BV.piAP d (r d) (X / 2)) -
            (BV.piAP 1 1 X - BV.piAP 1 1 (X / 2)) / (d.totient : ℝ)| := by
      rw [sum_filter]
      exact Finset.sum_congr rfl hterm
    _ ≤ 2 * K * X / Real.log X ^ (3 : ℝ) :=
      hBV2 X hX2 (X / 2) (by linarith) (by linarith) T r hTsub (fun d hd => (hr d hd).1)
    _ ≤ 2 * max K 0 * X / Real.log X ^ (3 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
      have hK : K ≤ max K 0 := le_max_left K 0
      nlinarith

/-- Lower bound for `∑_{q ∈ Qint X} B_q`, uniformly in `M ∈ [2 |ν|, H0/4]` and
`2 |ν| ≤ w ≤ exp((log x)^{1/2})`. -/
theorem lower_sum_BQ (hBV : BV.BVIn) (hLower : FundLemma.Lower)
    (hD : Moduli.DyadicIn) (hBand : Moduli.BandEst) (ν : ℤ) (hν : ν ≠ 0) :
    ∃ c1 x0 : ℝ, 0 < c1 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (M : ℕ), 2 * ν.natAbs ≤ M → (M : ℝ) ≤ Real.log x →
      ∀ (w : ℝ), (2 * ν.natAbs : ℝ) ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        let U : ℕ := ((⌊x⌋₊ : ℤ) + ν).toNat
        let X : ℝ := (U : ℝ) / (M : ℝ)
        c1 * x / Real.log x ≤ ∑ q ∈ Qint X, BQ w ν x M q := by
  classical
  obtain ⟨B, hB, K, hK, hrem⟩ := rem_sieveM hBV
  obtain ⟨Ks, hKs, hdim⟩ := ModuliAux.bandEst_implies_dim hBand
  obtain ⟨c0, hc0, y0, hdyad⟩ := hD
  obtain ⟨Ccw, hCcw, hcw_unif⟩ := SharpRoughRest1555.uniform_cW hBand
  let sExp : ℝ := 11 + 10 * Real.log Ks
  have hsExp0 : 0 ≤ sExp := by have := Real.log_nonneg hKs; linarith
  -- Gather all `x`-eventual inequalities into one `∀ᶠ x in atTop`.
  have hlog_sqrt : ∀ᶠ x : ℝ in atTop,
      sExp * (Real.log x ^ (1 / 2 : ℝ) + 1) + B * Real.log (2 * Real.log x) ≤
        (1 / 4 : ℝ) * Real.log x := by
    have h1 := Real.tendsto_log_atTop.eventually
      (ModuliAuxScale.eventually_add_mul_rpow_le (show (1 / 2 : ℝ) < 1 by norm_num)
        (show (0 : ℝ) < 1 by norm_num) sExp sExp (show (0 : ℝ) < 1 / 8 by norm_num))
    have h2 := Real.tendsto_log_atTop.eventually
      (ModuliLowAux1533.eventually_mul_log_le B (show (0 : ℝ) < 1 / 16 by norm_num))
    have h3 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (16 * B * Real.log 2)))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hL2 : 2 ≤ Real.log x := (le_max_left _ _).trans hx3
    have hLpos : 0 < Real.log x := by linarith
    rw [Real.rpow_one] at hx1
    have hlog2 : Real.log (2 * Real.log x) = Real.log 2 + Real.log (Real.log x) :=
      Real.log_mul (by norm_num) hLpos.ne'
    rw [hlog2]
    have hB1 : B * Real.log 2 ≤ (1 / 16 : ℝ) * Real.log x := by
      have := (le_max_right (2 : ℝ) _).trans hx3; linarith
    have hB2 : B * Real.log (Real.log x) ≤ (1 / 16 : ℝ) * Real.log x := hx2
    nlinarith
  have hlog_ratio : ∀ᶠ x : ℝ in atTop,
      Real.log (2 * Real.log x) ≤ (1 / 4 : ℝ) * Real.log x := by
    have h1 := Real.tendsto_log_atTop.eventually
      (ModuliLowAux1533.eventually_mul_log_le 1 (show (0 : ℝ) < 1 / 8 by norm_num))
    have h2 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (8 * Real.log 2)))
    filter_upwards [h1, h2] with x hx1 hx2
    have hL2 : 2 ≤ Real.log x := (le_max_left _ _).trans hx2
    have hLpos : 0 < Real.log x := by linarith
    rw [Real.log_mul (by norm_num) hLpos.ne']
    have : Real.log 2 ≤ (1 / 8 : ℝ) * Real.log x := by
      have := (le_max_right (2 : ℝ) _).trans hx2; linarith
    linarith
  have herr_small : ∀ᶠ x : ℝ in atTop,
      Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1) * (16 * K) ≤ (c0 / 16) * Real.log x ^ 2 := by
    have h1 := Real.tendsto_log_atTop.eventually
      (ModuliAuxScale.eventually_add_mul_rpow_le (show (1 / 2 : ℝ) < 2 by norm_num)
        (show (0 : ℝ) < 2 by norm_num) (16 * K * Ccw) (16 * K * Ccw)
        (show (0 : ℝ) < c0 / 16 by positivity))
    filter_upwards [h1] with x hx1
    rw [show Real.log x ^ (2 : ℝ) = Real.log x ^ (2 : ℕ) from Real.rpow_natCast _ 2] at hx1
    nlinarith
  have hX_large : ∀ᶠ x : ℝ in atTop,
      max (max 8 (2 * y0)) (4 * (2 * (ν.natAbs : ℝ) + 2) + 4) ≤ x / (2 * Real.log x) := by
    have hdiv : Tendsto (fun x : ℝ => x / (2 * Real.log x)) atTop atTop := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      -- Simpler: use `x / (2 * log x) ≥ x^{1/2}` eventually via `isLittleO_log_rpow_atTop`.
      have hlo := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
        (c := (1 / 2 : ℝ)) (by norm_num)
      refine tendsto_atTop_mono' _ ?_ (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
      filter_upwards [hlo, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hx0 : 0 < x := by linarith
      have hL0 : 0 < Real.log x := Real.log_pos hx1
      have hx12 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have hbound : Real.log x ≤ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
        simpa only [Real.norm_eq_abs, abs_of_pos hL0, abs_of_pos hx12] using hx
      rw [le_div_iff₀ (by positivity)]
      have hsq : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add hx0]; norm_num
      nlinarith
    exact hdiv.eventually (eventually_ge_atTop _)
  have hevent : ∀ᶠ x : ℝ in atTop,
      ∀ (M : ℕ), 2 * ν.natAbs ≤ M → (M : ℝ) ≤ Real.log x →
      ∀ (w : ℝ), (2 * ν.natAbs : ℝ) ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        let U : ℕ := ((⌊x⌋₊ : ℤ) + ν).toNat
        let X : ℝ := (U : ℝ) / (M : ℝ)
        (c0 / (128 * (ν.natAbs : ℝ))) * x / Real.log x ≤ ∑ q ∈ Qint X, BQ w ν x M q := by
    filter_upwards [hlog_sqrt, hlog_ratio, herr_small, hX_large,
      eventually_ge_atTop (max 16 (4 * (ν.natAbs : ℝ) + 4))]
      with x hls hlr hers hXl hxbig M hMlo hMhi w hwlo hwhi
    intro U X
    have hx16 : 16 ≤ x := (le_max_left _ _).trans hxbig
    have hxν : 4 * (ν.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans hxbig
    have hxpos : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hL1 : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ x by
        have := Real.exp_one_lt_d9; linarith)
      rwa [Real.log_exp] at h
    have hMpos : (0 : ℝ) < M := by
      have : 1 ≤ ν.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)
      exact_mod_cast (by omega : 0 < M)
    have hνge : -(ν.natAbs : ℤ) ≤ ν := by rcases Int.natAbs_eq ν with h | h <;> omega
    have hνle : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
    have hU_nonneg : (0 : ℤ) ≤ (⌊x⌋₊ : ℤ) + ν := by
      have h1 : (ν.natAbs : ℝ) + 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.sub_one_lt_floor x]
      have h2 : (ν.natAbs : ℤ) + 1 ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast h1
      omega
    have hUc : (U : ℤ) = (⌊x⌋₊ : ℤ) + ν := Int.toNat_of_nonneg hU_nonneg
    have hUr : (U : ℝ) = (⌊x⌋₊ : ℝ) + (ν : ℝ) := by exact_mod_cast hUc
    -- `U ∈ [x / 2, 2 x]`.
    have hU_lo : x / 2 ≤ (U : ℝ) := by
      have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      have hνr : -(ν.natAbs : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hνge
      linarith
    have hU_hi : (U : ℝ) ≤ 2 * x := by
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
      have hνr : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
        have h' : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ) := Int.cast_le.mpr hνle
        simpa only [Int.cast_natCast] using h'
      linarith
    -- Bounds on `X = U / M`: `x / (2 log x) ≤ X ≤ 2 x`, and `log X ∈ [log x / 2, 2 log x]`.
    have hX_lo : x / (2 * Real.log x) ≤ X := by
      dsimp [X]
      calc x / (2 * Real.log x) = (x / 2) / Real.log x := by ring
        _ ≤ (U : ℝ) / Real.log x := div_le_div_of_nonneg_right hU_lo hLpos.le
        _ ≤ (U : ℝ) / (M : ℝ) := div_le_div_of_nonneg_left (by positivity) hMpos hMhi
    have hX_hi : X ≤ 2 * x := by
      dsimp [X]
      have hM1 : (1 : ℝ) ≤ M := by
        have : 1 ≤ ν.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)
        exact_mod_cast (by omega : 1 ≤ M)
      calc (U : ℝ) / (M : ℝ) ≤ (U : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hM1
        _ = (U : ℝ) := div_one _
        _ ≤ 2 * x := hU_hi
    have hX8 : 8 ≤ X := ((le_max_left 8 _).trans (le_max_left _ _)).trans (hXl.trans hX_lo)
    have hX2y0 : 2 * y0 ≤ X := ((le_max_right 8 _).trans (le_max_left _ _)).trans (hXl.trans hX_lo)
    have hXν : (2 * ν.natAbs + 2 : ℝ) < X / 2 := by
      have : 4 * (2 * (ν.natAbs : ℝ) + 2) + 4 ≤ X := (le_max_right _ _).trans (hXl.trans hX_lo)
      linarith
    have hXpos : 0 < X := by linarith
    have hlogX_lo : Real.log x / 2 ≤ Real.log X := by
      have h1 := Real.log_le_log (by positivity) hX_lo
      rw [Real.log_div hxpos.ne' (by positivity)] at h1
      linarith
    have hlogX_hi : Real.log X ≤ 2 * Real.log x := by
      have h1 := Real.log_le_log hXpos hX_hi
      rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hlogX_pos : 0 < Real.log X := by linarith
    have hw2 : 2 ≤ w := by
      have : 1 ≤ ν.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)
      have : (2 : ℝ) ≤ 2 * (ν.natAbs : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * ν.natAbs)
      linarith
    have hcut := SharpRough1554.log_window hw2 (Real.rpow_nonneg hLpos.le _) hwhi
    -- Level check: `(cutoff w)^sExp ≤ √X / (log X)^B`.
    have hD_le : ModuliAux.cutoff w ^ sExp ≤ Real.sqrt X / Real.log X ^ B := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos B)]
      have h1 : sExp * Real.log (ModuliAux.cutoff w) ≤ sExp * (Real.log x ^ (1 / 2 : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hcut.2.2 hsExp0
      have h2 : B * Real.log (Real.log X) ≤ B * Real.log (2 * Real.log x) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hlogX_pos hlogX_hi) hB.le
      have hexp : sExp * Real.log (ModuliAux.cutoff w) + B * Real.log (Real.log X) ≤ Real.log X / 2 := by
        linarith
      calc
        ModuliAux.cutoff w ^ sExp * Real.log X ^ B
            = Real.exp (sExp * Real.log (ModuliAux.cutoff w) + B * Real.log (Real.log X)) := by
          rw [Real.rpow_def_of_pos (by linarith [hcut.2.1]), Real.rpow_def_of_pos hlogX_pos, ← Real.exp_add]
          congr 1; ring
        _ ≤ Real.exp (Real.log X / 2) := Real.exp_le_exp.mpr hexp
        _ = Real.sqrt X := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXpos]; congr 1; ring
    -- Dyadic prime count lower bound: `|Qint X| ≥ c0 * X / (4 * log x)`.
    have hQ_lo : c0 * X / (4 * Real.log x) ≤ ((Qint X).card : ℝ) := by
      have hdy := hdyad (X / 2) (by linarith)
      have hcard_eq : Moduli.dyadicCount (X / 2) = (Qint X).card := by
        unfold Moduli.dyadicCount Qint ModuliLowAux1533.apInterval
        congr 1; ext p
        simp only [mem_filter, mem_Icc, Nat.mod_one, show 2 * (X / 2) = X by ring]
        tauto
      rw [hcard_eq] at hdy
      have hlogX2 : Real.log (X / 2) ≤ 2 * Real.log x :=
        (Real.log_le_log (by positivity) (by linarith : X / 2 ≤ X)).trans hlogX_hi
      have hlogX2_pos : 0 < Real.log (X / 2) := Real.log_pos (by linarith)
      calc
        c0 * X / (4 * Real.log x) = c0 * (X / 2) / (2 * Real.log x) := by ring
        _ ≤ c0 * (X / 2) / Real.log (X / 2) :=
          div_le_div_of_nonneg_left (by positivity) hlogX2_pos hlogX2
        _ ≤ ((Qint X).card : ℝ) := hdy
    -- Per-`m` lower bound via Fundamental Lemma + BV.
    have hcw_ub : Moduli.Lw w 1 ≤ Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1) :=
      hcw_unif x hx1 w hwhi
    have hper_m : ∀ m ∈ admSet ν M,
        (c0 / 16) * X / Real.log x ≤ Moduli.Lw w 1 * ((roughM m ν X w).card : ℝ) := by
      intro m hm
      obtain ⟨hmI, hcm, hpar⟩ := mem_filter.mp hm
      have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
      have hS_eq : FundLemma.S ((Qint X).image (shiftM m ν)) (siftWM m ν X)
          (ModuliAux.cutoff w) = ((roughM m ν X w).card : ℝ) := by
        unfold siftWM
        rw [ModuliAuxSieve.S_image_fiber]
        have hposQ : ∀ q ∈ Qint X, 0 < (m : ℤ) * (q : ℤ) - ν := by
          intro q hq
          have hqlo := (mem_Qint.mp hq).2.1
          have h1 : (2 * ν.natAbs + 2 : ℤ) < (q : ℤ) := by exact_mod_cast hXν.trans hqlo
          have h2 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
          have h3 : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
          nlinarith
        have hfilt : (Qint X).filter (fun q =>
            ∀ p ∈ FundLemma.primesLT (ModuliAux.cutoff w), ¬ p ∣ shiftM m ν q) =
            roughM m ν X w := by
          refine Finset.filter_congr (fun q hq => ?_)
          have hne : shiftM m ν q ≠ 0 := by
            have := hposQ q hq; unfold shiftM; omega
          exact (SharpRough1554.rough_iff w (by linarith) _ hne).symm
        rw [hfilt]; simp
      have hlower := SharpRough1554.lower_half hLower hKs hcut.2.1
        (ModuliAux.sieveG m ν)
        (fun p hp => by
          have hpP := ((ModuliAux.mem_primesLT_iff _ p).mp hp).1
          by_cases hp2 : p = 2
          · subst hp2; simp [ModuliAux.sieveG]
          · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpP.two_le; omega)
            unfold ModuliAux.sieveG
            split_ifs
            · exact ⟨le_rfl, zero_lt_one⟩
            · exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩)
        (hdim (ModuliAux.sieveG m ν) (by simp [ModuliAux.sieveG])
          (fun q _ hq3 => by
            have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq3
            unfold ModuliAux.sieveG; split_ifs
            · exact div_nonneg zero_le_one (by linarith)
            · exact le_rfl)
          _ hcut.2.1)
        ((Qint X).image (shiftM m ν)) (siftWM m ν X)
        ((Qint X).card : ℝ)
        (fun n _ => ModuliAuxSieve.fiberWeight_nonneg _ _ _ (fun _ _ => zero_le_one) n)
        (Nat.cast_nonneg _)
      have hV := ModuliAux.Lw_one_mul_V_ge_one w hw2 (ModuliAux.sieveG m ν)
        (by simp [ModuliAux.sieveG])
        (fun q _ hq3 => by
          have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq3
          unfold ModuliAux.sieveG; split_ifs
          · exact div_nonneg zero_le_one (by linarith)
          · exact le_rfl)
      have herr := hrem ν hν m hm1 hcm hpar X (ModuliAux.cutoff w)
        (ModuliAux.cutoff w ^ sExp) (by linarith) hXν hD_le
      have hcomb := ModuliSieveCombine.combine _ _ _ _ _ _
        (SharpRoughRest1555.Lw_one_pos w).le (Nat.cast_nonneg (Qint X).card) hV hlower herr
      rw [hS_eq] at hcomb
      have herr_bd : Moduli.Lw w 1 * (2 * K * X / Real.log X ^ (3 : ℝ)) ≤
          (c0 / 16) * X / Real.log x := by
        have h1 : 2 * K * X / Real.log X ^ (3 : ℝ) ≤ 16 * K * X / Real.log x ^ 3 := by
          rw [show Real.log X ^ (3 : ℝ) = Real.log X ^ (3 : ℕ) from Real.rpow_natCast _ 3]
          calc
            2 * K * X / Real.log X ^ 3
                ≤ 2 * K * X / (Real.log x / 2) ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ (by positivity) hlogX_lo 3)
            _ = 16 * K * X / Real.log x ^ 3 := by ring
        calc
          Moduli.Lw w 1 * (2 * K * X / Real.log X ^ (3 : ℝ))
              ≤ (Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1)) * (16 * K * X / Real.log x ^ 3) :=
            mul_le_mul hcw_ub h1 (by positivity) (by positivity)
          _ = (Ccw * (Real.log x ^ (1 / 2 : ℝ) + 1) * (16 * K)) * X / Real.log x ^ 3 := by ring
          _ ≤ ((c0 / 16) * Real.log x ^ 2) * X / Real.log x ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hers hXpos.le) (by positivity)
          _ = (c0 / 16) * X / Real.log x := by field_simp
      have hQ_half : (c0 / 8) * X / Real.log x ≤ ((Qint X).card : ℝ) / 2 := by
        have : (c0 / 8) * X / Real.log x = (c0 * X / (4 * Real.log x)) / 2 := by ring
        linarith
      have hsub : (c0 / 16) * X / Real.log x = (c0 / 8) * X / Real.log x - (c0 / 16) * X / Real.log x := by ring
      linarith
    -- Relate `∑_{q ∈ Qint X} BQ` to `∑_{m ∈ admSet ν M} c_w * |roughM m ν X w|`.
    have hsum_ge :
        (∑ m ∈ admSet ν M, Moduli.Lw w 1 * ((roughM m ν X w).card : ℝ)) ≤
          ∑ q ∈ Qint X, BQ w ν x M q := by
      have hsubM : admSet ν M ⊆ Icc 1 (2 * M - 1) := by
        intro m hm
        have hmI := mem_Icc.mp (mem_filter.mp hm).1
        have : 1 ≤ M := by
          have : 1 ≤ ν.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν); omega
        exact mem_Icc.mpr ⟨hmI.1, by omega⟩
      calc
        (∑ m ∈ admSet ν M, Moduli.Lw w 1 * ((roughM m ν X w).card : ℝ))
            = ∑ m ∈ admSet ν M, ∑ q ∈ Qint X,
                if ∀ p ∈ (shiftM m ν q).primeFactors, w < (p : ℝ) then Moduli.Lw w 1 else 0 := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [roughM, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_comm]
        _ = ∑ q ∈ Qint X, ∑ m ∈ admSet ν M,
              if ∀ p ∈ (shiftM m ν q).primeFactors, w < (p : ℝ) then Moduli.Lw w 1 else 0 :=
          Finset.sum_comm
        _ ≤ ∑ q ∈ Qint X, BQ w ν x M q := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          unfold BQ
          refine Finset.sum_le_sum_of_subset_of_nonneg hsubM (fun m _ _ => ?_) |>.trans' ?_
          · split_ifs
            · unfold Moduli.Lw
              have hpos := SharpRoughRest1555.Lw_one_pos w
              unfold Moduli.Lw at hpos
              simp only [Nat.primeFactors_one, notMem_empty, IsEmpty.forall_iff, implies_true,
                ite_true, mul_one] at hpos
              split_ifs <;> linarith
            · exact le_rfl
          · refine Finset.sum_le_sum (fun m hm => ?_)
            obtain ⟨hmI, _⟩ := mem_filter.mp hm
            obtain ⟨hm1, hmM⟩ := mem_Icc.mp hmI
            obtain ⟨_, hqlo, hqhi⟩ := mem_Qint.mp hq
            have hloZ : 1 ≤ ((m * q : ℕ) : ℤ) - ν := by
              have h1 : (2 * ν.natAbs + 2 : ℤ) < (q : ℤ) := by exact_mod_cast hXν.trans hqlo
              have h2 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
              have h3 : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
              push_cast; nlinarith
            have hhiZ : ((m * q : ℕ) : ℤ) - ν ≤ (⌊x⌋₊ : ℤ) := by
              have hmq : ((m * q : ℕ) : ℝ) ≤ (U : ℝ) := by
                have h1 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
                have h2 : (m : ℝ) * (q : ℝ) ≤ (M : ℝ) * X :=
                  mul_le_mul h1 hqhi (by positivity) hMpos.le
                have h3 : (M : ℝ) * X = (U : ℝ) := by dsimp [X]; field_simp
                push_cast; linarith
              have hmqN : m * q ≤ U := by exact_mod_cast hmq
              have hmqZ : ((m * q : ℕ) : ℤ) ≤ (U : ℤ) := by exact_mod_cast hmqN
              omega
            have hshift_eq : (((m * q : ℕ) : ℤ) - ν).toNat = shiftM m ν q := by
              unfold shiftM; push_cast; rfl
            conv_rhs => rw [ite_eq_left ⟨hloZ, hhiZ⟩, hshift_eq]
            by_cases hr : ∀ p ∈ (shiftM m ν q).primeFactors, w < (p : ℝ)
            · rw [ite_eq_left hr, SharpRoughRest1555.Lw_of_rough hr]
            · rw [ite_eq_right hr]
              unfold Moduli.Lw; rw [ite_eq_right hr, mul_zero]
    -- Sum `hper_m` over `m ∈ admSet ν M` and use `|admSet ν M| ≥ M / (4 |ν|)` and `M * X = U ≥ x / 2`.
    have hadm := admSet_card_ge hν hMlo
    have hMX : (M : ℝ) * X = (U : ℝ) := by dsimp [X]; field_simp
    have hfinal : (c0 / (128 * (ν.natAbs : ℝ))) * x / Real.log x ≤
        ∑ m ∈ admSet ν M, Moduli.Lw w 1 * ((roughM m ν X w).card : ℝ) := by
      calc
        (c0 / (128 * (ν.natAbs : ℝ))) * x / Real.log x
            = ((M : ℝ) / (4 * (ν.natAbs : ℝ))) * ((c0 / 16) * ((x / 2) / (M : ℝ)) / Real.log x) := by
          field_simp; ring
        _ ≤ ((M : ℝ) / (4 * (ν.natAbs : ℝ))) * ((c0 / 16) * X / Real.log x) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ hLpos.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hU_lo hMpos.le
        _ ≤ ((admSet ν M).card : ℝ) * ((c0 / 16) * X / Real.log x) :=
          mul_le_mul_of_nonneg_right hadm (by positivity)
        _ = ∑ _m ∈ admSet ν M, (c0 / 16) * X / Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ admSet ν M, Moduli.Lw w 1 * ((roughM m ν X w).card : ℝ) :=
          Finset.sum_le_sum hper_m
    exact hfinal.trans hsum_ge
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hevent
  have habs_pos : (0 : ℝ) < (ν.natAbs : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hν)
  exact ⟨c0 / (128 * (ν.natAbs : ℝ)), x0, by positivity, hx0⟩

end SharpLogLower
