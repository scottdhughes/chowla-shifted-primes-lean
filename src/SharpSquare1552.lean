import SharpDefs
import ModuliLowAux1533
import ModuliAuxSieve

/-! Plan-free squarefree shifted-prime prework. The pack imports are unchanged. -/
namespace SharpSquare1552
open Finset Filter

noncomputable def Q (ν : ℤ) (x : ℝ) : Finset ℕ :=
  ModuliLowAux1533.apInterval 1 1 (x/2) ((⌊x⌋₊ : ℝ) + (ν : ℝ))

def shift (ν : ℤ) (q : ℕ) : ℕ := ((q : ℤ) - ν).toNat

noncomputable def good (ν : ℤ) (x : ℝ) : Finset ℕ :=
  (Q ν x).filter fun q => Squarefree (shift ν q)

lemma mem_Q (ν : ℤ) (x : ℝ) (q : ℕ) :
    q ∈ Q ν x ↔ q.Prime ∧ x/2 < (q : ℝ) ∧ (q : ℝ) ≤ (⌊x⌋₊ : ℝ) + (ν : ℝ) := by
  simp only [Q, ModuliLowAux1533.mem_apInterval, Nat.mod_one, and_true]

/-- A telescoping bound, including empty intervals and the boundary a=1. -/
lemma reciprocal_interval (a b : ℕ) (ha : 1 ≤ a) :
    (∑ k ∈ Icc (a+1) b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ)-1))) ≤ 1 / (a : ℝ) := by
  have exact_sum : ∀ n : ℕ,
      (∑ k ∈ Icc (a+1) (a+n), (1 : ℝ) / ((k : ℝ) * ((k : ℝ)-1))) =
        1 / (a : ℝ) - 1 / ((a+n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show a + (n+1) = (a+n)+1 by omega, sum_Icc_succ_top (by omega), ih]
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      have han0 : ((a+n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : a+n ≠ 0)
      push_cast at han0 ⊢
      have han1 : (a : ℝ) + n + 1 ≠ 0 := by positivity
      field_simp [ha0, han0, han1]
      ring
  by_cases hab : a ≤ b
  · have h := exact_sum (b-a)
    rw [Nat.add_sub_of_le hab] at h
    rw [h]
    have : 0 ≤ 1 / (b : ℝ) := by positivity
    linarith
  · rw [Icc_eq_empty_of_lt (by omega)]
    simp only [sum_empty]
    positivity

lemma reciprocal_subset (S : Finset ℕ) (a : ℕ) (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, a < p) :
    (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ)-1))) ≤ 1 / (a : ℝ) := by
  let b := S.sup id
  have hs : S ⊆ Icc (a+1) b := by
    intro p hp
    exact mem_Icc.mpr ⟨by have := hS p hp; omega, le_sup (f := id) hp⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by
    apply div_nonneg zero_le_one
    apply mul_nonneg (Nat.cast_nonneg _)
    have : a+1 ≤ p := (mem_Icc.mp ‹p ∈ Icc (a+1) b›).1
    have : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    linarith)).trans (reciprocal_interval a b ha)

/-- Uniform finite prime-density margin. The missing composite 4 saves 1/12. -/
theorem prime_reciprocal_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ)-1))) ≤ 11/12 := by
  have h4 : 4 ∉ S := by intro h; have := hS 4 h; norm_num at this
  have hb := reciprocal_subset (insert 4 S) 1 (by omega) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · omega
    · exact (hS p hp).one_lt)
  rw [sum_insert h4] at hb
  have hc : (1 : ℝ) / 12 +
      (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ)-1))) ≤ 1 := by
    convert hb using 1 <;> norm_num
  linarith

/-- The exact shifted upper endpoint gives positive integers at most floor x. -/
lemma shift_bounds {ν : ℤ} {x : ℝ}
    (hν : (ν.natAbs : ℝ) < x/2) {q : ℕ} (hq : q ∈ Q ν x) :
    0 < (q : ℤ)-ν ∧ 1 ≤ shift ν q ∧ shift ν q ≤ ⌊x⌋₊ := by
  obtain ⟨_, hlo, hhi⟩ := (mem_Q ν x q).mp hq
  have hνle : (ν : ℝ) ≤ ν.natAbs := by
    have hz : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
    have hh : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ) := Int.cast_le.mpr hz
    simpa only [Int.cast_natCast] using hh
  have hposR : 0 < (q : ℝ) - (ν : ℝ) := by linarith
  have hpos : 0 < (q : ℤ) - ν := by exact_mod_cast hposR
  have hhiZ : (q : ℤ) ≤ (⌊x⌋₊ : ℤ) + ν := by exact_mod_cast hhi
  exact ⟨hpos, by simp only [shift]; omega, by simp only [shift]; omega⟩

lemma shift_injective {ν : ℤ} {S : Finset ℕ}
    (hpos : ∀ q ∈ S, 0 ≤ (q : ℤ)-ν) : Set.InjOn (shift ν) S := by
  intro q hq r hr he
  have hq' := hpos q hq
  have hr' := hpos r hr
  simp only [shift] at he
  omega

/-- A prime factor of the shift cannot divide ν once q>|ν|. Both signs of ν are allowed. -/
theorem excluded_prime {ν : ℤ} {p q : ℕ} (hν : ν ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hlarge : ν.natAbs < q) (hpν : (p : ℤ) ∣ ν) : ¬ (p : ℤ) ∣ (q : ℤ)-ν := by
  intro hd
  have hpd : (p : ℤ) ∣ (q : ℤ) := by convert dvd_add hd hpν using 1; ring
  have hpn : p ∣ q := by exact_mod_cast hpd
  have hpq : p = q := (hq.eq_one_or_self_of_dvd p hpn).resolve_left hp.ne_one
  subst p
  have hνn : q ∣ ν.natAbs := Int.natCast_dvd.mp hpν
  have habs : ν.natAbs ≠ 0 := by simpa using hν
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (Nat.pos_of_ne_zero habs) hνn)

/-- Shifted multiples are a subset of all positive multiples, counted exactly. -/
theorem card_shift_dvd_le (S : Finset ℕ) (ν : ℤ) (N d : ℕ)
    (hpos : ∀ q ∈ S, 0 < (q : ℤ)-ν)
    (hupper : ∀ q ∈ S, shift ν q ≤ N) :
    (((S.filter fun q => d ∣ shift ν q).card : ℝ)) ≤ (N : ℝ) / d := by
  classical
  let T := S.filter fun q => d ∣ shift ν q
  have hinj : Set.InjOn (shift ν) T := shift_injective (fun q hq =>
    (hpos q (mem_filter.mp hq).1).le)
  have himage : T.image (shift ν) ⊆ (range (N+1)).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
    intro n hn
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
    obtain ⟨hqS, hqd⟩ := mem_filter.mp hq
    have hp := hpos q hqS
    have hu := hupper q hqS
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_, hqd⟩
    simp only [shift]
    omega
  calc
    _ = ((T.image (shift ν)).card : ℝ) := by rw [card_image_iff.mpr hinj]
    _ ≤ ((((range (N+1)).filter fun k => k ≠ 0 ∧ d ∣ k).card : ℝ)) := by
      exact_mod_cast card_le_card himage
    _ = ((N/d : ℕ) : ℝ) := by rw [Nat.card_multiples']
    _ ≤ (N : ℝ) / d := Nat.cast_div_le

lemma inverse_square_le (p : ℕ) (hp : 2 ≤ p) :
    (1 : ℝ) / (p : ℝ)^2 ≤ 1 / ((p : ℝ) * ((p : ℝ)-1)) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  apply one_div_le_one_div_of_le
  · exact mul_pos (by linarith) (by linarith)
  · nlinarith

/-- Stronger than the suggested O(x/H + sqrt x) trivial tail; no primality of T is needed. -/
theorem tail_union_le (S T : Finset ℕ) (ν : ℤ) (N H : ℕ) (hH : 1 ≤ H)
    (hpos : ∀ q ∈ S, 0 < (q : ℤ)-ν)
    (hupper : ∀ q ∈ S, shift ν q ≤ N) (hT : ∀ p ∈ T, H < p) :
    (((T.biUnion fun p => S.filter fun q => p^2 ∣ shift ν q).card : ℝ)) ≤
      (N : ℝ) / H := by
  classical
  calc
    _ ≤ ∑ p ∈ T, (((S.filter fun q => p^2 ∣ shift ν q).card : ℝ)) := by
      exact_mod_cast (card_biUnion_le (s := T) (t := fun p => S.filter fun q => p^2 ∣ shift ν q))
    _ ≤ ∑ p ∈ T, (N : ℝ) / ((p^2 : ℕ) : ℝ) :=
      sum_le_sum fun p _ => card_shift_dvd_le S ν N (p^2) hpos hupper
    _ = (N : ℝ) * ∑ p ∈ T, (1 : ℝ) / (p : ℝ)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      push_cast
      ring
    _ ≤ (N : ℝ) * ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((p : ℝ)-1)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact sum_le_sum fun p hp => inverse_square_le p (by have := hT p hp; omega)
    _ ≤ (N : ℝ) * (1 / (H : ℝ)) :=
      mul_le_mul_of_nonneg_left (reciprocal_subset T H hH hT) (Nat.cast_nonneg N)
    _ = _ := by ring

/-- Reduced representatives for the shift on any finite collection of coprime moduli. -/
lemma shift_residues (ν : ℤ) (S : Finset ℕ)
    (hS : ∀ d ∈ S, 0 < d ∧ Nat.Coprime d ν.natAbs) :
    ∃ r : ℕ → ℕ, ∀ d ∈ S, Nat.Coprime (r d) d ∧ ∀ q : ℕ,
      (d : ℤ) ∣ (q : ℤ)-ν ↔ q % d = r d % d := by
  classical
  have hex : ∀ d ∈ S, ∃ r : ℕ, Nat.Coprime r d ∧ ∀ q : ℕ,
      (d : ℤ) ∣ (q : ℤ)-ν ↔ q % d = r % d := by
    intro d hd
    have hcop : Int.gcd (d : ℤ) ν = 1 := by
      simpa only [Int.gcd, Int.natAbs_natCast] using (hS d hd).2.gcd_eq_one
    obtain ⟨r, _, hr, hmod⟩ := ModuliAuxSieve.exists_residue 1 1 d ν (hS d hd).1
      (by simp) hcop
    exact ⟨r, hr, by simpa only [one_mul, mul_one] using hmod⟩
  let r : ℕ → ℕ := fun d => if hd : d ∈ S then Classical.choose (hex d hd) else 1
  refine ⟨r, ?_⟩
  intro d hd
  simpa only [r, dite_eq_left hd] using Classical.choose_spec (hex d hd)

lemma square_coprime {ν : ℤ} {p : ℕ} (hp : p.Prime) (hν : ¬ (p : ℤ) ∣ ν) :
    Nat.Coprime (p^2) ν.natAbs := by
  apply Nat.Coprime.pow_left
  exact hp.coprime_iff_not_dvd.mpr (fun hd => hν (Int.natCast_dvd.mpr hd))

lemma class_count (ν : ℤ) (x : ℝ) (d r : ℕ)
    (hpos : ∀ q ∈ Q ν x, 0 ≤ (q : ℤ)-ν)
    (hPP : x/2 ≤ (⌊x⌋₊ : ℝ)+(ν : ℝ))
    (hr : ∀ q : ℕ, (d : ℤ) ∣ (q : ℤ)-ν ↔ q % d = r % d) :
    (((Q ν x).filter fun q => d ∣ shift ν q).card : ℝ) =
      BV.piAP d r ((⌊x⌋₊ : ℝ)+(ν : ℝ)) - BV.piAP d r (x/2) := by
  classical
  rw [ModuliLowAux1533.piAP_sub d r hPP]
  congr 1
  apply congrArg Finset.card
  ext q
  rw [mem_filter, ModuliLowAux1533.mem_apInterval]
  constructor
  · rintro ⟨hq, hd⟩
    obtain ⟨hp, hlo, hhi⟩ := (mem_Q ν x q).mp hq
    exact ⟨hp, hlo, hhi, (hr q).mp
      ((ModuliAuxSieve.dvd_toNat_iff d _ (hpos q hq)).mp hd)⟩
  · rintro ⟨hp, hlo, hhi, hm⟩
    have hq := (mem_Q ν x q).mpr ⟨hp, hlo, hhi⟩
    exact ⟨hq, (ModuliAuxSieve.dvd_toNat_iff d _ (hpos q hq)).mpr ((hr q).mpr hm)⟩

lemma Q_card (ν : ℤ) (x : ℝ) (hPP : x/2 ≤ (⌊x⌋₊ : ℝ)+(ν : ℝ)) :
    ((Q ν x).card : ℝ) = BV.piAP 1 1 ((⌊x⌋₊ : ℝ)+(ν : ℝ)) - BV.piAP 1 1 (x/2) := by
  exact (ModuliLowAux1533.piAP_sub 1 1 hPP).symm

/-- One BV application to the whole set of distinct prime-square moduli; saving 3 suffices. -/
theorem bv_small_squares (hBV : BV.BVIn) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℤ, ∀ x : ℝ, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ ¬ (p : ℤ) ∣ ν) →
      (∀ q ∈ Q ν x, 0 ≤ (q : ℤ)-ν) →
      2 ≤ (⌊x⌋₊ : ℝ)+(ν : ℝ) → 0 ≤ x/2 → x/2 ≤ (⌊x⌋₊ : ℝ)+(ν : ℝ) →
      (∀ p ∈ S, ((p^2 : ℕ) : ℝ) < Real.sqrt ((⌊x⌋₊ : ℝ)+(ν : ℝ)) /
          Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ)) ^ B) →
      (((S.biUnion fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ)) ≤
        (11/12 : ℝ) * (Q ν x).card +
          2*K*((⌊x⌋₊ : ℝ)+(ν : ℝ)) / Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ)) ^ (3 : ℝ) := by
  classical
  obtain ⟨B, hB, K, hK, hb⟩ := ModuliLowAux1533.BVIn_two_heights_level hBV
  refine ⟨B, hB, K, hK, ?_⟩
  intro ν x S hS hpos hy hP hPP hlevel
  let T := S.image fun p => p^2
  have hT : ∀ d ∈ T, 0 < d ∧ Nat.Coprime d ν.natAbs := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    exact ⟨pow_pos (hS p hp).1.pos _, square_coprime (hS p hp).1 (hS p hp).2⟩
  obtain ⟨r, hr⟩ := shift_residues ν T hT
  have hlevT : ∀ d ∈ T, 1 ≤ d ∧ (d : ℝ) <
      Real.sqrt ((⌊x⌋₊ : ℝ)+(ν : ℝ)) / Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ)) ^ B := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    exact ⟨by have := pow_pos (hS p hp).1.pos 2; omega, hlevel p hp⟩
  have he := hb ((⌊x⌋₊ : ℝ)+(ν : ℝ)) hy
    (Real.sqrt ((⌊x⌋₊ : ℝ)+(ν : ℝ)) / Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ)) ^ B)
    le_rfl T hlevT r (fun d hd => (hr d hd).1) (x/2) hP hPP
  have hinj : Set.InjOn (fun p : ℕ => p^2) S := by
    intro p _ q _ he
    nlinarith
  rw [show T = S.image (fun p => p^2) from rfl, sum_image hinj] at he
  have herrors :
      (∑ p ∈ S, |((((Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ)) -
        (Q ν x).card / ((p : ℝ) * ((p : ℝ)-1))|) ≤
          2*K*((⌊x⌋₊ : ℝ)+(ν : ℝ)) / Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ)) ^ (3 : ℝ) := by
    convert he using 1
    apply sum_congr rfl
    intro p hp
    have hpT : p^2 ∈ T := mem_image.mpr ⟨p, hp, rfl⟩
    rw [class_count ν x (p^2) (r (p^2)) hpos hPP (hr _ hpT).2, Q_card ν x hPP]
    have ht : (p^2).totient = p * (p-1) := by
      simpa using Nat.totient_prime_pow_succ (hS p hp).1 1
    rw [ht, Nat.cast_mul, Nat.cast_sub (hS p hp).1.one_le, Nat.cast_one]
  have hsum :
      (∑ p ∈ S, (((Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ)) ≤
        (Q ν x).card * (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ)-1))) +
        ∑ p ∈ S, |((((Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ)) -
          (Q ν x).card / ((p : ℝ) * ((p : ℝ)-1))| := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hh := le_abs_self (((((Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ)) -
          (Q ν x).card / ((p : ℝ) * ((p : ℝ)-1)))
    simp only [div_eq_mul_inv] at hh ⊢
    linarith
  have hdensity := mul_le_mul_of_nonneg_left
    (prime_reciprocal_le S (fun p hp => (hS p hp).1)) (Nat.cast_nonneg (Q ν x).card)
  have hc : (((S.biUnion fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ)) ≤
      (∑ p ∈ S, (((Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ)) := by
    exact_mod_cast (card_biUnion_le (s := S) (t := fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q))
  nlinarith

/-- The signed top-end correction costs at most |ν| primes, with no asymptotics. -/
theorem dyadic_le_Q_add (ν : ℤ) (x : ℝ) :
    Moduli.dyadicCount (x/2) ≤ (Q ν x).card + ν.natAbs := by
  classical
  let D := (Icc 1 ⌊x⌋₊).filter fun q : ℕ => q.Prime ∧ x/2 < (q : ℝ)
  let E := Icc (⌊x⌋₊ - ν.natAbs + 1) ⌊x⌋₊
  have hsub : D ⊆ Q ν x ∪ E := by
    intro q hq
    obtain ⟨hqI, hp, hlo⟩ := mem_filter.mp hq
    obtain ⟨hq1, hqN⟩ := mem_Icc.mp hqI
    by_cases hqQ : q ∈ Q ν x
    · exact mem_union_left E hqQ
    · apply mem_union_right
      apply mem_Icc.mpr
      refine ⟨?_, hqN⟩
      have hn : ¬ (q : ℤ) ≤ (⌊x⌋₊ : ℤ)+ν := by
        intro hh
        apply hqQ
        apply (mem_Q ν x q).mpr
        exact ⟨hp, hlo, by exact_mod_cast hh⟩
      have hνlo : -(ν.natAbs : ℤ) ≤ ν := by
        have hh : -ν ≤ ((-ν).natAbs : ℤ) := Int.le_natAbs
        simpa only [Int.natAbs_neg, neg_neg] using neg_le_neg hh
      omega
  have hE : E.card ≤ ν.natAbs := by
    simp only [E, Nat.card_Icc]
    omega
  have hcard : D.card ≤ (Q ν x).card + ν.natAbs :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hE _))
  simpa only [Moduli.dyadicCount, show (2 : ℝ)*(x/2)=x by ring] using hcard

/-- The dyadic-prime input supplies the required mass, uniformly for either sign of ν. -/
theorem dyadic_Q_lower (hD : Moduli.DyadicIn) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ ν : ℤ, ∀ᶠ x : ℝ in atTop,
      c0*x / (4*Real.log x) ≤ ((Q ν x).card : ℝ) := by
  obtain ⟨c0, hc0, y0, hy0⟩ := hD
  refine ⟨c0, hc0, ?_⟩
  intro ν
  filter_upwards [eventually_ge_atTop (max 4 (2*y0)),
    ModuliLowAux1533.eventually_mul_log_le (ν.natAbs : ℝ) (show (0 : ℝ)<c0/4 by positivity)]
    with x hx hsmall
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hxy : y0 ≤ x/2 := by have := (le_max_right _ _).trans hx; linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hloghalf : 0 < Real.log (x/2) := Real.log_pos (by linarith)
  have hlogle : Real.log (x/2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hraw := hy0 (x/2) hxy
  have hcmp : c0*x/(2*Real.log x) ≤ c0*(x/2)/Real.log (x/2) := by
    have hh := div_le_div_of_nonneg_left (show 0 ≤ c0*(x/2) by positivity) hloghalf hlogle
    convert hh using 1; ring
  have hcost : (ν.natAbs : ℝ) ≤ c0*x/(4*Real.log x) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ)<4*Real.log x)).mpr
    nlinarith
  have hc : (Moduli.dyadicCount (x/2) : ℝ) ≤ (Q ν x).card + (ν.natAbs : ℝ) := by
    exact_mod_cast dyadic_le_Q_add ν x
  have heq : c0*x/(2*Real.log x) = 2*(c0*x/(4*Real.log x)) := by ring
  linarith

/-- Every nonsquarefree shift is covered by a small or large prime square, and p|ν is excluded. -/
theorem bad_cover {ν : ℤ} (hν : ν ≠ 0) {x : ℝ}
    (hlarge : (ν.natAbs : ℝ) < x/2) (H : ℕ) :
    (Q ν x).filter (fun q => ¬ Squarefree (shift ν q)) ⊆
      (((Icc 2 H).filter fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ ν).biUnion
        fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q) ∪
      ((Icc (H+1) ⌊x⌋₊).biUnion fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q) := by
  classical
  intro q hq
  obtain ⟨hqQ, hbad⟩ := mem_filter.mp hq
  have hb := shift_bounds hlarge hqQ
  obtain ⟨p, hp, hpd⟩ : ∃ p : ℕ, p.Prime ∧ p*p ∣ shift ν q := by
    simpa only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not, exists_prop] using hbad
  have hpow : p^2 ∣ shift ν q := by simpa only [pow_two] using hpd
  have hpdiv : p ∣ shift ν q := dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) hpow
  have hpN : p ≤ ⌊x⌋₊ := (Nat.le_of_dvd hb.2.1 hpdiv).trans hb.2.2
  by_cases hpH : p ≤ H
  · apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpH⟩, hp, ?_⟩,
      mem_filter.mpr ⟨hqQ, hpow⟩⟩
    intro hpν
    have hqprime := ((mem_Q ν x q).mp hqQ).1
    have hqlarge : ν.natAbs < q := by
      have hqlo := ((mem_Q ν x q).mp hqQ).2.1
      have : (ν.natAbs : ℝ) < q := hlarge.trans hqlo
      exact_mod_cast this
    exact excluded_prime hν hp hqprime hqlarge hpν
      ((ModuliAuxSieve.dvd_toNat_iff p _ hb.1.le).mp hpdiv)
  · apply mem_union_right
    exact mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨by omega, hpN⟩, mem_filter.mpr ⟨hqQ, hpow⟩⟩

/-- Finite union-bound assembly. All square-divisor and sign edge cases are discharged here. -/
theorem squarefree_of_small_bound {ν : ℤ} (hν : ν ≠ 0) {x E : ℝ}
    (hlarge : (ν.natAbs : ℝ) < x/2) (H : ℕ) (hH : 1 ≤ H)
    (hsmall : (((((Icc 2 H).filter fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ ν).biUnion
        fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ)) ≤
      (11/12 : ℝ)*(Q ν x).card + E) :
    (Q ν x).card / (12 : ℝ) - E - (⌊x⌋₊ : ℝ)/H ≤ (good ν x).card := by
  classical
  have htail := tail_union_le (Q ν x) (Icc (H+1) ⌊x⌋₊) ν ⌊x⌋₊ H hH
    (fun q hq => (shift_bounds hlarge hq).1)
    (fun q hq => (shift_bounds hlarge hq).2.2)
    (fun p hp => by have := (mem_Icc.mp hp).1; omega)
  have hbc := card_le_card (bad_cover hν hlarge H)
  have hcu := card_union_le
    (((Icc 2 H).filter fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ ν).biUnion
      fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q)
    ((Icc (H+1) ⌊x⌋₊).biUnion fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q)
  have hbad : (((Q ν x).filter fun q => ¬ Squarefree (shift ν q)).card : ℝ) ≤
      (11/12 : ℝ)*(Q ν x).card + E + (⌊x⌋₊ : ℝ)/H := by
    have hh : (((Q ν x).filter fun q => ¬ Squarefree (shift ν q)).card : ℝ) ≤
      (((((Icc 2 H).filter fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ ν).biUnion
        fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ)) +
      (((Icc (H+1) ⌊x⌋₊).biUnion fun p => (Q ν x).filter fun q => p^2 ∣ shift ν q).card : ℝ) := by
      exact_mod_cast hbc.trans hcu
    linarith
  have hpartition : (good ν x).card +
      ((Q ν x).filter fun q => ¬ Squarefree (shift ν q)).card = (Q ν x).card := by
    exact card_filter_add_card_filter_not (s := Q ν x) (fun q => Squarefree (shift ν q))
  have hpartR : ((good ν x).card : ℝ) +
      (((Q ν x).filter fun q => ¬ Squarefree (shift ν q)).card : ℝ) = (Q ν x).card := by
    exact_mod_cast hpartition
  linarith

/-- Elementary geometry of the upper height, including the floor and the sign of ν. -/
lemma height_geometry (ν : ℤ) {x : ℝ} (hx4 : 4 ≤ x) (hxexp : Real.exp 2 ≤ x)
    (hν : 2*((ν.natAbs : ℝ)+1) ≤ x) :
    let y := (⌊x⌋₊ : ℝ)+(ν : ℝ)
    2 ≤ y ∧ 0 ≤ x/2 ∧ x/2 ≤ y ∧ y ≤ 2*x ∧
      Real.log x / 2 ≤ Real.log y ∧ Real.log y ≤ 2*Real.log x ∧
      (ν.natAbs : ℝ) < x/2 ∧ 2 ≤ Real.log x := by
  dsimp
  have hx0 : 0 < x := by linarith
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hfloor' : x < (⌊x⌋₊ : ℝ)+1 := Nat.lt_floor_add_one x
  have hνhi : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
    have hh : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ) := Int.cast_le.mpr Int.le_natAbs
    simpa only [Int.cast_natCast] using hh
  have hνlo : -(ν.natAbs : ℝ) ≤ (ν : ℝ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (neg_abs_le (ν : ℝ))
  have hylo : x/2 ≤ (⌊x⌋₊ : ℝ)+(ν : ℝ) := by linarith
  have hyhi : (⌊x⌋₊ : ℝ)+(ν : ℝ) ≤ 2*x := by linarith
  have hL : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
  have hl2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  have hloglo := Real.log_le_log (show (0 : ℝ)<x/2 by positivity) hylo
  have hloghi := Real.log_le_log (show (0 : ℝ)<(⌊x⌋₊ : ℝ)+(ν : ℝ) by linarith) hyhi
  rw [Real.log_div hx0.ne' (by norm_num)] at hloglo
  rw [Real.log_mul (by norm_num) hx0.ne'] at hloghi
  exact ⟨by linarith, by positivity, hylo, hyhi, by linarith, by linarith, by linarith, hL⟩

lemma eventually_geometry (ν : ℤ) : ∀ᶠ x : ℝ in atTop,
    let y := (⌊x⌋₊ : ℝ)+(ν : ℝ)
    4 ≤ x ∧ 2 ≤ y ∧ 0 ≤ x/2 ∧ x/2 ≤ y ∧ y ≤ 2*x ∧
      Real.log x / 2 ≤ Real.log y ∧ Real.log y ≤ 2*Real.log x ∧
      (ν.natAbs : ℝ) < x/2 ∧ 2 ≤ Real.log x := by
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (Real.exp 2),
    eventually_ge_atTop (2*((ν.natAbs : ℝ)+1))] with x hx4 hxe hxn
  exact ⟨hx4, height_geometry ν hx4 hxe hxn⟩

/-- The square-modulus cutoff is eventually below the BV level, for every fixed B. -/
theorem eventually_level (ν : ℤ) (B : ℝ) (hB : 0 ≤ B) : ∀ᶠ x : ℝ in atTop,
    ((⌊Real.log x ^ 2⌋₊ ^ 2 : ℕ) : ℝ) <
      Real.sqrt ((⌊x⌋₊ : ℝ)+(ν : ℝ)) / Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ)) ^ B := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (4+2*B)
    (show (0 : ℝ)<1/2 by norm_num)).bound (show (0 : ℝ)<1/4 by norm_num)
  filter_upwards [eventually_geometry ν, hsmall] with x hg hs
  dsimp only at hg
  obtain ⟨hx4, hy2, hP, hPy, hyhi, hloglo, hloghi, hlarge, hL⟩ := hg
  let L := Real.log x
  let y := (⌊x⌋₊ : ℝ)+(ν : ℝ)
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hly0 : 0 < Real.log y := Real.log_pos (by dsimp [y]; linarith)
  have hs' : L ^ (4+2*B) ≤ (1/4 : ℝ)*Real.sqrt x := by
    change ‖L ^ (4+2*B)‖ ≤ (1/4 : ℝ)*‖x ^ (1/2 : ℝ)‖ at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hs
    simpa only [← Real.sqrt_eq_rpow] using hs
  have hcut : (⌊L^2⌋₊ : ℝ) ≤ L^2 := Nat.floor_le (sq_nonneg L)
  have hcut2 : ((⌊L^2⌋₊^2 : ℕ) : ℝ) ≤ L^4 := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg ⌊L^2⌋₊ : (0 : ℝ) ≤ ⌊L^2⌋₊) hcut 2
    simpa only [Nat.cast_pow, ← pow_mul, show (2 : ℕ)*2=4 by rfl] using hh
  have hlogpow : Real.log y ^ B ≤ (L^2)^B := by
    apply Real.rpow_le_rpow hly0.le _ hB
    dsimp [L, y] at *
    nlinarith
  have hp : ((⌊L^2⌋₊^2 : ℕ) : ℝ) * Real.log y ^ B ≤ L^(4+2*B) := by
    calc
      _ ≤ L^4 * (L^2)^B := mul_le_mul hcut2 hlogpow (by positivity) (by positivity)
      _ = L^(4+2*B) := by
        rw [← Real.rpow_natCast_mul hL0.le 2 B, ← Real.rpow_natCast L 4,
          ← Real.rpow_add hL0]
        norm_num
  have hroot : (1/4 : ℝ)*Real.sqrt x < Real.sqrt y := by
    by_contra hn
    have hh : Real.sqrt y ≤ Real.sqrt x / 4 := by linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg y) hh 2
    have hxsq := Real.sq_sqrt hx0.le
    have hysq := Real.sq_sqrt hy0.le
    dsimp [y] at *
    nlinarith
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hly0 B)).mpr ((hp.trans hs').trans_lt hroot)

/-- Explicit error budget after the BV and tail estimates. -/
lemma error_budget {c0 K x L M G : ℝ} (hc0 : 0 < c0) (hx : 0 ≤ x)
    (hL : 2 ≤ L) (hKL : 6144*K/c0 ≤ L) (hLL : 384/c0 ≤ L)
    (hM : c0*x/(4*L) ≤ M)
    (hG : M/12 - 32*K*x/L^3 - 2*x/L^2 ≤ G) :
    (c0/96)*x/L ≤ G := by
  have hL0 : 0 < L := by linarith
  have hK1 : 6144*K ≤ c0*L := by
    have hh := (div_le_iff₀ hc0).mp hKL
    linarith
  have hK2 : 6144*K ≤ c0*L^2 := by
    have hh : L ≤ L^2 := by nlinarith
    nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr hh)]
  have hC : 384 ≤ c0*L := by
    have hh := (div_le_iff₀ hc0).mp hLL
    linarith
  have hE : 32*K*x/L^3 ≤ c0*x/(192*L) := by
    apply (div_le_div_iff₀ (pow_pos hL0 3) (by positivity : (0 : ℝ)<192*L)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hK2) (mul_nonneg hx hL0.le)]
  have hT : 2*x/L^2 ≤ c0*x/(192*L) := by
    apply (div_le_div_iff₀ (pow_pos hL0 2) (by positivity : (0 : ℝ)<192*L)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg hx hL0.le)]
  have hM' : c0*x/(48*L) ≤ M/12 := by
    have hh := div_le_div_of_nonneg_right hM (by norm_num : (0 : ℝ) ≤ 12)
    convert hh using 1; ring
  have heq : (c0/96)*x/L = c0*x/(48*L) - c0*x/(192*L) - c0*x/(192*L) := by ring
  linarith

/-- Plan-free form of required intermediate (ii); all constants and thresholds precede x. -/
theorem squarefree_shifted_primes (hBV : BV.BVIn) (hD : Moduli.DyadicIn) :
    ∀ ν : ℤ, ν ≠ 0 → ∃ c x2 : ℝ, 0 < c ∧ ∀ x : ℝ, x2 ≤ x →
      c*x/Real.log x ≤ ((good ν x).card : ℝ) := by
  classical
  obtain ⟨B, hB, K, hK, hsmall⟩ := bv_small_squares hBV
  obtain ⟨c0, hc0, hQ⟩ := dyadic_Q_lower hD
  intro ν hν
  have hevent : ∀ᶠ x : ℝ in atTop,
      (c0/96)*x/Real.log x ≤ ((good ν x).card : ℝ) := by
    filter_upwards [eventually_geometry ν, eventually_level ν B hB.le, hQ ν,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (6144*K/c0)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (384/c0))]
      with x hg hlevel hmass hKL hLL
    dsimp only at hg
    obtain ⟨hx4, hy2, hP, hPy, hyhi, hloglo, hloghi, hlarge, hL⟩ := hg
    let L := Real.log x
    let y := (⌊x⌋₊ : ℝ)+(ν : ℝ)
    let H := ⌊L^2⌋₊
    let S := (Icc 2 H).filter fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ ν
    have hx0 : 0 < x := by linarith
    have hL0 : 0 < L := by dsimp [L]; linarith
    have hy0 : 0 < y := by dsimp [y]; linarith
    have hly0 : 0 < Real.log y := Real.log_pos (by dsimp [y]; linarith)
    have hH : 1 ≤ H := by
      apply Nat.floor_pos.mpr
      dsimp [L]
      nlinarith
    have hHlo : L^2/2 ≤ (H : ℝ) := by
      have hh := Nat.lt_floor_add_one (L^2)
      dsimp [H]
      dsimp [L] at *
      nlinarith
    have hS : ∀ p ∈ S, p.Prime ∧ ¬ (p : ℤ) ∣ ν := by
      intro p hp
      exact (mem_filter.mp hp).2
    have hsmall' := hsmall ν x S hS
      (fun q hq => (shift_bounds hlarge hq).1.le) hy2 hP hPy
      (fun p hp => by
        have hpH := (mem_Icc.mp (mem_filter.mp hp).1).2
        have hh : ((p^2 : ℕ) : ℝ) ≤ ((H^2 : ℕ) : ℝ) := by exact_mod_cast (Nat.pow_le_pow_left hpH 2)
        exact hh.trans_lt hlevel)
    have hgood := squarefree_of_small_bound hν hlarge H hH hsmall'
    have htail : (⌊x⌋₊ : ℝ)/(H : ℝ) ≤ 2*x/L^2 := by
      calc
        _ ≤ x/(H : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hx0.le) (Nat.cast_nonneg H)
        _ ≤ x/(L^2/2) := div_le_div_of_nonneg_left hx0.le (by positivity) hHlo
        _ = _ := by ring
    have herr : 2*K*y / Real.log y ^ (3 : ℝ) ≤ 32*K*x/L^3 := by
      rw [show Real.log y ^ (3 : ℝ) = Real.log y ^ (3 : ℕ) from Real.rpow_natCast _ 3]
      calc
        _ ≤ (2*K*(2*x))/((L/2)^3) := by
          apply div_le_div₀
          · positivity
          · nlinarith
          · positivity
          · exact pow_le_pow_left₀ (by positivity) hloglo 3
        _ = _ := by ring
    apply error_budget hc0 hx0.le hL hKL hLL hmass
    dsimp [y, S] at herr hgood
    linarith
  obtain ⟨x2, hx2⟩ := eventually_atTop.mp hevent
  exact ⟨c0/96, x2, by positivity, hx2⟩

/-- A direct finite count, avoiding any reliance on this file's helper notation. -/
lemma good_eq_explicit (ν : ℤ) (x : ℝ) :
    good ν x = ((Icc 1 ((⌊x⌋₊ : ℤ)+ν).toNat).filter fun q : ℕ =>
      q.Prime ∧ x/2 < (q : ℝ) ∧ Squarefree (((q : ℤ)-ν).toNat)) := by
  classical
  apply Finset.ext
  intro q
  change q ∈ (Q ν x).filter (fun q => Squarefree (shift ν q)) ↔ _
  rw [Finset.mem_filter, Finset.mem_filter, mem_Q, Finset.mem_Icc]
  simp only [shift]
  constructor
  · rintro ⟨⟨hp, hlo, hhi⟩, hsq⟩
    have hz : (q : ℤ) ≤ (⌊x⌋₊ : ℤ)+ν := by exact_mod_cast hhi
    exact ⟨⟨hp.one_le, by omega⟩, hp, hlo, hsq⟩
  · rintro ⟨⟨hq1, hqhi⟩, hp, hlo, hsq⟩
    have hz : (q : ℤ) ≤ (⌊x⌋₊ : ℤ)+ν := by omega
    exact ⟨⟨hp, hlo, by exact_mod_cast hz⟩, hsq⟩

/-- The target with the count fully written out; ν is subtracted in ℤ before taking toNat. -/
theorem squarefree_shifted_primes_explicit (hBV : BV.BVIn) (hD : Moduli.DyadicIn) :
    ∀ ν : ℤ, ν ≠ 0 → ∃ c x2 : ℝ, 0 < c ∧ ∀ x : ℝ, x2 ≤ x →
      c*x/Real.log x ≤
        (((Icc 1 ((⌊x⌋₊ : ℤ)+ν).toNat).filter fun q : ℕ =>
          q.Prime ∧ x/2 < (q : ℝ) ∧ Squarefree (((q : ℤ)-ν).toNat)).card : ℝ) := by
  simpa only [good_eq_explicit] using squarefree_shifted_primes hBV hD

/-- Signed shift pins, including the omitted zero/negative arguments in small controls. -/
theorem shift_pins : shift 2 7 = 5 ∧ shift (-3) 7 = 10 ∧ shift 2 2 = 0 ∧ shift 4 2 = 0 := by
  norm_num [shift]

theorem Q_positive_shift_pin : Q 2 10 = {7,11} := by
  classical
  ext q
  rw [mem_Q]
  norm_num only [Nat.floor_ofNat, Nat.cast_ofNat]
  constructor
  · rintro ⟨hp, hlo, hhi⟩
    have hq : q ≤ 12 := by exact_mod_cast (show (q : ℝ) ≤ 12 by linarith)
    interval_cases q <;> norm_num at *
  · simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> norm_num

theorem Q_negative_shift_pin : Q (-3) 10 = {7} := by
  classical
  ext q
  rw [mem_Q]
  norm_num only [Nat.floor_ofNat, Nat.cast_ofNat, Int.cast_neg, Int.cast_ofNat]
  constructor
  · rintro ⟨hp, hlo, hhi⟩
    have hq : q ≤ 7 := by exact_mod_cast (show (q : ℝ) ≤ 7 by linarith)
    interval_cases q <;> norm_num at *
  · simp only [mem_singleton]
    rintro rfl
    norm_num

/-- A failing all-x control: positivity cannot be omitted from the excluded-prime argument. -/
theorem zero_shift_control :
    2 ∈ Q 2 1 ∧ (2 : ℤ) ∣ (2 : ℤ) ∧ (2^2 : ℕ) ∣ shift 2 2 ∧
      ¬ Squarefree (shift 2 2) := by
  norm_num [mem_Q, shift]

/-- The prime-density hypothesis is essential: all integers already exceed 11/12. -/
theorem composite_density_control :
    (11/12 : ℝ) < ∑ n ∈ Icc (2 : ℕ) 13, (1 : ℝ) / ((n : ℝ)*((n : ℝ)-1)) := by
  norm_num [Finset.sum_Icc_succ_top]

end SharpSquare1552
