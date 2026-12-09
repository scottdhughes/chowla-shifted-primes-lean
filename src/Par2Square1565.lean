import Par2Defs
import SharpSquare1552
import ModuliAuxClassical
import ModuliAuxDimension

/-! Plan-free prework for required intermediate (iii), unit.
The target below is a draft interface, not a claimed theorem. -/
namespace Par2Square1565
open Finset Filter

noncomputable def PP (ν : ℤ) (x : ℝ) : Finset ℕ :=
  ModuliLowAux1533.apInterval 1 1 (ν.natAbs : ℝ) x

def shift (ν : ℤ) (p : ℕ) : ℕ := ((p : ℤ) + ν).toNat

noncomputable def density (ν : ℤ) (q : ℕ) : ℝ :=
  if (q : ℤ) ∣ ν then 0 else 1 / ((q : ℝ) - 1)

open Classical in
noncomputable def bad (ν : ℤ) (x Z : ℝ) : Finset ℕ :=
  (PP ν x).filter fun p => Par2.Rough Z (shift ν p) ∧ ¬ Squarefree (shift ν p)

def Target : Prop :=
  BV.BVIn → FundLemma.Upper → Moduli.BandEst →
  ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ C x2 : ℝ, ∀ x : ℝ, x2 ≤ x →
  ∀ Z : ℝ, 2 ≤ Z → Z ≤ Real.exp (Real.log x ^ (1/2 : ℝ)) →
    ((bad ν x Z).card : ℝ) ≤
      (5/12 : ℝ) * (1 + Real.exp (-2)) * (PP ν x).card *
        FundLemma.V (density ν) (ModuliAux.cutoff Z) + C*x/Real.log x^2

/-- Squarefree d makes q the unique repeated prime, even if q divides d. -/
lemma square_modulus_injective {d e q r : ℕ}
    (hd : Squarefree d) (he : Squarefree e) (hq : q.Prime) (hr : r.Prime)
    (h : d*q^2 = e*r^2) : d = e ∧ q = r := by
  have hdiv : q^2 ∣ e*r^2 := by rw [← h]; exact dvd_mul_left _ _
  have hqr2 : q ∣ r^2 := by
    have hh := he.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right
      (k := 1) hq.prime hdiv
    simpa using hh
  have hqr : q ∣ r := hq.dvd_of_dvd_pow hqr2
  have hEq : q = r := (hr.eq_one_or_self_of_dvd q hqr).resolve_left hq.ne_one
  subst r
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos 2) h, rfl⟩

/-- A single image of the product set is the modulus set consumed by BV. -/
theorem bv_square_moduli (hBV : BV.BVIn) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : ℝ, 2 ≤ x → ∀ D H : ℝ, 0 ≤ D → 0 ≤ H →
    D*H^2 ≤ Real.sqrt x / Real.log x^B →
    ∀ S T : Finset ℕ,
      (∀ q ∈ S, q.Prime ∧ (q : ℝ) ≤ H) →
      (∀ d ∈ T, Squarefree d ∧ (d : ℝ) < D) →
    ∀ r : ℕ → ℕ,
      (∀ q ∈ S, ∀ d ∈ T, Nat.Coprime (r (d*q^2)) (d*q^2)) →
    ∀ P : ℝ, 0 ≤ P → P ≤ x →
      (∑ q ∈ S, ∑ d ∈ T,
        |(BV.piAP (d*q^2) (r (d*q^2)) x - BV.piAP (d*q^2) (r (d*q^2)) P) -
          (BV.piAP 1 1 x - BV.piAP 1 1 P) / ((d*q^2).totient : ℝ)|) ≤
        2*K*x / Real.log x^(3 : ℝ) := by
  classical
  obtain ⟨B,hB,K,hK,hbv⟩ := ModuliLowAux1533.BVIn_two_heights_level hBV
  refine ⟨B,hB,K,hK,?_⟩
  intro x hx D H hD hH hlev S T hS hT r hr P hP hPx
  let f : ℕ × ℕ → ℕ := fun a => a.2*a.1^2
  let U := (S.product T).image f
  have hinj : Set.InjOn f (↑(S.product T) : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    obtain ⟨haS,haT⟩ := mem_product.mp ha
    obtain ⟨hbS,hbT⟩ := mem_product.mp hb
    obtain ⟨hd,hq⟩ := square_modulus_injective (hT _ haT).1 (hT _ hbT).1
      (hS _ haS).1 (hS _ hbS).1 hab
    exact Prod.ext hq hd
  have hU : ∀ m ∈ U, 1 ≤ m ∧ (m : ℝ) < D*H^2 := by
    intro m hm
    obtain ⟨⟨q,d⟩,hqd,rfl⟩ := mem_image.mp hm
    obtain ⟨hq,hd⟩ := mem_product.mp hqd
    have hp := (hS q hq).1
    have hd0 : 0 < d := Nat.pos_of_ne_zero (hT d hd).1.ne_zero
    have hqR : (0 : ℝ) < q := by exact_mod_cast hp.pos
    refine ⟨Nat.succ_le_of_lt (mul_pos hd0 (pow_pos hp.pos 2)), ?_⟩
    change ((d*q^2 : ℕ) : ℝ) < D*H^2
    push_cast
    calc
      (d : ℝ)*(q : ℝ)^2 < D*(q : ℝ)^2 :=
        mul_lt_mul_of_pos_right (hT d hd).2 (sq_pos_of_pos hqR)
      _ ≤ D*H^2 := mul_le_mul_of_nonneg_left
        (by nlinarith [(hS q hq).2]) hD
  have hrU : ∀ m ∈ U, Nat.Coprime (r m) m := by
    intro m hm
    obtain ⟨⟨q,d⟩,hqd,rfl⟩ := mem_image.mp hm
    exact hr q (mem_product.mp hqd).1 d (mem_product.mp hqd).2
  have hbound := hbv x hx (D*H^2) hlev U hU r hrU P hP hPx
  dsimp only [U] at hbound
  rw [sum_image hinj] at hbound
  simpa only [Finset.product_eq_sprod, Finset.sum_product, f] using hbound

lemma mem_PP (ν : ℤ) (x : ℝ) (p : ℕ) :
    p ∈ PP ν x ↔ p.Prime ∧ ν.natAbs < p ∧ (p : ℝ) ≤ x := by
  rw [PP, ModuliLowAux1533.mem_apInterval]
  simp only [Nat.mod_one, and_true]
  constructor
  · rintro ⟨hp,hlo,hhi⟩
    exact ⟨hp, by exact_mod_cast hlo, hhi⟩
  · rintro ⟨hp,hlo,hhi⟩
    exact ⟨hp, by exact_mod_cast hlo, hhi⟩

lemma shift_pos {ν : ℤ} {x : ℝ} {p : ℕ} (hp : p ∈ PP ν x) :
    0 < (p : ℤ)+ν := by
  have hh : (ν.natAbs : ℤ) < p := by exact_mod_cast (mem_PP ν x p).mp hp |>.2.1
  have hneg : -ν ≤ ((-ν).natAbs : ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at hneg
  omega

lemma shift_bounds {ν : ℤ} {x : ℝ} {p : ℕ} (hp : p ∈ PP ν x) :
    0 < shift ν p ∧ shift ν p ≤ ⌊x⌋₊ + ν.natAbs := by
  have hpos := shift_pos hp
  have hpp := (mem_PP ν x p).mp hp
  have hpf := (ModuliLowAux1533.prime_le_floor hpp.1 x).mpr hpp.2.2
  have : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
  simp only [shift]
  omega

/-- Both signs of nu are handled before the prime divisor is excluded. -/
lemma excluded_prime {ν : ℤ} (hν : ν ≠ 0) {x : ℝ} {p q : ℕ}
    (hp : p ∈ PP ν x) (hq : q.Prime) (hqn : (q : ℤ) ∣ ν) :
    ¬ q ∣ shift ν p := by
  intro hdiv
  have hp0 := shift_pos hp
  have hqi := (ModuliAuxSieve.dvd_toNat_iff q _ hp0.le).mp hdiv
  have hqp : (q : ℤ) ∣ (p : ℤ) := by
    convert dvd_sub hqi hqn using 1 <;> ring
  have hqpn : q ∣ p := by exact_mod_cast hqp
  have heq := ((mem_PP ν x p).mp hp).1.eq_one_or_self_of_dvd q hqpn
  have hqpEq : q = p := heq.resolve_left hq.ne_one
  subst q
  have hnu : p ∣ ν.natAbs := Int.natCast_dvd.mp hqn
  have hne : ν.natAbs ≠ 0 := by simpa using hν
  exact (not_le_of_gt ((mem_PP ν x p).mp hp).2.1)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hnu)

/-- Exact square witness with all exclusions needed by the small-square sieve. -/
theorem bad_witness {ν : ℤ} (hν : ν ≠ 0) {x Z : ℝ} {p : ℕ}
    (hp : p ∈ bad ν x Z) :
    ∃ q : ℕ, q.Prime ∧ Z < (q : ℝ) ∧ ¬ (q : ℤ) ∣ ν ∧
      q^2 ∣ shift ν p ∧ q^2 ≤ ⌊x⌋₊ + ν.natAbs := by
  classical
  obtain ⟨hpP,hr,hbad⟩ := mem_filter.mp hp
  obtain ⟨q,hq,hsq⟩ : ∃ q : ℕ, q.Prime ∧ q*q ∣ shift ν p := by
    simpa only [Nat.squarefree_iff_prime_squarefree, not_forall,
      not_not, exists_prop] using hbad
  have hq2 : q^2 ∣ shift ν p := by simpa only [pow_two] using hsq
  have hqd : q ∣ shift ν p := (dvd_pow_self q (by omega : 2 ≠ 0)).trans hq2
  have hn := shift_bounds hpP
  refine ⟨q,hq,hr q (Nat.mem_primeFactors.mpr ⟨hq,hqd,by omega⟩),?_,hq2,?_⟩
  · intro hqnu
    exact excluded_prime hν hpP hq hqnu hqd
  · exact (Nat.le_of_dvd hn.1 hq2).trans hn.2

lemma density_two {ν : ℤ} (he : Even ν) : density ν 2 = 0 := by
  have hd : (2 : ℤ) ∣ ν := even_iff_two_dvd.mp he
  simp [density, hd]

lemma density_le (ν : ℤ) {q : ℕ} (hq : 3 ≤ q) :
    density ν q ≤ 1 / ((q : ℝ)-1) := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold density
  split_ifs
  · exact div_nonneg zero_le_one (by linarith)
  · exact le_rfl

lemma density_admissible {ν : ℤ} (he : Even ν) {q : ℕ} (hq : q.Prime) :
    0 ≤ density ν q ∧ density ν q < 1 := by
  by_cases hq2 : q = 2
  · subst q; rw [density_two he]; norm_num
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  constructor
  · unfold density; split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one (by linarith)
  · exact (density_le ν hq3).trans_lt ((div_lt_one (by linarith)).mpr (by linarith))

lemma gm_good {ν : ℤ} {d : ℕ} (hd : Squarefree d)
    (hg : ∀ p ∈ d.primeFactors, ¬ (p : ℤ) ∣ ν) :
    FundLemma.gm (density ν) d = 1 / (d.totient : ℝ) := by
  have ht : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul]
  rw [ht, Nat.cast_prod, FundLemma.gm, one_div, ← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  rw [density, ite_eq_right (hg p hp)]
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  exact one_div _

lemma good_coprime {ν : ℤ} {d : ℕ} (hd : d ≠ 0)
    (hg : ∀ p ∈ d.primeFactors, ¬ (p : ℤ) ∣ ν) : Nat.Coprime d ν.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpν
  exact hg p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩) (Int.natCast_dvd.mpr hpν)

open Classical in
noncomputable def squarePrimes (ν : ℤ) (x : ℝ) (q : ℕ) : Finset ℕ :=
  (PP ν x).filter fun p => q^2 ∣ shift ν p

noncomputable def squareA (ν : ℤ) (x : ℝ) (q : ℕ) : Finset ℕ :=
  (squarePrimes ν x q).image (shift ν)

noncomputable def squareW (ν : ℤ) (x : ℝ) (q n : ℕ) : ℝ :=
  ∑ p ∈ squarePrimes ν x q, if shift ν p = n then (1 : ℝ) else 0

lemma squareW_nonneg (ν : ℤ) (x : ℝ) (q n : ℕ) : 0 ≤ squareW ν x q n :=
  ModuliAuxSieve.fiberWeight_nonneg _ _ (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) n

lemma squareAd_raw (ν : ℤ) (x : ℝ) (q d : ℕ) :
    FundLemma.Ad (squareA ν x q) (squareW ν x q) d =
      (((squarePrimes ν x q).filter fun p => d ∣ shift ν p).card : ℝ) := by
  classical
  have hh := ModuliAuxSieve.Ad_image_fiber (squarePrimes ν x q) (shift ν)
    (fun _ => (1 : ℝ)) d
  unfold squareA squareW
  rw [hh]
  simp

lemma squareAd_eq (ν : ℤ) (x : ℝ) (q d : ℕ) (hc : Nat.Coprime d (q^2)) :
    FundLemma.Ad (squareA ν x q) (squareW ν x q) d =
      (((PP ν x).filter fun p => d*q^2 ∣ shift ν p).card : ℝ) := by
  classical
  rw [squareAd_raw]
  congr 2
  ext p
  simp only [squarePrimes, mem_filter]
  constructor
  · rintro ⟨⟨hp,hq⟩,hd⟩
    exact ⟨hp,hc.mul_dvd_of_dvd_of_dvd hd hq⟩
  · rintro ⟨hp,hdq⟩
    exact ⟨⟨hp,(dvd_mul_left _ _).trans hdq⟩,(dvd_mul_right _ _).trans hdq⟩

lemma PP_card (ν : ℤ) {x : ℝ} (hx : (ν.natAbs : ℝ) ≤ x) :
    ((PP ν x).card : ℝ) = BV.piAP 1 1 x - BV.piAP 1 1 (ν.natAbs : ℝ) :=
  (ModuliLowAux1533.piAP_sub 1 1 hx).symm

lemma class_count (ν : ℤ) {x : ℝ} (hx : (ν.natAbs : ℝ) ≤ x) (m r : ℕ)
    (hr : ∀ p : ℕ, (m : ℤ) ∣ (p : ℤ)+ν ↔ p % m = r % m) :
    (((PP ν x).filter fun p => m ∣ shift ν p).card : ℝ) =
      BV.piAP m r x - BV.piAP m r (ν.natAbs : ℝ) := by
  classical
  rw [ModuliLowAux1533.piAP_sub m r hx]
  congr 1
  apply congrArg Finset.card
  ext p
  rw [mem_filter, ModuliLowAux1533.mem_apInterval]
  constructor
  · rintro ⟨hp,hd⟩
    obtain ⟨hpp,hlo,hhi⟩ := (mem_PP ν x p).mp hp
    refine ⟨hpp,by exact_mod_cast hlo,hhi,?_⟩
    exact (hr p).mp ((ModuliAuxSieve.dvd_toNat_iff m _ (shift_pos hp).le).mp hd)
  · rintro ⟨hpp,hlo,hhi,hm⟩
    have hp := (mem_PP ν x p).mpr ⟨hpp,by exact_mod_cast hlo,hhi⟩
    exact ⟨hp,(ModuliAuxSieve.dvd_toNat_iff m _ (shift_pos hp).le).mpr ((hr p).mpr hm)⟩

/-- The model N/(q(q-1)) gives exactly the BV error, not an extra error per q. -/
lemma square_remainder_term {ν : ℤ} {x : ℝ} (hx : (ν.natAbs : ℝ) ≤ x)
    {q d r : ℕ} (hq : q.Prime) (hd : Squarefree d) (hc : Nat.Coprime d q)
    (hg : ∀ p ∈ d.primeFactors, ¬ (p : ℤ) ∣ ν)
    (hr : ∀ p : ℕ, ((d*q^2 : ℕ) : ℤ) ∣ (p : ℤ)+ν ↔ p % (d*q^2) = r % (d*q^2)) :
    FundLemma.Ad (squareA ν x q) (squareW ν x q) d -
        ((PP ν x).card / ((q : ℝ)*((q : ℝ)-1))) * FundLemma.gm (density ν) d =
      (BV.piAP (d*q^2) r x - BV.piAP (d*q^2) r (ν.natAbs : ℝ)) -
        (BV.piAP 1 1 x - BV.piAP 1 1 (ν.natAbs : ℝ)) / ((d*q^2).totient : ℝ) := by
  rw [squareAd_eq ν x q d (hc.pow_right 2), class_count ν hx (d*q^2) r hr,
    gm_good hd hg, PP_card ν hx, Nat.totient_mul (hc.pow_right 2)]
  have ht : (q^2).totient = q*(q-1) := by
    simpa using Nat.totient_prime_pow_succ hq 1
  rw [ht, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The 11/12 pack bound becomes 5/12 after inserting the omitted prime 2. -/
lemma odd_prime_reciprocal_le (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ 3 ≤ q) :
    (∑ q ∈ S, (1 : ℝ)/((q : ℝ)*((q : ℝ)-1))) ≤ 5/12 := by
  have h2 : 2 ∉ S := by intro hh; have := (hS 2 hh).2; omega
  have hb := SharpSquare1552.prime_reciprocal_le (insert 2 S) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · norm_num
    · exact (hS q hq).1)
  rw [sum_insert h2] at hb
  norm_num only [Nat.cast_ofNat, inv_eq_one_div] at hb
  linarith

/-- The tail needs no primality and no +sqrt(x) loss. -/
lemma tail_union (ν : ℤ) (x : ℝ) (T : Finset ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hT : ∀ q ∈ T, H < q) :
    (((T.biUnion fun q => (PP ν x).filter fun p => q^2 ∣ shift ν p).card : ℝ)) ≤
      ((⌊x⌋₊ + ν.natAbs : ℕ) : ℝ) / H := by
  have hh := SharpSquare1552.tail_union_le (PP ν x) T (-ν)
    (⌊x⌋₊ + ν.natAbs) H hH
    (by intro p hp; simpa using shift_pos hp)
    (by intro p hp; simpa [SharpSquare1552.shift, shift] using (shift_bounds hp).2) hT
  have hs : SharpSquare1552.shift (-ν) = shift ν := by
    funext p
    simp only [SharpSquare1552.shift, shift, sub_neg_eq_add]
  rw [hs] at hh
  exact hh

/-- The upper Fundamental Lemma with its exact exp(-2) coefficient. -/
lemma upper_sieve (hUpper : FundLemma.Upper) {K z : ℝ} (hK : 1 ≤ K) (hz : 2 ≤ z)
    (g : ℕ → ℝ) (hg : ∀ p ∈ FundLemma.primesLT z, 0 ≤ g p ∧ g p < 1)
    (hdim : FundLemma.Dim g 1 K z) (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ)
    (ha : ∀ n ∈ A, 0 ≤ a n) (hX : 0 ≤ X) :
    FundLemma.S A a z ≤ X*FundLemma.V g z*(1+Real.exp (-2)) +
      FundLemma.Rem A a X g z (z^(11+10*Real.log K)) := by
  have hK0 : 0 < K := by linarith
  have hz0 : 0 < z := by linarith
  have hlz : Real.log z ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have hD : z^(9*(1 : ℝ)+2) ≤ z^(11+10*Real.log K) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have := Real.log_nonneg hK
    linarith
  have hf : Real.exp (9-Real.log (z^(11+10*Real.log K))/Real.log z)*K^(10 : ℕ) =
      Real.exp (-2) := by
    rw [Real.log_rpow hz0, mul_div_cancel_right₀ _ hlz]
    have he : Real.exp (10*Real.log K) = K^(10 : ℕ) := by
      simpa [Real.exp_log hK0] using Real.exp_nat_mul (Real.log K) 10
    rw [←he, ←Real.exp_add]
    congr 1
    ring
  have hb := hUpper 1 K z (z^(11+10*Real.log K)) (by norm_num) hK hz hD
    g hg hdim A a X ha hX
  norm_num only [mul_one] at hb
  rw [hf] at hb
  exact hb

end Par2Square1565
