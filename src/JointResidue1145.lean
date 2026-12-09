import Mathlib
import SelbergPackStmt

/-!
# unit probe: a mixed-density joint sieve as an `SelbergPack.SelbergSieve` (local, not frozen)

Generic finite residue sieve: `S` a finite set of primes, `Ω p : Finset (ZMod p)` the forbidden
classes at `p`. The integers `n ∈ (Y1, Y2]` are pushed to `F n = ∏_{p ∈ S, n mod p ∈ Ω p} p`, with
fibre weights, so that `d ∣ F n ↔ ∀ p ∣ d, n mod p ∈ Ω p` for `d ∣ ∏ S`. Density
`ν = prodPrimeFactors (|Ω p| / p)`. The remainder satisfies `|rem d| ≤ ∏_{p ∣ d} |Ω p|` (CRT).
-/

open scoped BigOperators ArithmeticFunction.omega
open Finset SelbergPack

noncomputable section
namespace JointResidue1145

/-- Mathlib alone: a product of distinct primes is squarefree. -/
theorem product_squarefree (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (hS p hp).squarefree)
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq


/-- One residue class has discrepancy at most one on `(Y1, Y2]` (reversed endpoints included). -/
theorem class_error (Y1 Y2 d v : ℕ) (hd : 0 < d) :
    |((((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℕ) : ℝ) -
      ((Y2 - Y1 : ℕ) : ℝ) / d| ≤ 1 := by
  have hq : |((((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℕ) : ℚ) -
      ((Y2 - Y1 : ℕ) : ℚ) / d| ≤ 1 := by
    by_cases hle : Y1 ≤ Y2
    · have hdq : (0 : ℚ) < d := by exact_mod_cast hd
      have hxy : ((Y1 : ℚ) - v) / d ≤ ((Y2 : ℚ) - v) / d := by gcongr
      have hc := Nat.Ioc_filter_modEq_card Y1 Y2 hd v
      rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))] at hc
      have hcq : (((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℚ) =
          (⌊((Y2 : ℚ) - v) / d⌋ : ℚ) - (⌊((Y1 : ℚ) - v) / d⌋ : ℚ) := by
        exact_mod_cast hc
      have hx1 := Int.floor_le (((Y1 : ℚ) - v) / d)
      have hx2 := Int.lt_floor_add_one (((Y1 : ℚ) - v) / d)
      have hy1 := Int.floor_le (((Y2 : ℚ) - v) / d)
      have hy2 := Int.lt_floor_add_one (((Y2 : ℚ) - v) / d)
      rw [hcq, Nat.cast_sub hle, abs_le]
      have heq : ((Y2 : ℚ) - Y1) / d = ((Y2 : ℚ) - v) / d - ((Y1 : ℚ) - v) / d := by ring
      rw [heq]
      constructor <;> linarith
    · have he : Ioc Y1 Y2 = ∅ := Ioc_eq_empty (by omega)
      simp [he, Nat.sub_eq_zero_of_le (by omega : Y2 ≤ Y1)]
  have hreal := (Rat.cast_le (K := ℝ)).mpr hq
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using hreal

/-- A set `R` of residues modulo `d`: discrepancy at most `|R|` on `(Y1, Y2]`. -/
theorem set_error (Y1 Y2 d : ℕ) (hd : 0 < d) (R : Finset ℕ) (hR : R ⊆ range d) :
    |(((Ioc Y1 Y2).filter (fun n => n % d ∈ R)).card : ℝ) -
      (R.card : ℝ) * (((Y2 - Y1 : ℕ) : ℝ) / d)| ≤ R.card := by
  have hfib : ((Ioc Y1 Y2).filter (fun n => n % d ∈ R)).card =
      ∑ v ∈ R, ((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun n => n % d) (t := R)
      (fun n hn => mem_coe.mpr (mem_filter.mp (mem_coe.mp hn)).2)]
    refine sum_congr rfl fun v hv => ?_
    have hvd : v < d := mem_range.mp (hR hv)
    rw [filter_filter]
    congr 1
    ext n
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hvd]
    constructor
    · rintro ⟨hn, -, h⟩; exact ⟨hn, h⟩
    · rintro ⟨hn, h⟩; exact ⟨hn, h ▸ hv, h⟩
  rw [hfib]
  push_cast
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  calc |∑ v ∈ R, ((((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℝ) -
        ((Y2 - Y1 : ℕ) : ℝ) / d)|
      ≤ ∑ v ∈ R, |((((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℝ) -
        ((Y2 - Y1 : ℕ) : ℝ) / d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ R, (1 : ℝ) := sum_le_sum fun v _ => class_error Y1 Y2 d v hd
    _ = R.card := by simp

/-- The residues modulo `∏ T` lying in `Ω p` modulo every prime `p ∈ T`. -/
def crtSet (T : Finset ℕ) (Ω : (p : ℕ) → Finset (ZMod p)) : Finset ℕ :=
  (range (∏ p ∈ T, p)).filter (fun r => ∀ p ∈ T, ((r : ℕ) : ZMod p) ∈ Ω p)

/-- Chinese remainder theorem: `|crtSet T Ω| = ∏_{p ∈ T} |Ω p|`. -/
theorem crtSet_card (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p)) :
    (crtSet T Ω).card = ∏ p ∈ T, (Ω p).card := by
  induction T using Finset.induction_on with
  | empty =>
    simp [crtSet]
  | insert q T hq ih =>
    have hqp : q.Prime := hT q (mem_insert_self q T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (mem_insert_of_mem hp)
    set d := ∏ p ∈ T, p with hd_def
    have hd0 : d ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hT' p hp).ne_zero
    have hq0 : q ≠ 0 := hqp.ne_zero
    haveI : NeZero q := ⟨hq0⟩
    have hco : q.Coprime d := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hqp (hT' p hp)).mpr (fun h => hq (h ▸ hp))
    have hmodp : ∀ p ∈ T, ∀ r : ℕ, (((r % d : ℕ) : ZMod p)) = ((r : ℕ) : ZMod p) := by
      intro p hp r
      rw [ZMod.natCast_eq_natCast_iff]
      exact (Nat.mod_modEq r d).of_dvd (dvd_prod_of_mem _ hp)
    rw [prod_insert hq, ← ih hT']
    unfold crtSet
    rw [prod_insert hq, ← hd_def, ← card_product]
    refine card_bij' (fun r _ => (((r : ℕ) : ZMod q), r % d))
      (fun xs _ => (Nat.chineseRemainder hco xs.1.val xs.2 : ℕ)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_range, forall_mem_insert] at hr
      simp only [mem_product, mem_filter, mem_range]
      refine ⟨hr.2.1, Nat.mod_lt _ (Nat.pos_of_ne_zero hd0), fun p hp => ?_⟩
      rw [hmodp p hp]; exact hr.2.2 p hp
    · intro xs hxs
      simp only [mem_product, mem_filter, mem_range] at hxs
      simp only [mem_filter, mem_range, forall_mem_insert]
      have hc := (Nat.chineseRemainder hco xs.1.val xs.2).prop
      refine ⟨Nat.chineseRemainder_lt_mul hco _ _ hq0 hd0, ?_, fun p hp => ?_⟩
      · have : ((Nat.chineseRemainder hco xs.1.val xs.2 : ℕ) : ZMod q) = ((xs.1.val : ℕ) : ZMod q) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc.1
        rw [this, ZMod.natCast_zmod_val]; exact hxs.1
      · have : ((Nat.chineseRemainder hco xs.1.val xs.2 : ℕ) : ZMod p) = ((xs.2 : ℕ) : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hc.2.of_dvd (dvd_prod_of_mem _ hp))
        rw [this]; exact hxs.2.2 p hp
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      have hc := (Nat.chineseRemainder hco (((r : ℕ) : ZMod q)).val (r % d)).prop
      have h1 : (Nat.chineseRemainder hco (((r : ℕ) : ZMod q)).val (r % d) : ℕ) ≡ r [MOD q] := by
        refine hc.1.trans ?_
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      have h2 : (Nat.chineseRemainder hco (((r : ℕ) : ZMod q)).val (r % d) : ℕ) ≡ r [MOD d] :=
        hc.2.trans (Nat.mod_modEq r d)
      have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h1, h2⟩
      exact h3.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul hco _ _ hq0 hd0) hr.1
    · intro xs hxs
      simp only [mem_product, mem_filter, mem_range] at hxs
      have hc := (Nat.chineseRemainder hco xs.1.val xs.2).prop
      refine Prod.ext ?_ ?_
      · show ((Nat.chineseRemainder hco xs.1.val xs.2 : ℕ) : ZMod q) = xs.1
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hc.1, ZMod.natCast_zmod_val]
      · show (Nat.chineseRemainder hco xs.1.val xs.2 : ℕ) % d = xs.2
        have := hc.2
        unfold Nat.ModEq at this
        rw [this, Nat.mod_eq_of_lt hxs.2.1]

/-- The image map: the product of the primes of `S` at which `n` is in a forbidden class. -/
def F (S : Finset ℕ) (Ω : (p : ℕ) → Finset (ZMod p)) (n : ℕ) : ℕ :=
  ∏ p ∈ S.filter (fun p => ((n : ℕ) : ZMod p) ∈ Ω p), p

/-- The density: `ν(d) = ∏_{p ∣ d} |Ω p| / p`. -/
def nuFun (Ω : (p : ℕ) → Finset (ZMod p)) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => ((Ω p).card : ℝ) / p)

theorem prime_mem_of_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq]

/-- The joint residue sieve as an `SelbergPack.SelbergSieve`, level `D`. -/
def residueSieve (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) : SelbergPack.SelbergSieve where
  support := (Ioc Y1 Y2).image (F S Ω)
  prodPrimes := ∏ p ∈ S, p
  prodPrimes_squarefree := product_squarefree S hS
  weights := fun m => (((Ioc Y1 Y2).filter (fun n => F S Ω n = m)).card : ℝ)
  weights_nonneg := fun _ => Nat.cast_nonneg _
  totalMass := ((Y2 - Y1 : ℕ) : ℝ)
  nu := nuFun Ω
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp hdvd
    have hpS := prime_mem_of_dvd hS hp hdvd
    simp only [nuFun, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      prod_singleton]
    exact div_pos (by exact_mod_cast hpos p hpS) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hdvd
    have hpS := prime_mem_of_dvd hS hp hdvd
    simp only [nuFun, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      prod_singleton]
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast hlt p hpS
  level := D
  one_le_level := hD


/-- Fibre identity: a sum over the image with fibre weights is a sum over the interval. -/
theorem fibre_sum (S : Finset ℕ) (Ω : (p : ℕ) → Finset (ZMod p)) (Y1 Y2 : ℕ) (G : ℕ → Prop) [DecidablePred G] :
    (∑ m ∈ (Ioc Y1 Y2).image (F S Ω),
        if G m then (((Ioc Y1 Y2).filter (fun n => F S Ω n = m)).card : ℝ) else 0) =
      (((Ioc Y1 Y2).filter (fun n => G (F S Ω n))).card : ℝ) := by
  rw [card_eq_sum_card_image (F S Ω) ((Ioc Y1 Y2).filter (fun n => G (F S Ω n)))]
  push_cast
  rw [← sum_filter]
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    rw [mem_filter] at hn ⊢
    exact ⟨mem_image_of_mem _ hn.1, hn.2⟩
  · intro m hm
    rw [mem_sdiff, mem_filter] at hm
    obtain ⟨⟨hmi, hG⟩, hns⟩ := hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hmi
    exact absurd (mem_image_of_mem _ (mem_filter.mpr ⟨hn, hG⟩)) hns
  · intro m hm
    obtain ⟨n0, hn0, rfl⟩ := mem_image.mp hm
    have hG : G (F S Ω n0) := (mem_filter.mp hn0).2
    congr 2
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hn, -⟩, h⟩; exact ⟨hn, h⟩
    · rintro ⟨hn, h⟩; exact ⟨⟨hn, by rw [h]; exact hG⟩, h⟩

/-- `d ∣ F n` for squarefree `d ∣ ∏ S` iff `n` is forbidden at every prime of `d`. -/
theorem dvd_F_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p)) {d : ℕ} (hd : d ∣ ∏ p ∈ S, p) (n : ℕ) :
    d ∣ F S Ω n ↔ ∀ p ∈ d.primeFactors, ((n : ℕ) : ZMod p) ∈ Ω p := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (product_squarefree S hS)
  have hT : ∀ p ∈ S.filter (fun p => ((n : ℕ) : ZMod p) ∈ Ω p), p.Prime :=
    fun p hp => hS p (mem_filter.mp hp).1
  have hF0 : F S Ω n ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hT p hp).ne_zero
  constructor
  · intro h p hp
    have h1 := Nat.primeFactors_mono h hF0 hp
    rw [F, Nat.primeFactors_prod hT] at h1
    exact (mem_filter.mp h1).2
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hsq, F]
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => mem_filter.mpr ⟨?_, h p hp⟩
    exact prime_mem_of_dvd hS (Nat.prime_of_mem_primeFactors hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans hd)

/-- `multSum d` counts the `n ∈ (Y1, Y2]` forbidden at every prime of `d` (for `d ∣ ∏ S`). -/
theorem multSum_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) {d : ℕ} (hd : d ∣ ∏ p ∈ S, p) :
    (residueSieve S hS Ω hpos hlt Y1 Y2 D hD).multSum d =
      (((Ioc Y1 Y2).filter (fun n => ∀ p ∈ d.primeFactors, ((n : ℕ) : ZMod p) ∈ Ω p)).card : ℝ) := by
  show (∑ m ∈ (Ioc Y1 Y2).image (F S Ω),
      if d ∣ m then (((Ioc Y1 Y2).filter (fun n => F S Ω n = m)).card : ℝ) else 0) = _
  rw [fibre_sum S Ω Y1 Y2 (fun m => d ∣ m)]
  congr 2
  ext n
  simp only [mem_filter]
  rw [dvd_F_iff S hS Ω hd n]

/-- `siftedSum` is the number of `n ∈ (Y1, Y2]` in no forbidden class. -/
theorem siftedSum_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    (residueSieve S hS Ω hpos hlt Y1 Y2 D hD).siftedSum =
      (((Ioc Y1 Y2).filter (fun n => ∀ p ∈ S, ((n : ℕ) : ZMod p) ∉ Ω p)).card : ℝ) := by
  show (∑ m ∈ (Ioc Y1 Y2).image (F S Ω),
      if Nat.Coprime (∏ p ∈ S, p) m then
        (((Ioc Y1 Y2).filter (fun n => F S Ω n = m)).card : ℝ) else 0) = _
  rw [fibre_sum S Ω Y1 Y2 (fun m => Nat.Coprime (∏ p ∈ S, p) m)]
  congr 2
  ext n
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hco p hp hpn
    have hpF : p ∣ F S Ω n := dvd_prod_of_mem _ (mem_filter.mpr ⟨hp, hpn⟩)
    have h1 : p ∣ Nat.gcd (∏ q ∈ S, q) (F S Ω n) := Nat.dvd_gcd (dvd_prod_of_mem _ hp) hpF
    rw [hco.gcd_eq_one] at h1
    exact (hS p hp).one_lt.ne' (Nat.dvd_one.mp h1)
  · intro h
    have : S.filter (fun p => ((n : ℕ) : ZMod p) ∈ Ω p) = ∅ :=
      filter_eq_empty_iff.mpr fun p hp => h p hp
    rw [F, this, prod_empty]
    exact Nat.coprime_one_right _

/-- The remainder bound: `|rem d| ≤ ∏_{p ∣ d} |Ω p|` for `d ∣ ∏ S`. -/
theorem abs_rem_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) {d : ℕ} (hd : d ∣ ∏ p ∈ S, p) :
    |(residueSieve S hS Ω hpos hlt Y1 Y2 D hD).rem d| ≤ ∏ p ∈ d.primeFactors, ((Ω p).card : ℝ) := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (product_squarefree S hS)
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hT : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  -- the count is a residue-set count modulo d
  have hcount : ((Ioc Y1 Y2).filter (fun n => ∀ p ∈ d.primeFactors, ((n : ℕ) : ZMod p) ∈ Ω p)) =
      (Ioc Y1 Y2).filter (fun n => n % d ∈ crtSet d.primeFactors Ω) := by
    ext n
    simp only [mem_filter, crtSet, mem_range, hdprod]
    refine and_congr_right fun _ => ?_
    have hm : ∀ p ∈ d.primeFactors, (((n % d : ℕ) : ZMod p)) = ((n : ℕ) : ZMod p) := by
      intro p hp
      rw [ZMod.natCast_eq_natCast_iff]
      exact (Nat.mod_modEq n d).of_dvd (Nat.dvd_of_mem_primeFactors hp)
    constructor
    · intro h
      exact ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hd0), fun p hp => (hm p hp).symm ▸ h p hp⟩
    · rintro ⟨-, h⟩ p hp
      exact hm p hp ▸ h p hp
  have hcard := crtSet_card d.primeFactors hT Ω
  have hsub : crtSet d.primeFactors Ω ⊆ range d := by
    intro r hr; rw [crtSet, hdprod] at hr; exact (mem_filter.mp hr).1
  have hdR : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by rw [← Nat.cast_prod, hdprod]
  have hnu : (residueSieve S hS Ω hpos hlt Y1 Y2 D hD).nu d =
      ((crtSet d.primeFactors Ω).card : ℝ) / d := by
    show nuFun Ω d = _
    rw [nuFun, ArithmeticFunction.prodPrimeFactors_apply hd0, prod_div_distrib, hcard, ← hdR]
    push_cast
    rfl
  have herr := set_error Y1 Y2 d (Nat.pos_of_ne_zero hd0) (crtSet d.primeFactors Ω) hsub
  rw [Sieve.rem, multSum_eq S hS Ω hpos hlt Y1 Y2 D hD hd, hcount, hnu]
  show |_ - _ / _ * ((Y2 - Y1 : ℕ) : ℝ)| ≤ _
  rw [div_mul_eq_mul_div, mul_div_assoc]
  calc _ ≤ ((crtSet d.primeFactors Ω).card : ℝ) := herr
    _ = _ := by rw [hcard]; push_cast; rfl

/-- With at most two classes at each prime: `|rem d| ≤ 2 ^ ω d`. -/
theorem abs_rem_le_two_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) (h2 : ∀ p ∈ S, (Ω p).card ≤ 2) {d : ℕ} (hd : d ∣ ∏ p ∈ S, p) :
    |(residueSieve S hS Ω hpos hlt Y1 Y2 D hD).rem d| ≤ (2 : ℝ) ^ ω d := by
  refine (abs_rem_le S hS Ω hpos hlt Y1 Y2 D hD hd).trans ?_
  have hω : ω d = d.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
  rw [hω, ← prod_const]
  gcongr with p hp
  have hpS : p ∈ S := prime_mem_of_dvd hS (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  exact_mod_cast h2 p hpS

end JointResidue1145
