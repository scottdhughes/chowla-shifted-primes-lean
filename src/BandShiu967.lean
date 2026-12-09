import CofPlan
import MertensFirstDefs

/-!
# BandShiu967: `CofPlan.PrimeBounds → MertensV3.First → CofPlan.BandShiu`

Route of n94 (Lemmas 1-10), with two simplifications:
* the band reciprocal sum `∑_{p ∈ P_i} 1/(p-1) ≤ 2 (c + C_F)` comes from the upper half of
 `MertensV3.First` (`∑_{p ≤ y} log p / p ≤ log y + C_F`): `1/(p-1) ≤ 2/p ≤ (2/w) log p / p` on the band;
* `1/φ(∏ p_i) ≤ ∏ 1/(p_i - 1)` comes from super-multiplicativity of the totient, so no band
 disjointness is needed.
The exponent sum of Shiu's bound is controlled by `CofPlan.PrimeBounds` (a) at `y = 2Y`.
-/

noncomputable section

open Finset Dirty EngineEnd

namespace CofBandShiu967

/-- `∏ φ(f i) ≤ φ(∏ f i)`. -/
theorem totient_prod_ge {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i).totient ≤ (∏ i ∈ s, f i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj]
    exact le_trans (Nat.mul_le_mul_left _ ih) (Nat.totient_super_multiplicative _ _)

/-- The sum over tuples of a product is the product of the band sums. -/
theorem tup_sum_prod (X : Data) (g : ℕ → ℝ) :
    ∑ a : Tup X, ∏ i, g (a i).1 = ∏ i : Fin X.K, ∑ p ∈ P X i, g p := by
  have h : ∀ i : Fin X.K, ∑ p ∈ P X i, g p = ∑ j : {p // p ∈ P X i}, g j.1 :=
    fun i => (Finset.sum_coe_sort (P X i) g).symm
  simp_rw [h]
  exact (Fintype.prod_sum (fun i (j : {p // p ∈ P X i}) => g j.1)).symm

/-- Coordinates of a tuple are primes. -/
theorem coord_prime (X : Data) (a : Tup X) (i : Fin X.K) : ((a i).1).Prime :=
  (Finset.mem_filter.mp (a i).2).2

/-- `1/φ(aval a) ≤ ∏ 1/(a_i - 1)`. -/
theorem inv_totient_le (X : Data) (a : Tup X) :
    (1 : ℝ) / ((aval a).totient : ℝ) ≤ ∏ i, (1 : ℝ) / (((a i).1 : ℝ) - 1) := by
  have hprime : ∀ i, ((a i).1).Prime := coord_prime X a
  have hpos : ∀ i, (0 : ℝ) < ((a i).1 : ℝ) - 1 := by
    intro i
    have h2 : (2 : ℝ) ≤ ((a i).1 : ℝ) := by exact_mod_cast (hprime i).two_le
    linarith
  have h1 : ∏ i, ((a i).1).totient ≤ (aval a).totient := by
    unfold aval
    exact totient_prod_ge Finset.univ (fun i => (a i).1)
  have h2 : (∏ i, (((a i).1 : ℝ) - 1)) = ((∏ i, ((a i).1).totient : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.totient_prime (hprime i), Nat.cast_sub (hprime i).one_le, Nat.cast_one]
  have hle : (∏ i, (((a i).1 : ℝ) - 1)) ≤ ((aval a).totient : ℝ) := by
    rw [h2]
    exact_mod_cast h1
  have hprodpos : (0 : ℝ) < ∏ i, (((a i).1 : ℝ) - 1) := Finset.prod_pos fun i _ => hpos i
  rw [show (∏ i, (1 : ℝ) / (((a i).1 : ℝ) - 1)) = 1 / ∏ i, (((a i).1 : ℝ) - 1) by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]]
  exact one_div_le_one_div_of_le hprodpos hle

/-- Membership in a band under the first band hypothesis. -/
theorem coord_facts (X : Data) (c : ℝ) (i : Fin X.K)
    (hband : X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) (p : ℕ) (hp : p ∈ P X i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ p ≤ ⌊Real.exp (c * X.w i)⌋₊ ∧
      (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp' := Finset.mem_filter.mp hp
  have h2 := hp'.1
  rw [hband, Finset.mem_filter, Finset.mem_range] at h2
  have hle : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := Nat.lt_succ_iff.mp h2.1
  exact ⟨hp'.2, h2.2.2, hle, (Nat.le_floor_iff (Real.exp_pos _).le).mp hle⟩

/-- One band: `∑_{p ∈ P_i} 1/(p-1) ≤ 2 (c + C_F)` when `w_i ≥ 1`, from the upper half of Mertens' first
theorem. -/
theorem band_sum_le (X : Data) (c CF : ℝ) (hc : 2 ≤ c) (hCF0 : 0 ≤ CF)
    (hCF : ∀ x : ℝ, 2 ≤ x → |MertensV3.primeLogSum x - Real.log x| ≤ CF)
    (i : Fin X.K)
    (hband : X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hw : 1 ≤ X.w i) :
    ∑ p ∈ P X i, (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 * (c + CF) := by
  have hwpos : 0 < X.w i := by linarith
  have hterm : ∀ p ∈ P X i, (1 : ℝ) / ((p : ℝ) - 1) ≤ (2 / X.w i) * (Real.log p / p) := by
    intro p hp
    obtain ⟨hpr, hlt, _, _⟩ := coord_facts X c i hband p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hlog : X.w i < Real.log p := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      exact hlt
    have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / p := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h2 : (2 : ℝ) / p ≤ (2 / X.w i) * (Real.log p / p) := by
      rw [show (2 / X.w i) * (Real.log p / p) = (2 / p) * (Real.log p / X.w i) by ring]
      have h3 : 1 ≤ Real.log p / X.w i := by
        rw [le_div_iff₀ hwpos]
        linarith
      have h2p : 0 ≤ 2 / (p : ℝ) := by positivity
      calc (2 : ℝ) / p = (2 / p) * 1 := by ring
        _ ≤ (2 / p) * (Real.log p / X.w i) := mul_le_mul_of_nonneg_left h3 h2p
    linarith
  have hsub : P X i ⊆ Nat.primesLE ⌊Real.exp (c * X.w i)⌋₊ := by
    intro p hp
    obtain ⟨hpr, _, hle, _⟩ := coord_facts X c i hband p hp
    rw [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpr.one_le, hle⟩, hpr⟩
  have hnonneg : ∀ p ∈ Nat.primesLE ⌊Real.exp (c * X.w i)⌋₊, p ∉ P X i →
      0 ≤ Real.log (p : ℝ) / (p : ℝ) := by
    intro p _ _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hcw : 2 ≤ Real.exp (c * X.w i) := by
    have h4 : (2 : ℝ) ≤ c * X.w i := by nlinarith
    have := Real.add_one_le_exp (c * X.w i)
    linarith
  have hF := hCF (Real.exp (c * X.w i)) hcw
  rw [Real.log_exp] at hF
  have hPLS : MertensV3.primeLogSum (Real.exp (c * X.w i)) ≤ c * X.w i + CF := by
    have := (abs_le.mp hF).2
    linarith
  have h2w : 0 ≤ 2 / X.w i := by positivity
  calc ∑ p ∈ P X i, (1 : ℝ) / ((p : ℝ) - 1)
      ≤ ∑ p ∈ P X i, (2 / X.w i) * (Real.log p / p) := Finset.sum_le_sum hterm
    _ = (2 / X.w i) * ∑ p ∈ P X i, Real.log p / p := by rw [Finset.mul_sum]
    _ ≤ (2 / X.w i) * ∑ p ∈ Nat.primesLE ⌊Real.exp (c * X.w i)⌋₊, Real.log p / p := by
        apply mul_le_mul_of_nonneg_left _ h2w
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = (2 / X.w i) * MertensV3.primeLogSum (Real.exp (c * X.w i)) := rfl
    _ ≤ (2 / X.w i) * (c * X.w i + CF) := mul_le_mul_of_nonneg_left hPLS h2w
    _ ≤ 2 * (c + CF) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hwpos]
        have := mul_le_mul_of_nonneg_left hw hCF0
        nlinarith

/-- The reduced residue class of `q ∣ b n + ν` when `b` is a unit mod `q`. -/
theorem dvd_iff_modEq_of_coprime (b q ν : ℤ) (hb : IsCoprime b q) :
    ∃ r : ℤ, (IsCoprime ν q → IsCoprime r q) ∧ ∀ n : ℤ, (q ∣ b * n + ν ↔ n ≡ r [ZMOD q]) := by
  obtain ⟨u, v, huv⟩ := hb
  refine ⟨-ν * u, fun hν => ?_, fun n => ?_⟩
  · have hu : IsCoprime u q := ⟨b, v, by linear_combination huv⟩
    exact IsCoprime.mul_left hν.neg_left hu
  · rw [Int.modEq_iff_dvd]
    constructor
    · intro h
      have e : -ν * u - n = -(u * (b * n + ν)) - v * q * n := by linear_combination n * huv
      rw [e]
      exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right h u)) ⟨v * n, by ring⟩
    · intro h
      have e : b * n + ν = -(b * (-ν * u - n)) + ν * v * q := by linear_combination (-ν) * huv
      rw [e]
      exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right h b)) ⟨ν * v, by ring⟩

/-- Lemma 1 of n94: expand `W_X` and exchange the sums. -/
theorem sum_WX_eq (X : Data) (I : Finset ℕ) (f : ℕ → ℝ) (b : ℕ) (ν : ℤ) :
    ∑ n ∈ I, f n * CofPlan.WX X ((b : ℤ) * (n : ℤ) + ν) =
      ∑ a : Tup X, ∑ n ∈ I.filter (fun n : ℕ => ((aval a : ℕ) : ℤ) ∣ (b : ℤ) * (n : ℤ) + ν), f n := by
  classical
  unfold CofPlan.WX
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp


/-- The assembly at one `x`: Shiu at `(Y, H, q_a, r_a)` for every tuple `a`, summed over the tuples. -/
theorem core (X : Data) (b : ℕ) (ν : ℤ) (CS X0 Y H Lx E R : ℝ) (K0 : ℕ)
    (hS : ∀ X H : ℝ, X0 ≤ X → X ^ (1 / 2 : ℝ) ≤ H → H ≤ X →
      ∀ (q : ℕ) (a : ℤ), 1 ≤ q → (q : ℝ) ≤ H ^ (1 / 2 : ℝ) → IsCoprime a (q : ℤ) →
        ∑ n ∈ (Ioc ⌊X⌋₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
            ((n.divisors.card : ℝ)) ^ 3 ≤
          CS * (H / ((q.totient : ℝ) * Real.log X)) *
            Real.exp (∑ p ∈ (Icc 1 ⌊2 * X⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ q), (8 : ℝ) / p))
    (hY0 : X0 ≤ Y) (hYH : Y ^ (1 / 2 : ℝ) ≤ H) (hHY : H ≤ Y) (hH0 : 0 ≤ H)
    (hq : ∀ a : Tup X, (aval a : ℝ) ≤ H ^ (1 / 2 : ℝ) ∧ IsCoprime (b : ℤ) ((aval a : ℕ) : ℤ) ∧
      IsCoprime ν ((aval a : ℕ) : ℤ))
    (hE0 : 0 ≤ E)
    (hE : ∀ q : ℕ, Real.exp (∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ q), (8 : ℝ) / p) ≤ E)
    (hLx : 0 < Lx) (hLY : Lx ≤ Real.log Y)
    (hband : ∀ i : Fin X.K, ∑ p ∈ P X i, (1 : ℝ) / ((p : ℝ) - 1) ≤ R)
    (hXK : X.K = K0) :
    ∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y + H⌋₊, ((n.divisors.card : ℝ)) ^ 3 * CofPlan.WX X ((b : ℤ) * (n : ℤ) + ν) ≤
      max CS 0 * (H / Lx) * E * R ^ K0 := by
  have hCSp0 : 0 ≤ max CS 0 := le_max_right _ _
  have hCS : CS ≤ max CS 0 := le_max_left _ _
  have hK0 : 0 ≤ max CS 0 * (H / Lx) * E :=
    mul_nonneg (mul_nonneg hCSp0 (div_nonneg hH0 hLx.le)) hE0
  have hexp := sum_WX_eq X (Ioc ⌊Y⌋₊ ⌊Y + H⌋₊) (fun n => ((n.divisors.card : ℝ)) ^ 3) b ν
  rw [hexp]
  have hper : ∀ a : Tup X,
      ∑ n ∈ (Ioc ⌊Y⌋₊ ⌊Y + H⌋₊).filter (fun n : ℕ => ((aval a : ℕ) : ℤ) ∣ (b : ℤ) * (n : ℤ) + ν),
          ((n.divisors.card : ℝ)) ^ 3 ≤
        (max CS 0 * (H / Lx) * E) * ((1 : ℝ) / ((aval a).totient : ℝ)) := by
    intro a
    obtain ⟨hqH, hqb, hqν⟩ := hq a
    have hq0 : 0 < aval a := by
      unfold aval
      exact Finset.prod_pos fun i _ => (coord_prime X a i).pos
    obtain ⟨r, hrcop, hiff⟩ := dvd_iff_modEq_of_coprime (b : ℤ) ((aval a : ℕ) : ℤ) ν hqb
    have hfilt : (Ioc ⌊Y⌋₊ ⌊Y + H⌋₊).filter
          (fun n : ℕ => ((aval a : ℕ) : ℤ) ∣ (b : ℤ) * (n : ℤ) + ν) =
        (Ioc ⌊Y⌋₊ ⌊Y + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD ((aval a : ℕ) : ℤ)]) :=
      Finset.filter_congr fun n _ => hiff n
    rw [hfilt]
    have hSa := hS Y H hY0 hYH hHY (aval a) r hq0 hqH (hrcop hqν)
    have hphi : (0 : ℝ) < ((aval a).totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq0
    have hlogY : 0 < Real.log Y := lt_of_lt_of_le hLx hLY
    have hA : H / (((aval a).totient : ℝ) * Real.log Y) ≤ H / (((aval a).totient : ℝ) * Lx) :=
      div_le_div_of_nonneg_left hH0 (mul_pos hphi hLx) (mul_le_mul_of_nonneg_left hLY hphi.le)
    have hA0 : 0 ≤ H / (((aval a).totient : ℝ) * Real.log Y) :=
      div_nonneg hH0 (mul_pos hphi hlogY).le
    have hB0 : 0 ≤ max CS 0 * (H / (((aval a).totient : ℝ) * Lx)) :=
      mul_nonneg hCSp0 (div_nonneg hH0 (mul_pos hphi hLx).le)
    have hEx := hE (aval a)
    have hEx0 : 0 ≤ Real.exp (∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ aval a),
        (8 : ℝ) / p) := (Real.exp_pos _).le
    calc _ ≤ CS * (H / (((aval a).totient : ℝ) * Real.log Y)) *
            Real.exp (∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ aval a),
              (8 : ℝ) / p) := hSa
      _ ≤ max CS 0 * (H / (((aval a).totient : ℝ) * Real.log Y)) *
            Real.exp (∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ aval a),
              (8 : ℝ) / p) := by
          apply mul_le_mul_of_nonneg_right _ hEx0
          exact mul_le_mul_of_nonneg_right hCS hA0
      _ ≤ max CS 0 * (H / (((aval a).totient : ℝ) * Lx)) * E := by
          apply mul_le_mul _ hEx hEx0 hB0
          exact mul_le_mul_of_nonneg_left hA hCSp0
      _ = (max CS 0 * (H / Lx) * E) * ((1 : ℝ) / ((aval a).totient : ℝ)) := by
          field_simp
  have ht := tup_sum_prod X (fun p => (1 : ℝ) / ((p : ℝ) - 1))
  calc _ ≤ ∑ a : Tup X, (max CS 0 * (H / Lx) * E) * ((1 : ℝ) / ((aval a).totient : ℝ)) :=
        Finset.sum_le_sum fun a _ => hper a
    _ = (max CS 0 * (H / Lx) * E) * ∑ a : Tup X, (1 : ℝ) / ((aval a).totient : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (max CS 0 * (H / Lx) * E) * ∑ a : Tup X, ∏ i, (1 : ℝ) / (((a i).1 : ℝ) - 1) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        exact Finset.sum_le_sum fun a _ => inv_totient_le X a
    _ = (max CS 0 * (H / Lx) * E) * ∏ i : Fin X.K, ∑ p ∈ P X i, (1 : ℝ) / ((p : ℝ) - 1) := by
        rw [ht]
    _ ≤ (max CS 0 * (H / Lx) * E) * ∏ _i : Fin X.K, R := by
        apply mul_le_mul_of_nonneg_left _ hK0
        apply Finset.prod_le_prod₀
        · intro i _
          apply Finset.sum_nonneg
          intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        · intro i _
          exact hband i
    _ = max CS 0 * (H / Lx) * E * R ^ K0 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hXK]

/-- `CofPlan.PrimeBounds → MertensV3.First → CofPlan.BandShiu`. -/
theorem bandShiu (hPB : CofPlan.PrimeBounds) (hF : MertensV3.First) : CofPlan.BandShiu := by
  intro hShiu c θ cY K0 b hc hθ0 hθ1 hcY hb Cflat hCflat ν hν
  obtain ⟨CS, X0, hS⟩ := hShiu
  obtain ⟨D, hD⟩ := hPB.1
  obtain ⟨_, CF, hCF0, hCF⟩ := hF
  obtain ⟨B, hbB, hνB⟩ : ∃ B : ℝ, (b : ℝ) ≤ B ∧ ((ν.natAbs : ℕ) : ℝ) ≤ B :=
    ⟨max (b : ℝ) ((ν.natAbs : ℕ) : ℝ), le_max_left _ _, le_max_right _ _⟩
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) hbB
  obtain ⟨W, hW1, hWB⟩ : ∃ W : ℝ, 1 ≤ W ∧ Real.log (B + 1) ≤ W :=
    ⟨max 1 (Real.log (B + 1)), le_max_left _ _, le_max_right _ _⟩
  have hθ' : 0 < 1 - θ := by linarith
  have hA : 0 < 4 * ((K0 : ℝ) + 1) := by positivity
  refine ⟨256 * max CS 0 * Real.exp (8 * D) * (2 * (c + CF)) ^ K0,
    max (max (max X0 3) (max (cY ^ 2) (2 * cY)))
      (max (Real.exp (Real.exp (W / Cflat))) (Real.exp ((4 * ((K0 : ℝ) + 1)) ^ (1 / (1 - θ))))), ?_⟩
  intro x hx X hXK hBand Y H hxY hYc hHx hHY
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxX0, hx3⟩, hxcY2, hx2cY⟩, hxT1, hxT2⟩ := hx
  obtain ⟨hB1, -, hB3, hB4⟩ := hBand
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  -- `L = log x` is large
  have hWC : 0 < W / Cflat := div_pos (by linarith) hCflat
  have hL1 : Real.exp (W / Cflat) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxT1
  have hLgt1 : 1 < Real.log x := by
    have := Real.add_one_le_exp (W / Cflat)
    linarith
  have hL0 : 0 < Real.log x := by linarith
  have hlogL : W / Cflat ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hL0).mpr hL1
  have hCW : W ≤ Cflat * Real.log (Real.log x) := by
    rw [div_le_iff₀ hCflat] at hlogL
    linarith
  have hwW : ∀ i, W ≤ X.w i := fun i => le_trans hCW (hB3 i)
  have hw1 : ∀ i, 1 ≤ X.w i := fun i => le_trans hW1 (hwW i)
  have hexpw : ∀ i, B + 1 ≤ Real.exp (X.w i) := by
    intro i
    calc B + 1 = Real.exp (Real.log (B + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr (le_trans hWB (hwW i))
  -- `K0 L^θ ≤ L/4`
  have hL2 : (4 * ((K0 : ℝ) + 1)) ^ (1 / (1 - θ)) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr hxT2
  have hL3 : 4 * ((K0 : ℝ) + 1) ≤ Real.log x ^ (1 - θ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hA.le _) hL2 hθ'.le
    rwa [← Real.rpow_mul hA.le, one_div, inv_mul_cancel₀ hθ'.ne', Real.rpow_one] at h
  have hLθ : Real.log x ^ θ = Real.log x / Real.log x ^ (1 - θ) := by
    have h := Real.rpow_sub hL0 1 (1 - θ)
    rw [sub_sub_cancel, Real.rpow_one] at h
    exact h
  have hK0L : (K0 : ℝ) * Real.log x ^ θ ≤ Real.log x / 4 := by
    rw [hLθ]
    have hLp : 0 < Real.log x ^ (1 - θ) := Real.rpow_pos_of_pos hL0 _
    rw [mul_div_assoc', div_le_div_iff₀ hLp (by norm_num : (0 : ℝ) < 4)]
    have := mul_le_mul_of_nonneg_left hL3 hL0.le
    nlinarith
  -- the tuple coordinates
  have hcoord : ∀ (a : Tup X) (i : Fin X.K), ((a i).1).Prime ∧ B + 1 < ((a i).1 : ℝ) ∧
      ((a i).1 : ℝ) ≤ Real.exp (Real.log x ^ θ) := by
    intro a i
    obtain ⟨hpr, hlt, _, hle⟩ := coord_facts X c i (hB1 i) (a i).1 (a i).2
    exact ⟨hpr, lt_of_le_of_lt (hexpw i) hlt, le_trans hle (Real.exp_le_exp.mpr (hB4 i))⟩
  have hqx : ∀ a : Tup X, (aval a : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    intro a
    have h1 : (aval a : ℝ) = ∏ i, ((a i).1 : ℝ) := by
      unfold aval
      push_cast
      rfl
    have h2 : ∏ i, ((a i).1 : ℝ) ≤ ∏ _i : Fin X.K, Real.exp (Real.log x ^ θ) :=
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hcoord a i).2.2)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    have h3 : Real.exp (Real.log x ^ θ) ^ X.K = Real.exp ((K0 : ℝ) * Real.log x ^ θ) := by
      rw [hXK, Real.exp_nat_mul]
    rw [h1, Real.rpow_def_of_pos hx0]
    calc _ ≤ _ := h2
      _ = Real.exp ((K0 : ℝ) * Real.log x ^ θ) := h3
      _ ≤ Real.exp (Real.log x * (1 / 4)) := Real.exp_le_exp.mpr (by linarith)
  -- the interval and modulus ranges of Shiu
  have hH0 : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hHx
  have hxH : x ^ (1 / 4 : ℝ) ≤ H ^ (1 / 2 : ℝ) := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ H :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) hHx
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul hx0.le, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h2
  have hYH : Y ^ (1 / 2 : ℝ) ≤ H := by
    have hcYx : cY ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc cY = Real.sqrt (cY ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hxcY2
    have hY32 : Y ≤ x ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
      calc Y ≤ cY * x := hYc
        _ ≤ x ^ (1 / 2 : ℝ) * x := mul_le_mul_of_nonneg_right hcYx hx0.le
    have h2 := Real.rpow_le_rpow (by linarith) hY32 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hx0.le, show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num] at h2
    exact le_trans h2 hHx
  -- reduced classes: every tuple prime exceeds `b` and `|ν|`
  have hq : ∀ a : Tup X, (aval a : ℝ) ≤ H ^ (1 / 2 : ℝ) ∧ IsCoprime (b : ℤ) ((aval a : ℕ) : ℤ) ∧
      IsCoprime ν ((aval a : ℕ) : ℤ) := by
    intro a
    refine ⟨le_trans (hqx a) hxH, ?_, ?_⟩
    · have hcop : Nat.Coprime (aval a) b := by
        unfold aval
        refine Nat.Coprime.prod_left fun i _ => ?_
        obtain ⟨hpr, hlt, _⟩ := hcoord a i
        refine (Nat.Prime.coprime_iff_not_dvd hpr).mpr (Nat.not_dvd_of_pos_of_lt (by omega) ?_)
        have : (b : ℝ) < ((a i).1 : ℝ) := by linarith
        exact_mod_cast this
      exact Nat.isCoprime_iff_coprime.mpr hcop.symm
    · have hcop : Nat.Coprime (aval a) ν.natAbs := by
        unfold aval
        refine Nat.Coprime.prod_left fun i _ => ?_
        obtain ⟨hpr, hlt, _⟩ := hcoord a i
        refine (Nat.Prime.coprime_iff_not_dvd hpr).mpr
          (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hν) ?_)
        have : ((ν.natAbs : ℕ) : ℝ) < ((a i).1 : ℝ) := by linarith
        exact_mod_cast this
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact hcop.symm
  -- the exponent `∑_{p ≤ 2Y, p ∤ q} 8/p`
  have h2Y : 3 ≤ 2 * Y := by linarith
  have hlog2Y : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hlog2Yle : Real.log (2 * Y) ≤ 2 * Real.log x := by
    have h1 : 2 * Y ≤ x ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hx2cY hx0.le]
    calc Real.log (2 * Y) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) h1
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have hE : ∀ q : ℕ, Real.exp (∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ q),
      (8 : ℝ) / p) ≤ Real.exp (8 * D) * (2 * Real.log x) ^ 8 := by
    intro q
    have hsub : (Icc 1 ⌊2 * Y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ q) ⊆
        (Icc 1 ⌊2 * Y⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    have h1 : ∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ q), (8 : ℝ) / p ≤
        ∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter Nat.Prime, (8 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    have h2 : ∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter Nat.Prime, (8 : ℝ) / p =
        8 * ∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have h3 := hD (2 * Y) h2Y
    have h4 : Real.exp (8 * Real.log (Real.log (2 * Y))) = Real.log (2 * Y) ^ 8 := by
      rw [show (8 : ℝ) * Real.log (Real.log (2 * Y)) = ((8 : ℕ) : ℝ) * Real.log (Real.log (2 * Y)) by
        norm_num, Real.exp_nat_mul, Real.exp_log hlog2Y]
    have h5 : Real.log (2 * Y) ^ 8 ≤ (2 * Real.log x) ^ 8 := pow_le_pow_left₀ hlog2Y.le hlog2Yle 8
    calc Real.exp (∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ q), (8 : ℝ) / p)
        ≤ Real.exp (8 * D + 8 * Real.log (Real.log (2 * Y))) := by
          apply Real.exp_le_exp.mpr
          linarith
      _ = Real.exp (8 * D) * Real.log (2 * Y) ^ 8 := by rw [Real.exp_add, h4]
      _ ≤ Real.exp (8 * D) * (2 * Real.log x) ^ 8 :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
  -- the band sums and the assembly
  have hband : ∀ i : Fin X.K, ∑ p ∈ P X i, (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 * (c + CF) :=
    fun i => band_sum_le X c CF hc hCF0 hCF i (hB1 i) (hw1 i)
  have hLY : Real.log x ≤ Real.log Y := Real.log_le_log hx0 hxY
  have hE0 : 0 ≤ Real.exp (8 * D) * (2 * Real.log x) ^ 8 := by positivity
  have hmain := core X b ν CS X0 Y H (Real.log x) (Real.exp (8 * D) * (2 * Real.log x) ^ 8)
    (2 * (c + CF)) K0 hS (le_trans hxX0 hxY) hYH hHY hH0.le hq hE0 hE hL0 hLY hband hXK
  refine le_trans hmain (le_of_eq ?_)
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

end CofBandShiu967
