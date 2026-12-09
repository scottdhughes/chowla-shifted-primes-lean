import Par2Defs

/-!
# Parity2, required intermediate (iv), prework. NO hypothesis.

Imports the frozen `Par2Defs` only (sha256 081716fd...). Fresh namespace `Par2Iv1566`.

The objects `shiftNat`, `PP`, `R`, `Sq`, `NSq` are, character for character, the text of the plan draft
`Par2Plan.lean` (n14, sha256 76046bc4...); `cntPP ε` and `cntSqPP` are the counts `Par2.cnt ε`, `Par2.cntSq` taken
over `PP` instead of over all primes `p ≤ ⌊x⌋₊` with `p + ν > 0`.
* `shiftNat ν p = ((p : ℤ) + ν).toNat` (verbatim the argument of `Rough` and `μ` inside `Par2.cnt`).
* `PP ν x` = the primes `p` with `|ν| < p ≤ ⌊x⌋₊` (filter of `Icc 1 ⌊x⌋₊`, the base set of `Par2.cnt`).

Results (all for EVERY `ν : ℤ`, `Z x : ℝ`, and `ε : ℤ` where it occurs):
* (a) `sum_eq` : `∑_{p ∈ (Icc 1 ⌊x⌋₊).filter Prime} atInt (muRough Z) (p + ν) = cnt 1 - cnt (-1)` (in `ℝ`).
* (b) `cntSq_eq` : `cntSq = cnt 1 + cnt (-1)` (in `ℕ`).
* (c) `cnt_compare` : `cntPP ε ≤ cnt ε ≤ cntPP ε + |ν|`;
 `cntSq_compare` : `cntSqPP ≤ cntSq ≤ cntSqPP + |ν|`;
 `Sq_compare` : `Sq ≤ cntSq ≤ Sq + |ν|` (with `Sq_eq_cntSqPP : Sq = cntSqPP`, squarefree ↔ `μ ≠ 0`);
 `PP_compare` : `#PP ≤ π(⌊x⌋₊) ≤ #PP + |ν|`;
 the inclusions themselves: `cntPP_subset`, `PP_subset_primes`.
* squarefree rough = rough minus non-squarefree rough: `R_eq : R = Sq + NSq` (in `ℕ`), `Sq_eq_sub` (in `ℝ`);
 over `PP` also `cntSqPP_eq : cntSqPP = cntPP 1 + cntPP (-1)`.
* `ident : Ident`, where `Ident` is verbatim the statement (iv) of the plan draft; `identExt : IdentExt` bundles the rest.

Edges (why each is true exactly as written): `p + ν = 0` (or `< 0`) gives `0` in the sum (`atInt`) and is not counted
(`0 < p + ν` in `cnt`); `p + ν = 1` is rough for every real `Z` (`primeFactors 1 = ∅`) and `μ 1 = 1`: `+1` in the sum and
in `cnt 1`; for `Z < 2` (negative `Z` included) every `n` is rough; `⌊x⌋₊ = 0` (`x < 1`) makes every count `0`; `ν = 0`
makes `PP` = all primes `≤ ⌊x⌋₊` and the slack `|ν| = 0`.
-/

namespace Par2Iv1566

open Finset

/-! ## The objects (text of the plan draft) -/

/-- `p + ν` as a natural number (`0` when `p + ν ≤ 0`): the argument used in `Par2.cnt`. -/
def shiftNat (ν : ℤ) (p : ℕ) : ℕ := ((p : ℤ) + ν).toNat

/-- `PP`: the primes `p` with `|ν| < p ≤ ⌊x⌋₊`. -/
noncomputable def PP (ν : ℤ) (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ ν.natAbs < p

open Classical in
/-- The rough count `R(Z) = #{p ∈ PP : Rough Z (p + ν)}`. -/
noncomputable def R (ν : ℤ) (Z x : ℝ) : ℕ :=
  ((PP ν x).filter fun p : ℕ => Par2.Rough Z (shiftNat ν p)).card

open Classical in
/-- `#{p ∈ PP : Rough Z (p + ν), p + ν squarefree}`. -/
noncomputable def Sq (ν : ℤ) (Z x : ℝ) : ℕ :=
  ((PP ν x).filter fun p : ℕ => Par2.Rough Z (shiftNat ν p) ∧ Squarefree (shiftNat ν p)).card

open Classical in
/-- `#{p ∈ PP : Rough Z (p + ν), p + ν not squarefree}`. -/
noncomputable def NSq (ν : ℤ) (Z x : ℝ) : ℕ :=
  ((PP ν x).filter fun p : ℕ => Par2.Rough Z (shiftNat ν p) ∧ ¬ Squarefree (shiftNat ν p)).card

open Classical in
/-- `Par2.cnt ε` over `PP`: `#{p ∈ PP : Rough Z (p + ν), μ(p + ν) = ε}`. -/
noncomputable def cntPP (ε ν : ℤ) (Z x : ℝ) : ℕ :=
  ((PP ν x).filter fun p : ℕ => Par2.Rough Z (shiftNat ν p) ∧
    ArithmeticFunction.moebius (shiftNat ν p) = ε).card

open Classical in
/-- `Par2.cntSq` over `PP`: `#{p ∈ PP : Rough Z (p + ν), μ(p + ν) ≠ 0}`. -/
noncomputable def cntSqPP (ν : ℤ) (Z x : ℝ) : ℕ :=
  ((PP ν x).filter fun p : ℕ => Par2.Rough Z (shiftNat ν p) ∧
    ArithmeticFunction.moebius (shiftNat ν p) ≠ 0).card

/-! ## Basic facts -/

theorem mem_PP {ν : ℤ} {x : ℝ} {p : ℕ} :
    p ∈ PP ν x ↔ (1 ≤ p ∧ p ≤ ⌊x⌋₊) ∧ p.Prime ∧ ν.natAbs < p := by
  rw [PP, Finset.mem_filter, Finset.mem_Icc]

/-- For `p ∈ PP` there is no truncation: `p + ν ≥ 1`. -/
theorem pos_of_natAbs_lt {ν : ℤ} {p : ℕ} (h : ν.natAbs < p) : 0 < (p : ℤ) + ν := by
  have h' : (ν.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast h
  rcases Int.natAbs_eq ν with hν | hν <;> omega

theorem shiftNat_cast {ν : ℤ} {p : ℕ} (h : ν.natAbs < p) : ((shiftNat ν p : ℕ) : ℤ) = (p : ℤ) + ν := by
  have := pos_of_natAbs_lt h
  rw [shiftNat]; omega

/-- `μ` takes the values `-1`, `0`, `1` only. -/
theorem moebius_cases (n : ℕ) :
    ArithmeticFunction.moebius n = -1 ∨ ArithmeticFunction.moebius n = 0 ∨
      ArithmeticFunction.moebius n = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := n))
  omega

/-- `π(X)` as the number of primes in `Icc 1 X`. -/
theorem primeCounting_eq_card (X : ℕ) : Nat.primeCounting X = ((Icc 1 X).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨by omega, h3⟩

/-- The comparison device: if `B ⊆ A`, every element of `A` is `≥ 1`, and every `p ∈ A` with `|ν| < p` lies in `B`,
then `#B ≤ #A ≤ #B + |ν|` (the rest of `A` lies in `Icc 1 |ν|`). -/
theorem card_le_card_add_natAbs (ν : ℤ) (A B : Finset ℕ) (hBA : B ⊆ A)
    (hA : ∀ p ∈ A, 1 ≤ p ∧ (ν.natAbs < p → p ∈ B)) :
    B.card ≤ A.card ∧ A.card ≤ B.card + ν.natAbs := by
  refine ⟨Finset.card_le_card hBA, ?_⟩
  have hsub : A ⊆ B ∪ Icc 1 ν.natAbs := by
    intro p hp
    obtain ⟨h1, h2⟩ := hA p hp
    by_cases h : ν.natAbs < p
    · exact Finset.mem_union_left _ (h2 h)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨h1, not_lt.mp h⟩)
  calc A.card ≤ (B ∪ Icc 1 ν.natAbs).card := Finset.card_le_card hsub
    _ ≤ B.card + (Icc 1 ν.natAbs).card := Finset.card_union_le _ _
    _ = B.card + ν.natAbs := by rw [Nat.card_Icc]; omega

/-! ## (a) The sum of `MuRoughIn` is `cnt 1 - cnt (-1)` -/

theorem sum_eq (ν : ℤ) (Z x : ℝ) :
    (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Par2.atInt (Par2.muRough Z) ((p : ℤ) + ν)) =
      (Par2.cnt 1 ν Z x : ℝ) - (Par2.cnt (-1) ν Z x : ℝ) := by
  classical
  rw [Finset.sum_filter, Par2.cnt, Par2.cnt, Finset.card_filter, Finset.card_filter, Nat.cast_sum,
    Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> by_cases hpos : (0 : ℤ) < (p : ℤ) + ν <;>
    by_cases hr : Par2.Rough Z ((p : ℤ) + ν).toNat <;>
    rcases moebius_cases ((p : ℤ) + ν).toNat with hm | hm | hm <;>
    simp [Par2.atInt, Par2.muRough, hp, hpos, hr, hm]

/-! ## (b) `cntSq = cnt 1 + cnt (-1)` -/

theorem cntSq_eq (ν : ℤ) (Z x : ℝ) :
    Par2.cntSq ν Z x = Par2.cnt 1 ν Z x + Par2.cnt (-1) ν Z x := by
  classical
  rw [Par2.cntSq, Par2.cnt, Par2.cnt, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> by_cases hpos : (0 : ℤ) < (p : ℤ) + ν <;>
    by_cases hr : Par2.Rough Z ((p : ℤ) + ν).toNat <;>
    rcases moebius_cases ((p : ℤ) + ν).toNat with hm | hm | hm <;>
    simp [hp, hpos, hr, hm]

/-- The same split over `PP`. -/
theorem cntSqPP_eq (ν : ℤ) (Z x : ℝ) :
    cntSqPP ν Z x = cntPP 1 ν Z x + cntPP (-1) ν Z x := by
  classical
  rw [cntSqPP, cntPP, cntPP, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hr : Par2.Rough Z (shiftNat ν p) <;>
    rcases moebius_cases (shiftNat ν p) with hm | hm | hm <;>
    simp [hr, hm]

/-! ## (c) The comparison of step (0): counts of `Par2Defs` against the counts over `PP` -/

/-- Inclusion: every `p` counted by `cntPP ε` is counted by `Par2.cnt ε`. -/
theorem cntPP_subset (ε ν : ℤ) (Z x : ℝ) [DecidablePred fun p : ℕ => Par2.Rough Z (shiftNat ν p) ∧
      ArithmeticFunction.moebius (shiftNat ν p) = ε]
    [DecidablePred fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + ν ∧ Par2.Rough Z ((p : ℤ) + ν).toNat ∧
      ArithmeticFunction.moebius ((p : ℤ) + ν).toNat = ε] :
    (PP ν x).filter (fun p : ℕ => Par2.Rough Z (shiftNat ν p) ∧
        ArithmeticFunction.moebius (shiftNat ν p) = ε) ⊆
      (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + ν ∧ Par2.Rough Z ((p : ℤ) + ν).toNat ∧
        ArithmeticFunction.moebius ((p : ℤ) + ν).toNat = ε) := by
  intro p hp
  rw [Finset.mem_filter, mem_PP] at hp
  obtain ⟨⟨hIcc, hpr, hlt⟩, hr, hm⟩ := hp
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨hIcc, hpr, pos_of_natAbs_lt hlt, hr, hm⟩

/-- `cnt ε` over `PP` and over all primes `p ≤ ⌊x⌋₊` with `p + ν > 0` differ by at most `|ν|`. -/
theorem cnt_compare (ε ν : ℤ) (Z x : ℝ) :
    cntPP ε ν Z x ≤ Par2.cnt ε ν Z x ∧ Par2.cnt ε ν Z x ≤ cntPP ε ν Z x + ν.natAbs := by
  classical
  unfold cntPP Par2.cnt
  apply card_le_card_add_natAbs
  · intro p hp
    rw [Finset.mem_filter, mem_PP] at hp
    obtain ⟨⟨hIcc, hpr, hlt⟩, hr, hm⟩ := hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hIcc, hpr, pos_of_natAbs_lt hlt, hr, hm⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨h1, hX⟩, hpr, _, hr, hm⟩ := hp
    refine ⟨h1, fun hlt => ?_⟩
    rw [Finset.mem_filter, mem_PP]
    exact ⟨⟨⟨h1, hX⟩, hpr, hlt⟩, hr, hm⟩

/-- `cntSq` over `PP` and over all primes `p ≤ ⌊x⌋₊` with `p + ν > 0` differ by at most `|ν|`. -/
theorem cntSq_compare (ν : ℤ) (Z x : ℝ) :
    cntSqPP ν Z x ≤ Par2.cntSq ν Z x ∧ Par2.cntSq ν Z x ≤ cntSqPP ν Z x + ν.natAbs := by
  classical
  unfold cntSqPP Par2.cntSq
  apply card_le_card_add_natAbs
  · intro p hp
    rw [Finset.mem_filter, mem_PP] at hp
    obtain ⟨⟨hIcc, hpr, hlt⟩, hr, hm⟩ := hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hIcc, hpr, pos_of_natAbs_lt hlt, hr, hm⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨h1, hX⟩, hpr, _, hr, hm⟩ := hp
    refine ⟨h1, fun hlt => ?_⟩
    rw [Finset.mem_filter, mem_PP]
    exact ⟨⟨⟨h1, hX⟩, hpr, hlt⟩, hr, hm⟩

/-- Squarefree is `μ ≠ 0`: `Sq = cntSqPP`. -/
theorem Sq_eq_cntSqPP (ν : ℤ) (Z x : ℝ) : Sq ν Z x = cntSqPP ν Z x := by
  classical
  unfold Sq cntSqPP
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [ArithmeticFunction.moebius_ne_zero_iff_squarefree]

theorem Sq_compare (ν : ℤ) (Z x : ℝ) :
    Sq ν Z x ≤ Par2.cntSq ν Z x ∧ Par2.cntSq ν Z x ≤ Sq ν Z x + ν.natAbs := by
  rw [Sq_eq_cntSqPP]
  exact cntSq_compare ν Z x

/-- Inclusion: `PP` lies in the primes of `Icc 1 ⌊x⌋₊`. -/
theorem PP_subset_primes (ν : ℤ) (x : ℝ) : PP ν x ⊆ (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
  intro p hp
  rw [mem_PP] at hp
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨hp.1, hp.2.1⟩

theorem PP_compare (ν : ℤ) (x : ℝ) :
    (PP ν x).card ≤ Nat.primeCounting ⌊x⌋₊ ∧ Nat.primeCounting ⌊x⌋₊ ≤ (PP ν x).card + ν.natAbs := by
  rw [primeCounting_eq_card]
  apply card_le_card_add_natAbs
  · exact PP_subset_primes ν x
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.1.1, fun hlt => mem_PP.mpr ⟨hp.1, hp.2, hlt⟩⟩

/-! ## Squarefree rough = rough minus non-squarefree rough (over `PP`) -/

theorem R_eq (ν : ℤ) (Z x : ℝ) : R ν Z x = Sq ν Z x + NSq ν Z x := by
  classical
  rw [R, Sq, NSq, Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : Par2.Rough Z (shiftNat ν p) <;> by_cases h2 : Squarefree (shiftNat ν p) <;>
    simp [h1, h2]

theorem Sq_eq_sub (ν : ℤ) (Z x : ℝ) : (Sq ν Z x : ℝ) = (R ν Z x : ℝ) - (NSq ν Z x : ℝ) := by
  rw [R_eq]; push_cast; ring

/-! ## The bundles -/

/-- Verbatim the statement (iv) `Ident` of the plan draft (n14), for the objects above. -/
def Ident : Prop :=
  ∀ (ν : ℤ) (Z x : ℝ),
    (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Par2.atInt (Par2.muRough Z) ((p : ℤ) + ν)) =
        (Par2.cnt 1 ν Z x : ℝ) - (Par2.cnt (-1) ν Z x : ℝ) ∧
      Par2.cntSq ν Z x = Par2.cnt 1 ν Z x + Par2.cnt (-1) ν Z x ∧
      R ν Z x = Sq ν Z x + NSq ν Z x ∧
      Sq ν Z x ≤ Par2.cntSq ν Z x ∧ Par2.cntSq ν Z x ≤ Sq ν Z x + ν.natAbs ∧
      (PP ν x).card ≤ Nat.primeCounting ⌊x⌋₊ ∧ Nat.primeCounting ⌊x⌋₊ ≤ (PP ν x).card + ν.natAbs

theorem ident : Ident := fun ν Z x =>
  ⟨sum_eq ν Z x, cntSq_eq ν Z x, R_eq ν Z x, (Sq_compare ν Z x).1, (Sq_compare ν Z x).2,
    (PP_compare ν x).1, (PP_compare ν x).2⟩

/-- The rest: `cnt ε` and `cntSq` against their `PP` versions, the `μ ≠ 0` form of `Sq`, the split over `PP`, and
`Sq = R - NSq` in `ℝ`. -/
def IdentExt : Prop :=
  ∀ (ε ν : ℤ) (Z x : ℝ),
    cntPP ε ν Z x ≤ Par2.cnt ε ν Z x ∧ Par2.cnt ε ν Z x ≤ cntPP ε ν Z x + ν.natAbs ∧
      cntSqPP ν Z x ≤ Par2.cntSq ν Z x ∧ Par2.cntSq ν Z x ≤ cntSqPP ν Z x + ν.natAbs ∧
      Sq ν Z x = cntSqPP ν Z x ∧ cntSqPP ν Z x = cntPP 1 ν Z x + cntPP (-1) ν Z x ∧
      (Sq ν Z x : ℝ) = (R ν Z x : ℝ) - (NSq ν Z x : ℝ)

theorem identExt : IdentExt := fun ε ν Z x =>
  ⟨(cnt_compare ε ν Z x).1, (cnt_compare ε ν Z x).2, (cntSq_compare ν Z x).1, (cntSq_compare ν Z x).2,
    Sq_eq_cntSqPP ν Z x, cntSqPP_eq ν Z x, Sq_eq_sub ν Z x⟩

end Par2Iv1566
