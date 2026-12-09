import OmFinalPlan

/-!
# Proof of `OmFinalPlan.R3`

The squarefull decomposition: for `N ≥ 1`, the squarefull `d` with `N = d m`, `m = N/d` squarefree and coprime to
`d`, is exactly `sqf N`. Fresh namespace `Om1634R3`; imports the frozen plan file only. No `--uses`.

Proof: the factorization of `sqf N` at `p` is `v_p(N)` if `v_p(N) ≥ 2` and `0` otherwise. (→) For a squarefull
`d` with `Split d N`, `v_p(N) = v_p(d) + v_p(m)`, `v_p(m) ≤ 1` (squarefree), at most one of `v_p(d)`, `v_p(m)` is
nonzero (coprime), and `v_p(d) ≠ 0 → v_p(d) ≥ 2` (squarefull); so `v_p(d) = v_p(sqf N)` for every `p`.
(←) `sqf N` is squarefull, divides `N`, `N / sqf N` has every exponent `≤ 1`, and no prime divides both.
-/

namespace Om1634R3

open Finset OmFinalPlan

theorem sqf_ne_zero (N : ℕ) : sqf N ≠ 0 := by
  unfold sqf
  rw [Finset.prod_ne_zero_iff]
  intro q hq
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero

theorem sqf_factorization (N p : ℕ) :
    (sqf N).factorization p = if 2 ≤ N.factorization p then N.factorization p else 0 := by
  unfold sqf
  rw [Nat.factorization_prod (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)]
  rw [Finset.sum_apply']
  rw [Finset.sum_congr rfl (g := fun q => if q = p then N.factorization q else 0)]
  · rw [Finset.sum_ite_eq']
    by_cases h2 : 2 ≤ N.factorization p
    · rw [ite_eq_left h2, ite_eq_left]
      refine Finset.mem_filter.mpr ⟨?_, h2⟩
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    · rw [ite_eq_right h2, ite_eq_right]
      intro hm
      exact h2 (Finset.mem_filter.mp hm).2
  · intro q hq
    rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).factorization_pow,
      Finsupp.single_apply]

theorem sqf_dvd (N : ℕ) (hN0 : N ≠ 0) : sqf N ∣ N := by
  rw [← Nat.factorization_le_iff_dvd (sqf_ne_zero N) hN0]
  intro p
  rw [sqf_factorization]
  split_ifs <;> omega

theorem sqf_isSqfull (N : ℕ) : IsSqfull (sqf N) := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [hpp.pow_dvd_iff_le_factorization (sqf_ne_zero N), sqf_factorization]
  have hne : (sqf N).factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)
  rw [sqf_factorization] at hne
  split_ifs at hne ⊢ with h <;> omega

theorem sqf_split (N : ℕ) (hN0 : N ≠ 0) : Split (sqf N) N := by
  have hdvd := sqf_dvd N hN0
  have hq0 : N / sqf N ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hdvd
    rw [h, zero_mul] at this
    exact hN0 this.symm
  refine ⟨hdvd, ?_, ?_⟩
  · rw [Nat.squarefree_iff_factorization_le_one hq0]
    intro p
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, sqf_factorization]
    split_ifs <;> omega
  · apply Nat.coprime_of_dvd
    intro p hp hp1 hp2
    have h1 := (hp.dvd_iff_one_le_factorization (sqf_ne_zero N)).mp hp1
    have h2 := (hp.dvd_iff_one_le_factorization hq0).mp hp2
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, sqf_factorization] at h2
    rw [sqf_factorization] at h1
    split_ifs at h1 h2 <;> omega

/-- `OmFinalPlan.R3`. -/
theorem r3 : OmFinalPlan.R3 := by
  intro N hN d
  have hN0 : N ≠ 0 := by omega
  constructor
  · rintro ⟨hsq, hdN, hm, hcop⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hN0 (Nat.eq_zero_of_zero_dvd hdN)
    have hNdm : N = d * (N / d) := (Nat.mul_div_cancel' hdN).symm
    have hm0 : N / d ≠ 0 := by
      intro h
      rw [h, mul_zero] at hNdm
      exact hN0 hNdm
    apply Nat.eq_of_factorization_eq hd0 (sqf_ne_zero N)
    intro p
    rw [sqf_factorization]
    have hfac : N.factorization p = d.factorization p + (N / d).factorization p := by
      conv_lhs => rw [hNdm]
      rw [Nat.factorization_mul hd0 hm0]
      rfl
    have hm1 : (N / d).factorization p ≤ 1 := Squarefree.natFactorization_le_one p hm
    by_cases hdp : d.factorization p = 0
    · rw [ite_eq_right (by omega)]
      exact hdp
    · have hpd : p ∣ d := Nat.dvd_of_factorization_pos hdp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors
        (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hdp)
      have h2 : 2 ≤ d.factorization p :=
        (hp.pow_dvd_iff_le_factorization hd0).mp (hsq p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩))
      have hmp : (N / d).factorization p = 0 := by
        by_contra hne
        have hpm : p ∣ N / d := Nat.dvd_of_factorization_pos hne
        have h1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpd hcop) hpm
        exact hp.one_lt.ne' h1
      rw [ite_eq_left (by omega)]
      omega
  · rintro rfl
    exact ⟨sqf_isSqfull N, sqf_split N hN0⟩

end Om1634R3
