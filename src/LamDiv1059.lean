import TwoPlan

/-!
# LamDiv (node n48): `λ(n) = ∑_{d² ∣ n} μ(n / d²)` for `n ≥ 1`

Proof. Write `n = b² a` with `a` squarefree (`Nat.sq_mul_squarefree_of_pos`). The square part is unique:
if `d² s = e² t` with `s`, `t` squarefree and `d, e ≠ 0`, then at every prime `p`,
`2 v_p(d) + v_p(s) = 2 v_p(e) + v_p(t)` with `v_p(s), v_p(t) ≤ 1`, so `v_p(d) = v_p(e)` and `d = e`.
In the sum, a term with `μ(n / d²) ≠ 0` has `n / d²` squarefree and `n = d² (n / d²)`, so `d = b`;
every other term vanishes. The term `d = b` is `μ(a) = (-1)^Ω(a)`, and
`λ(n) = λ(b)² λ(a) = (-1)^Ω(a)`.
-/

namespace TwoLamDiv

open Finset ArithmeticFunction

/-- Uniqueness of the square part: `d² s = e² t` with `s`, `t` squarefree and `d, e ≠ 0` forces `d = e`. -/
theorem sq_part_unique {d e s t : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hs : Squarefree s)
    (ht : Squarefree t) (h : d ^ 2 * s = e ^ 2 * t) : d = e := by
  have hs0 : s ≠ 0 := hs.ne_zero
  have ht0 : t ≠ 0 := ht.ne_zero
  refine Nat.eq_of_factorization_eq hd he (fun p => ?_)
  have h1 : (d ^ 2 * s).factorization p = (e ^ 2 * t).factorization p := by rw [h]
  rw [Nat.factorization_mul (pow_ne_zero 2 hd) hs0, Nat.factorization_mul (pow_ne_zero 2 he) ht0,
    Nat.factorization_pow, Nat.factorization_pow] at h1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
  have h2 := hs.natFactorization_le_one p
  have h3 := ht.natFactorization_le_one p
  omega

/-- `λ(b)² = 1` for `b ≠ 0`. -/
theorem liouville_mul_self {b : ℕ} (hb : b ≠ 0) : liouville b * liouville b = 1 := by
  rw [liouville_apply hb, ← pow_add, ← two_mul, pow_mul]
  simp

/-- LamDiv, exactly as frozen in `TwoPlan` (sha256 d8e88adb…). -/
theorem lamDiv : TwoPlan.LamDiv := by
  intro n hn
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have hbmem : b ∈ (Icc 1 n).filter (fun d : ℕ => d ^ 2 ∣ n) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hb, ?_⟩, ⟨a, hab.symm⟩⟩
    calc b ≤ b ^ 2 := by nlinarith
      _ ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ ha
      _ = n := hab
  rw [Finset.sum_eq_single_of_mem b hbmem]
  · have hna : n / b ^ 2 = a := by rw [← hab, Nat.mul_div_cancel_left a hb2]
    rw [hna, ← hab, liouville_apply_mul, sq, liouville_apply_mul, liouville_mul_self hb.ne', one_mul,
      moebius_apply_of_squarefree hsq, liouville_apply ha.ne']
  · intro d hd hdb
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, _⟩, hdvd⟩ := hd
    by_contra hne
    have hsf : Squarefree (n / d ^ 2) := moebius_ne_zero_iff_squarefree.1 hne
    apply hdb
    apply sq_part_unique (by omega) hb.ne' hsf hsq
    rw [Nat.mul_div_cancel' hdvd, hab]

end TwoLamDiv
