import TwoPlan

/-!
# LamPNT (node n42): `MuPNT → |∑_{n ≤ x} λ(n)| ≤ C x / log x` for `x ≥ 2`, from LamDiv (node n48)

The theorem `TwoLamPNT.lamPNT` assumes exactly `TwoPlan.LamDiv` (node n48) and proves `TwoPlan.LamPNT`.

Proof. Let `N = ⌊x⌋ ≥ 2` and `M(K) = ∑_{1 ≤ m ≤ K} μ(m)`.
1. (exact) By LamDiv and the swap `n = d² m`: `∑_{n ≤ N} λ(n) = ∑_{1 ≤ d ≤ N} M(⌊N / d²⌋)`.
2. MuPNT at `A = 1`, at natural `K ≥ 2`: `|M(K)| ≤ C K / log K` with `C = max C₁ 0`; trivially `|M(K)| ≤ K`.
3. `D = ⌊√⌊√N⌋⌋`, so `D⁴ ≤ N < (D + 1)⁴`.
 * `d ≤ D`: `K = ⌊N/d²⌋ ≥ d²` and `N < d² (K + 1) ≤ 2 K²`, so `K ≥ 2`, `log N < 3 log K`, and
 `|M(K)| ≤ C (N/d²) / (log N / 3)`; summed with `∑ 1/d² ≤ 2`: at most `6 C N / log N`.
 * `d > D`: `|M(K)| ≤ K ≤ N/d²`; `∑_{d > D} 1/d² ≤ 2/(D+1)` (`sum_Ioo_inv_sq_le`) and
 `log N < 4 log (D+1) ≤ 4 (D+1)`: at most `8 N / log N`.
4. `N ≤ x` and `log x ≤ log N² = 2 log N` (as `x < N + 1 ≤ N²`): `N / log N ≤ 2 x / log x`.
 So `C' = 2 (6 C + 8)` works for every `x ≥ 2`.
-/

namespace TwoLamPNT

open Finset ArithmeticFunction

/-- `M(K) = ∑_{1 ≤ m ≤ K} μ(m)`, cast to `ℝ` (a local helper of this proof). -/
noncomputable def Mr (K : ℕ) : ℝ := ∑ m ∈ Icc 1 K, ((moebius m : ℤ) : ℝ)

/-- The exact identity `∑_{n ≤ N} λ(n) = ∑_{1 ≤ d ≤ N} ∑_{m ≤ ⌊N / d²⌋} μ(m)` (in `ℤ`), from LamDiv. -/
theorem sum_lam_eq (hdiv : TwoPlan.LamDiv) (N : ℕ) :
    ∑ n ∈ Icc 1 N, liouville n = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d ^ 2), moebius m := by
  rw [Finset.sum_congr rfl (fun n hn => hdiv n (Finset.mem_Icc.1 hn).1)]
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun d => (Icc 1 N).filter (fun n : ℕ => d ^ 2 ∣ n))]
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hd2 : 0 < d ^ 2 := pow_pos hd1 2
    refine Finset.sum_nbij' (fun n => n / d ^ 2) (fun m => d ^ 2 * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd2, Nat.div_le_div_right hn.1.2⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hd2 hm.1, ?_⟩, dvd_mul_right _ _⟩
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd2).1 hm.2
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.1 hn).2
    · intro m _
      exact Nat.mul_div_cancel_left m hd2
    · intro n _
      rfl
  · intro n d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1n, hnN⟩, ⟨h1d, hdn⟩, hdvd⟩
      exact ⟨⟨⟨h1n, hnN⟩, hdvd⟩, h1d, le_trans hdn hnN⟩
    · rintro ⟨⟨⟨h1n, hnN⟩, hdvd⟩, h1d, hdN⟩
      refine ⟨⟨h1n, hnN⟩, ⟨h1d, ?_⟩, hdvd⟩
      calc d ≤ d ^ 2 := by nlinarith
        _ ≤ n := Nat.le_of_dvd h1n hdvd

/-- LamPNT, exactly as frozen in `TwoPlan` (sha256 d8e88adb…), assuming exactly LamDiv (node n48). -/
theorem lamPNT (hdiv : TwoPlan.LamDiv) : TwoPlan.LamPNT := by
  intro hMu
  obtain ⟨C₁, hC₁⟩ := hMu 1 one_pos
  set C : ℝ := max C₁ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  -- (P) MuPNT at `A = 1`, at a natural argument `K ≥ 2`
  have hP : ∀ K : ℕ, 2 ≤ K → |Mr K| ≤ C * K / Real.log K := by
    intro K hK
    have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
    have hlog : 0 < Real.log K := Real.log_pos (by linarith)
    have h := hC₁ K hK'
    rw [Nat.floor_natCast, Real.rpow_neg_one] at h
    unfold Mr
    calc |∑ m ∈ Icc 1 K, ((moebius m : ℤ) : ℝ)| ≤ C₁ * K * (Real.log K)⁻¹ := h
      _ ≤ C * K * (Real.log K)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hlog.le)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg K)
      _ = C * K / Real.log K := by rw [div_eq_mul_inv]
  -- (T) the trivial bound
  have hT : ∀ K : ℕ, |Mr K| ≤ K := by
    intro K
    unfold Mr
    calc |∑ m ∈ Icc 1 K, ((moebius m : ℤ) : ℝ)| ≤ ∑ m ∈ Icc 1 K, |((moebius m : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Icc 1 K, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro m _
          exact_mod_cast abs_moebius_le_one
      _ = K := by simp
  refine ⟨2 * (6 * C + 8), fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hNx : (N:ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  -- the identity, cast to `ℝ`
  have hid : ∑ n ∈ Icc 1 N, ((liouville n : ℤ) : ℝ) = ∑ d ∈ Icc 1 N, Mr (N / d ^ 2) := by
    unfold Mr
    exact_mod_cast sum_lam_eq hdiv N
  -- `D = ⌊N^{1/4}⌋`
  set s : ℕ := Nat.sqrt N with hs
  set D : ℕ := Nat.sqrt s with hD
  have hsN : s ^ 2 ≤ N := Nat.sqrt_le' N
  have hNs : N < (s + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hDs : D ^ 2 ≤ s := Nat.sqrt_le' s
  have hsD : s < (D + 1) ^ 2 := Nat.lt_succ_sqrt' s
  have hD4 : D ^ 2 * D ^ 2 ≤ N := by
    calc D ^ 2 * D ^ 2 ≤ s * s := Nat.mul_le_mul hDs hDs
      _ = s ^ 2 := (sq s).symm
      _ ≤ N := hsN
  have hD4' : N < (D + 1) ^ 4 := by
    calc N < (s + 1) ^ 2 := hNs
      _ ≤ ((D + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = (D + 1) ^ 4 := by ring
  -- small `d`: MuPNT
  have hsmall : ∀ d ∈ (Icc 1 N).filter (fun d => d ≤ D),
      |Mr (N / d ^ 2)| ≤ 3 * C * N / Real.log N * ((d:ℝ) ^ 2)⁻¹ := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, _⟩, hdD⟩ := hd
    have hd2 : 0 < d ^ 2 := pow_pos hd1 2
    have hd4 : d ^ 2 * d ^ 2 ≤ N :=
      le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hdD 2) (Nat.pow_le_pow_left hdD 2)) hD4
    have hdK : d ^ 2 ≤ N / d ^ 2 := (Nat.le_div_iff_mul_le hd2).2 hd4
    have hlt : N < d ^ 2 * (N / d ^ 2 + 1) := Nat.lt_mul_div_succ N hd2
    have hK1 : 1 ≤ N / d ^ 2 := le_trans (Nat.one_le_pow _ _ hd1) hdK
    have hlt2 : N < 2 * ((N / d ^ 2) * (N / d ^ 2)) := by
      nlinarith [Nat.mul_le_mul_right (N / d ^ 2 + 1) hdK, Nat.mul_le_mul_right (N / d ^ 2) hK1]
    have hK2 : 2 ≤ N / d ^ 2 := by
      by_contra h
      have h' : N / d ^ 2 < 2 := not_le.1 h
      have h1 : (N / d ^ 2) * (N / d ^ 2) ≤ 1 := by nlinarith
      omega
    have hKd : ((N / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 ≤ N := by
      exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
    have hKr : (2:ℝ) ≤ ((N / d ^ 2 : ℕ) : ℝ) := by exact_mod_cast hK2
    have hlogK : 0 < Real.log ((N / d ^ 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hlt2r : (N:ℝ) < 2 * (((N / d ^ 2 : ℕ) : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)) := by
      exact_mod_cast hlt2
    have hlog3 : Real.log N < 3 * Real.log ((N / d ^ 2 : ℕ) : ℝ) := by
      have h1 : Real.log N < Real.log (2 * (((N / d ^ 2 : ℕ) : ℝ) * ((N / d ^ 2 : ℕ) : ℝ))) :=
        Real.log_lt_log (by linarith) hlt2r
      have h2 : Real.log (2 * (((N / d ^ 2 : ℕ) : ℝ) * ((N / d ^ 2 : ℕ) : ℝ))) =
          Real.log 2 + Real.log ((N / d ^ 2 : ℕ) : ℝ) + Real.log ((N / d ^ 2 : ℕ) : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)]
        ring
      have h3 : Real.log 2 ≤ Real.log ((N / d ^ 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) hKr
      linarith
    have hdr : (0:ℝ) < (d:ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hd1) 2
    have hKle : ((N / d ^ 2 : ℕ) : ℝ) ≤ N / (d:ℝ) ^ 2 := by
      rw [le_div_iff₀ hdr]
      exact hKd
    have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc |Mr (N / d ^ 2)| ≤ C * ((N / d ^ 2 : ℕ) : ℝ) / Real.log ((N / d ^ 2 : ℕ) : ℝ) := hP _ hK2
      _ ≤ C * (N / (d:ℝ) ^ 2) / Real.log ((N / d ^ 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKle hC0) hlogK.le
      _ ≤ C * (N / (d:ℝ) ^ 2) / (Real.log N / 3) :=
          div_le_div_of_nonneg_left (mul_nonneg hC0 (div_nonneg (Nat.cast_nonneg N) hdr.le))
            (div_pos hlogN (by norm_num)) (by linarith)
      _ = 3 * C * N / Real.log N * ((d:ℝ) ^ 2)⁻¹ := by
          field_simp
  -- large `d`: the trivial bound
  have hlarge : ∀ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D),
      |Mr (N / d ^ 2)| ≤ N * ((d:ℝ) ^ 2)⁻¹ := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    have hd1 : 1 ≤ d := hd.1.1
    have hdr : (0:ℝ) < (d:ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hd1) 2
    have hKd : ((N / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 ≤ N := by
      exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
    calc |Mr (N / d ^ 2)| ≤ ((N / d ^ 2 : ℕ) : ℝ) := hT _
      _ ≤ N * ((d:ℝ) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hdr]
          exact hKd
  -- `∑ 1/d²`
  have hIcc : Icc 1 N = Ioo 0 (N + 1) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_Ioo]
    omega
  have hinv : ∑ d ∈ Icc 1 N, ((d:ℝ) ^ 2)⁻¹ ≤ 2 := by
    rw [hIcc]
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
    simpa using h
  have htail : ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D), ((d:ℝ) ^ 2)⁻¹ ≤ 2 / ((D:ℝ) + 1) := by
    calc ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D), ((d:ℝ) ^ 2)⁻¹
        ≤ ∑ d ∈ Ioo D (N + 1), ((d:ℝ) ^ 2)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            rw [Finset.mem_filter, Finset.mem_Icc] at hd
            rw [Finset.mem_Ioo]
            omega
          · intro d _ _
            positivity
      _ ≤ 2 / ((D:ℝ) + 1) := sum_Ioo_inv_sq_le D (N + 1)
  have hlogD : Real.log N ≤ 4 * ((D:ℝ) + 1) := by
    have h1 : (N:ℝ) < ((D:ℝ) + 1) ^ 4 := by exact_mod_cast hD4'
    have h2 : Real.log N < Real.log (((D:ℝ) + 1) ^ 4) := Real.log_lt_log (by linarith) h1
    rw [Real.log_pow] at h2
    have h3 : Real.log ((D:ℝ) + 1) ≤ (D:ℝ) + 1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h4 : (0:ℝ) ≤ D := Nat.cast_nonneg D
    push_cast at h2
    linarith
  have hA : (0:ℝ) ≤ 3 * C * N / Real.log N :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) (Nat.cast_nonneg N)) hlogN.le
  calc |∑ n ∈ Icc 1 N, ((liouville n : ℤ) : ℝ)| = |∑ d ∈ Icc 1 N, Mr (N / d ^ 2)| := by rw [hid]
    _ ≤ ∑ d ∈ Icc 1 N, |Mr (N / d ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ (Icc 1 N).filter (fun d => d ≤ D), |Mr (N / d ^ 2)| +
        ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D), |Mr (N / d ^ 2)| :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ ∑ d ∈ (Icc 1 N).filter (fun d => d ≤ D), 3 * C * N / Real.log N * ((d:ℝ) ^ 2)⁻¹ +
        ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D), (N:ℝ) * ((d:ℝ) ^ 2)⁻¹ :=
          add_le_add (Finset.sum_le_sum hsmall) (Finset.sum_le_sum hlarge)
    _ = 3 * C * N / Real.log N * ∑ d ∈ (Icc 1 N).filter (fun d => d ≤ D), ((d:ℝ) ^ 2)⁻¹ +
        (N:ℝ) * ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D), ((d:ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ 3 * C * N / Real.log N * 2 + (N:ℝ) * (2 / ((D:ℝ) + 1)) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ hA
            calc ∑ d ∈ (Icc 1 N).filter (fun d => d ≤ D), ((d:ℝ) ^ 2)⁻¹
                ≤ ∑ d ∈ Icc 1 N, ((d:ℝ) ^ 2)⁻¹ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => by positivity)
              _ ≤ 2 := hinv
          · exact mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg N)
    _ ≤ 3 * C * N / Real.log N * 2 + 8 * N / Real.log N := by
          refine add_le_add le_rfl ?_
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hlogN]
          nlinarith [Nat.cast_nonneg (α := ℝ) N, hlogD]
    _ = (6 * C + 8) * (N / Real.log N) := by ring
    _ ≤ (6 * C + 8) * (2 * x / Real.log x) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [div_le_div_iff₀ hlogN hlogx]
          have h1 : Real.log x ≤ 2 * Real.log N := by
            have hxN2 : x ≤ (N:ℝ) ^ 2 := by nlinarith
            calc Real.log x ≤ Real.log ((N:ℝ) ^ 2) := Real.log_le_log (by linarith) hxN2
              _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
          nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N : (0:ℝ) ≤ N),
            mul_le_mul_of_nonneg_right hNx (by linarith : (0:ℝ) ≤ 2 * Real.log N)]
    _ = 2 * (6 * C + 8) * x / Real.log x := by ring

end TwoLamPNT
