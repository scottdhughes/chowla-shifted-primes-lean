import MuSqFinite1060

namespace MuSqClassArithmetic1060
open Finset MuSqFinite1060
local notation "μ" => fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℝ)

lemma gcd_pos {d : ℕ} (hd : 1 ≤ d) (c : ℕ) : 0 < Nat.gcd c (d^2) :=
  Nat.gcd_pos_of_pos_right c (pow_pos (by omega) 2)

lemma gcd_dvd_class {q c n : ℕ} (h : n ≡ c [MOD q]) : Nat.gcd c q ∣ n :=
  (h.dvd_iff (Nat.gcd_dvd_right c q)).mpr (Nat.gcd_dvd_left c q)

lemma square_gcd_divides_quotient {d c : ℕ} (hs : Squarefree (Nat.gcd c (d^2))) :
    Nat.gcd c (d^2) ∣ d^2 / Nat.gcd c (d^2) := by
  have htd : Nat.gcd c (d^2) ∣ d :=
    (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (Nat.gcd_dvd_right c (d^2))
  apply (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right c (d^2))).mpr
  simpa only [pow_two] using pow_dvd_pow_of_dvd htd 2

lemma reduced_coprime {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    Nat.Coprime (c / Nat.gcd c (d^2)) (d^2 / Nat.gcd c (d^2)) :=
  Nat.coprime_div_gcd_div_gcd (gcd_pos hd c)

lemma mu_mul_in_class {d c m : ℕ} (hd : 1 ≤ d)
    (hm : m ≡ c / Nat.gcd c (d^2) [MOD d^2 / Nat.gcd c (d^2)]) :
    μ (Nat.gcd c (d^2) * m) = μ (Nat.gcd c (d^2)) * μ m := by
  by_cases hs : Squarefree (Nat.gcd c (d^2))
  · have hmQ : Nat.Coprime m (d^2 / Nat.gcd c (d^2)) := by
      change Nat.gcd m _ = 1
      rw [hm.gcd_eq]
      exact reduced_coprime hd c
    have htm : Nat.Coprime (Nat.gcd c (d^2)) m :=
      (Nat.Coprime.of_dvd_right (square_gcd_divides_quotient hs) hmQ).symm
    dsimp only
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime htm
  · have hns : ¬ Squarefree (Nat.gcd c (d^2) * m) := by
      intro h
      exact hs (h.squarefree_of_dvd (dvd_mul_right _ _))
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]

lemma prefix_reindex (d c N : ℕ) (hd : 1 ≤ d) :
    (∑ n ∈ (Icc 1 N).filter (fun n : ℕ => n ≡ c [MOD d^2]), μ n) =
    μ (Nat.gcd c (d^2)) *
      ∑ m ∈ (Icc 1 (N / Nat.gcd c (d^2))).filter
        (fun m : ℕ => m ≡ c / Nat.gcd c (d^2) [MOD d^2 / Nat.gcd c (d^2)]), μ m := by
  classical
  let t := Nat.gcd c (d^2)
  have ht : 0 < t := gcd_pos hd c
  have htc : t ∣ c := Nat.gcd_dvd_left _ _
  have htq : t ∣ d^2 := Nat.gcd_dvd_right _ _
  have hec : t * (c/t) = c := Nat.mul_div_cancel' htc
  have heq : t * (d^2/t) = d^2 := Nat.mul_div_cancel' htq
  rw [mul_sum]
  symm
  apply sum_bij (fun (m : ℕ) _ => t*m)
  · intro m hm
    rcases mem_filter.mp hm with ⟨hm, hc⟩
    rcases mem_Icc.mp hm with ⟨hm1, hmN⟩
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by nlinarith, ?_⟩, ?_⟩
    · simpa only [mul_comm] using (Nat.le_div_iff_mul_le ht).mp hmN
    · change m ≡ c/t [MOD d^2/t] at hc
      simpa only [hec, heq] using hc.mul_left' t
  · intro m hm k hk he
    nlinarith
  · intro n hn
    rcases mem_filter.mp hn with ⟨hn, hc⟩
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
    have htn : t ∣ n := gcd_dvd_class hc
    have hen : t * (n/t) = n := Nat.mul_div_cancel' htn
    refine ⟨n/t, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnN⟩, ?_⟩, hen⟩
    · exact Nat.div_pos (Nat.le_of_dvd hn1 htn) ht
    · change n/t ≡ c/t [MOD d^2/t]
      apply Nat.ModEq.mul_left_cancel' (by omega : t ≠ 0)
      rw [hen, hec, heq]
      exact hc
  · intro m hm
    exact (mu_mul_in_class hd (mem_filter.mp hm).2).symm

lemma real_prefix_reindex (d c : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ c [MOD d^2]), μ n) =
    μ (Nat.gcd c (d^2)) *
      ∑ m ∈ (Icc 1 ⌊x / (Nat.gcd c (d^2) : ℝ)⌋₊).filter
        (fun m : ℕ => m ≡ c / Nat.gcd c (d^2) [MOD d^2 / Nat.gcd c (d^2)]), μ m := by
  rw [Nat.floor_div_natCast]
  exact prefix_reindex d c ⌊x⌋₊ hd

lemma class_trivial (d c N : ℕ) :
    |∑ n ∈ (Icc 1 N).filter (fun n : ℕ => n ≡ c [MOD d^2]), μ n| ≤ (N : ℝ) := by
  calc
    _ ≤ (((Icc 1 N).filter (fun n : ℕ => n ≡ c [MOD d^2])).card : ℝ) := abs_sum_mu _
    _ ≤ ((Icc 1 N).card : ℝ) := by exact_mod_cast card_filter_le (Icc 1 N) _
    _ = _ := by simp

end MuSqClassArithmetic1060
