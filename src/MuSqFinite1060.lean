import TwoPlan

namespace MuSqFinite1060
open Finset
local notation "μ" => fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℝ)

lemma mu_abs (n : ℕ) : |μ n| ≤ 1 := by
  dsimp only
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

lemma abs_sum_mu (s : Finset ℕ) : |∑ n ∈ s, μ n| ≤ s.card := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using
    (Finset.sum_le_sum (fun n (_ : n ∈ s) => mu_abs n)))

lemma shift_pos (ν : ℤ) (n : ℕ) (h : 0 < (n : ℤ) + ν) :
    1 ≤ ((n : ℤ) + ν).toNat := by omega

lemma shift_le (ν : ℤ) (N n : ℕ) (hn : n ≤ N) :
    ((n : ℤ) + ν).toNat ≤ N + ν.natAbs := by
  have h : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
  omega

lemma shift_inj (ν : ℤ) {n m : ℕ}
    (hn : 0 < (n : ℤ) + ν) (hm : 0 < (m : ℤ) + ν)
    (h : ((n : ℤ) + ν).toNat = ((m : ℤ) + ν).toNat) : n = m := by omega

lemma square_divisor_le {d m : ℕ} (hm : 1 ≤ m) (h : d ^ 2 ∣ m) : d ≤ m := by
  have h' := Nat.le_of_dvd (by omega : 0 < m) h
  nlinarith

lemma div_expansion (hd : TwoPlan.MuSqDiv) {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) :
    (μ m) ^ 2 = ∑ d ∈ (Icc 1 M).filter (fun d : ℕ => d ^ 2 ∣ m), μ d := by
  classical
  calc
    _ = ∑ d ∈ (Icc 1 m).filter (fun d : ℕ => d ^ 2 ∣ m), μ d := by
      dsimp only
      exact_mod_cast hd m hm
    _ = _ := by
      apply Finset.sum_subset
      · intro d hd
        simp only [mem_filter, mem_Icc] at hd ⊢
        exact ⟨⟨hd.1.1, hd.1.2.trans hM⟩, hd.2⟩
      · intro d hd hnot
        exfalso
        apply hnot
        simp only [mem_filter, mem_Icc] at hd ⊢
        exact ⟨⟨hd.1.1, square_divisor_le hm hd.2⟩, hd.2⟩

lemma expand_left (hd : TwoPlan.MuSqDiv) (ν : ℤ) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
      μ n * (μ ((n : ℤ) + ν).toNat) ^ 2) =
    ∑ d ∈ Icc 1 (N + ν.natAbs), μ d *
      ∑ n ∈ ((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
        (fun n : ℕ => d ^ 2 ∣ ((n : ℤ) + ν).toNat), μ n := by
  classical
  calc
    _ = ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
        ∑ d ∈ Icc 1 (N + ν.natAbs),
          if d ^ 2 ∣ ((n : ℤ) + ν).toNat then μ n * μ d else 0 := by
      apply sum_congr rfl
      intro n hn
      rcases mem_filter.mp hn with ⟨hn, hp⟩
      rw [div_expansion hd (shift_pos ν n hp) (shift_le ν N n (mem_Icc.mp hn).2)]
      rw [mul_sum, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      simp only [mul_sum, sum_filter, mul_ite, mul_zero, zero_mul, mul_comm]

lemma congruence (ν : ℤ) {q n : ℕ} (hq : 1 ≤ q) (hp : 0 < (n : ℤ) + ν) :
    q ∣ ((n : ℤ) + ν).toNat ↔ n ≡ ((-ν) % (q : ℤ)).toNat [MOD q] := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hr : (0 : ℤ) ≤ (-ν) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hqz)
  rw [← Int.natCast_modEq_iff, Int.toNat_of_nonneg hr]
  have heq : (n : ℤ) ≡ (-ν) % (q : ℤ) [ZMOD q] ↔ (n : ℤ) ≡ -ν [ZMOD q] := by
    exact ⟨fun h => h.trans (Int.mod_modEq _ _), fun h => h.trans (Int.mod_modEq _ _).symm⟩
  rw [heq, Int.modEq_iff_dvd]
  have hc : (q : ℤ) ∣ (n : ℤ) + ν ↔ q ∣ ((n : ℤ) + ν).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hp.le]
  rw [← hc]
  have hn : -ν - (n : ℤ) = -((n : ℤ) + ν) := by ring
  rw [hn, dvd_neg]

lemma prefix_boundary (ν : ℤ) (N q : ℕ) (hq : 1 ≤ q) :
    |∑ n ∈ ((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
        (fun n : ℕ => q ∣ ((n : ℤ) + ν).toNat), μ n| ≤
    |∑ n ∈ (Icc 1 N).filter (fun n : ℕ => n ≡ ((-ν) % (q : ℤ)).toNat [MOD q]), μ n| + ν.natAbs := by
  classical
  let s := (Icc 1 N).filter (fun n : ℕ => n ≡ ((-ν) % (q : ℤ)).toNat [MOD q])
  have heq : ((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
      (fun n : ℕ => q ∣ ((n : ℤ) + ν).toNat) = s.filter (fun n : ℕ => 0 < (n : ℤ) + ν) := by
    ext n
    simp only [mem_filter, s]
    constructor
    · rintro ⟨⟨hn, hp⟩, hd⟩
      exact ⟨⟨hn, (congruence ν hq hp).mp hd⟩, hp⟩
    · rintro ⟨⟨hn, hc⟩, hp⟩
      exact ⟨⟨hn, hp⟩, (congruence ν hq hp).mpr hc⟩
  rw [heq]
  have hc : (s.filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν)).card ≤ ν.natAbs := by
    calc
      _ ≤ (Icc 1 ν.natAbs).card := by
        apply card_le_card
        intro n hn
        simp only [mem_filter, s, mem_Icc] at hn ⊢
        have hν : -ν ≤ ((-ν).natAbs : ℤ) := Int.le_natAbs
        simp only [Int.natAbs_neg] at hν
        omega
      _ = _ := by simp
  have hb : |∑ n ∈ s.filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν), μ n| ≤ ν.natAbs :=
    (abs_sum_mu _).trans (by exact_mod_cast hc)
  have hs := sum_filter_add_sum_filter_not s (fun n : ℕ => 0 < (n : ℤ) + ν) μ
  calc
    _ = |(∑ n ∈ s, μ n) - ∑ n ∈ s.filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν), μ n| := by rw [← hs]; congr 1; ring
    _ ≤ |∑ n ∈ s, μ n| + |∑ n ∈ s.filter (fun n : ℕ => ¬ 0 < (n : ℤ) + ν), μ n| := abs_sub _ _
    _ ≤ _ := add_le_add le_rfl hb

lemma tail_card (ν : ℤ) (N q : ℕ) :
    (((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
      (fun n : ℕ => q ∣ ((n : ℤ) + ν).toNat)).card ≤ (N + ν.natAbs) / q := by
  classical
  calc
    _ ≤ ((Ioc 0 (N + ν.natAbs)).filter (fun m : ℕ => q ∣ m)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => ((n : ℤ) + ν).toNat)
      · intro n hn
        rcases mem_filter.mp hn with ⟨hn, hd⟩
        rcases mem_filter.mp hn with ⟨hn, hp⟩
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨shift_pos ν n hp, shift_le ν N n (mem_Icc.mp hn).2⟩, hd⟩
      · intro n hn m hm h
        exact shift_inj ν (mem_filter.mp (mem_filter.mp hn).1).2
          (mem_filter.mp (mem_filter.mp hm).1).2 h
    _ = _ := Nat.Ioc_filter_dvd_card_eq_div _ _

lemma tail_inner (ν : ℤ) (N d : ℕ) :
    |μ d * ∑ n ∈ ((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
      (fun n : ℕ => d ^ 2 ∣ ((n : ℤ) + ν).toNat), μ n| ≤
    ((N + ν.natAbs : ℕ) : ℝ) / (d : ℝ)^2 := by
  rw [abs_mul]
  calc
    _ ≤ 1 * |∑ n ∈ ((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
      (fun n : ℕ => d ^ 2 ∣ ((n : ℤ) + ν).toNat), μ n| := mul_le_mul_of_nonneg_right (mu_abs d) (abs_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      calc
        _ ≤ ((((Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)).filter
          (fun n : ℕ => d ^ 2 ∣ ((n : ℤ) + ν).toNat)).card : ℝ) := abs_sum_mu _
        _ ≤ (((N + ν.natAbs) / d^2 : ℕ) : ℝ) := by exact_mod_cast tail_card ν N (d^2)
        _ ≤ _ := by simpa only [Nat.cast_pow] using (Nat.cast_div_le :
          (((N + ν.natAbs) / d^2 : ℕ) : ℝ) ≤ ((N + ν.natAbs : ℕ) : ℝ) / (d^2 : ℕ))


end MuSqFinite1060
