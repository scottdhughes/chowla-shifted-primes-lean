import CramerPlan

/-!
# Local draft (NOT submitted, statements not frozen): `CramerPlan.UnmarkedBound`

From `CramerPlan.JointSieveA` (4a), `CramerPlan.JointSieveB` (4b), `MobPlan.MarkedSplit` ((b) the covering of
`ϖ(N) < K` by the sets `T'`, (c) their number), `MobPlan.BandProduct` (the product over the bands outside `T'`
and `(N_* + 1)^K ≤ L^{ε/2}`) and `CramerPlan.PrimePowers` (the non-prime `n` in `Λ`), taken as hypotheses.
No positivity of `𝔞n + ν` is needed: if `𝔞n + ν ≤ 0` then `toNat = 0`, and (b) forces the band primes outside
`T'` to be absent, so the sieve condition holds vacuously.
-/

namespace UnmarkedBoundDraft

open Finset

lemma not_dvd_of_toNat {q : ℕ} {z : ℤ} (h : ¬ q ∣ z.toNat) : ¬ (q : ℤ) ∣ z := by
  intro hd
  apply h
  rcases le_or_gt 0 z with hz | hz
  · have hz' : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
    rw [← hz'] at hd
    exact Int.natCast_dvd_natCast.mp hd
  · have hz' : z.toNat = 0 := Int.toNat_eq_zero.mpr hz.le
    rw [hz']
    exact dvd_zero q

lemma Lw_nonneg (w : ℝ) (n : ℕ) : 0 ≤ Cof2.Lw w n := by
  unfold Cof2.Lw
  apply mul_nonneg
  · unfold Rough.cZ
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    apply div_nonneg <;> linarith
  · unfold ArcsMS.RZ; split_ifs <;> norm_num

lemma prod_nonneg' (s : Finset ℕ) : 0 ≤ ∏ q ∈ s, (1 - 1 / (q : ℝ)) := by
  apply Finset.prod_nonneg
  intro q _
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · subst h0; simp
  · have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hpos
    have h1 : 1 / (q:ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hq1
    linarith

/-- A sum of nonnegative terms over `F ⊆ I`, where every `n ∈ F` satisfies some `P T`, `T ∈ S`, is at most the
sum over `T ∈ S` of the sums over `{n ∈ I : P T n}`. -/
lemma sum_le_sum_cover {ι : Type*} (S : Finset ι) (F I : Finset ℕ) (P : ι → ℕ → Prop)
    [∀ T, DecidablePred (P T)] (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hFI : F ⊆ I)
    (hcov : ∀ n ∈ F, ∃ T ∈ S, P T n) :
    ∑ n ∈ F, g n ≤ ∑ T ∈ S, ∑ n ∈ I.filter (P T), g n := by
  calc ∑ n ∈ F, g n ≤ ∑ n ∈ F, ∑ T ∈ S, (if P T n then g n else 0) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨T, hT, hPT⟩ := hcov n hn
        calc g n = (fun T => if P T n then g n else 0) T := by simp [hPT]
          _ ≤ ∑ T ∈ S, (if P T n then g n else 0) :=
            Finset.single_le_sum (f := fun T => if P T n then g n else 0)
              (fun T' _ => by
                split_ifs
                · exact hg n
                · exact le_refl _) hT
    _ = ∑ T ∈ S, ∑ n ∈ F, (if P T n then g n else 0) := Finset.sum_comm
    _ ≤ ∑ T ∈ S, ∑ n ∈ I, (if P T n then g n else 0) := by
        apply Finset.sum_le_sum
        intro T _
        apply Finset.sum_le_sum_of_subset_of_nonneg hFI
        intro n _ _
        split_ifs
        · exact hg n
        · exact le_refl _
    _ = ∑ T ∈ S, ∑ n ∈ I.filter (P T), g n := by
        apply Finset.sum_congr rfl
        intro T _
        rw [Finset.sum_filter]

theorem unmarkedBound_of (hA : CramerPlan.JointSieveA) (hB : CramerPlan.JointSieveB)
    (hMS : MobPlan.MarkedSplit) (hBP : MobPlan.BandProduct) (hP : CramerPlan.PrimePowers) :
    CramerPlan.UnmarkedBound := by
  intro hV c κ θ fa ν K ε hc hκ hκθ hθ1 hfa hν hε
  obtain ⟨CA, xA, hA'⟩ := hA c κ θ fa ν hc hκ hκθ hθ1 hfa hν
  obtain ⟨CB, xB, hB'⟩ := hB c κ θ fa ν hc hκ hκθ hθ1 hfa hν
  obtain ⟨CP, xP, hP'⟩ := hBP hV c κ θ hc hκ hκθ K (ε / 2) (half_pos hε)
  -- γ0 < 1
  have hγ1 : MobPlan.gam0 c κ θ < 1 := by
    have hc1 : 1 < c := by linarith
    have hlc : 0 < Real.log c := Real.log_pos hc1
    have hl8 : Real.log c < Real.log (8 * c) := Real.log_lt_log (by linarith) (by linarith)
    have hratio : Real.log c / Real.log (8 * c) < 1 := (div_lt_one (by linarith)).mpr hl8
    have hθκ0 : 0 < θ - κ := by linarith
    unfold MobPlan.gam0
    rw [mul_div_assoc]
    calc (θ - κ) * (Real.log c / Real.log (8 * c)) ≤ (θ - κ) * 1 :=
          mul_le_mul_of_nonneg_left hratio.le hθκ0.le
      _ < 1 := by linarith
  -- (log x)^4 = o(x^{1/2})
  have hev := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0:ℝ) < 1 / 2)).bound
    (by norm_num : (0:ℝ) < 1 / 128)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨(|CA| + |CB|) * (|CP| + 1) + 1, max (max (max xA xB) (max xP X1)) (Real.exp 1), ?_⟩
  intro x hx y hy1 hy2 w hw
  have hxA : xA ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxB : xB ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxP : xP ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxX1 : X1 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hy0 : 0 ≤ y := le_trans (div_nonneg (Real.rpow_nonneg hxpos.le _) (by norm_num)) hy1
  have hA'x := hA' x hxA
  have hB'x := hB' x hxB
  have hP'x := hP' x hxP
  have hb := hX1 x hxX1
  set γ0 : ℝ := MobPlan.gam0 c κ θ with hγ0
  set L : ℝ := Real.log x with hL
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLpos.le
  -- 64 L^4 ≤ y
  have h64 : 64 * L ^ 4 ≤ y := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0 _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hb
    have h4 : L ^ (4:ℝ) = L ^ (4:ℕ) := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [h4] at hb
    linarith
  -- the prime powers: E = 2 ⌊2y⌋^{1/2} log ⌊2y⌋
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * ((⌊2 * y⌋₊ : ℕ) : ℝ) ^ (1 / 2 : ℝ) * Real.log ((⌊2 * y⌋₊ : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  have hfl : ((⌊2 * y⌋₊ : ℕ) : ℝ) ≤ 2 * y := Nat.floor_le (by linarith)
  have hlog0 : 0 ≤ Real.log ((⌊2 * y⌋₊ : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hrp0 : 0 ≤ ((⌊2 * y⌋₊ : ℕ) : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hE0 : 0 ≤ E := by
    rw [hE]; exact mul_nonneg (mul_nonneg (by norm_num) hrp0) hlog0
  have hEle : E ≤ 8 * Real.sqrt y * L := by
    have ha : ((⌊2 * y⌋₊ : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt y := by
      rw [← Real.sqrt_eq_rpow]
      have h4 : Real.sqrt (4 * y) = 2 * Real.sqrt y := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
        congr 1
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      rw [← h4]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlb : Real.log ((⌊2 * y⌋₊ : ℕ) : ℝ) ≤ 2 * L := by
      rcases Nat.eq_zero_or_pos ⌊2 * y⌋₊ with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · have hpos' : (0:ℝ) < ((⌊2 * y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hpos
        calc Real.log ((⌊2 * y⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * x) :=
              Real.log_le_log hpos' (by linarith)
          _ = Real.log 2 + L := by rw [Real.log_mul (by norm_num) (by linarith)]
          _ ≤ 2 * L := by linarith [Real.log_two_lt_d9]
    rw [hE]
    calc 2 * ((⌊2 * y⌋₊ : ℕ) : ℝ) ^ (1 / 2 : ℝ) * Real.log ((⌊2 * y⌋₊ : ℕ) : ℝ)
        ≤ 2 * (2 * Real.sqrt y) * (2 * L) := by
          apply mul_le_mul _ hlb hlog0 (by positivity)
          linarith
      _ = 8 * Real.sqrt y * L := by ring
  -- L^{ε/2} E ≤ y L^{-γ0+ε}
  have hkey : L ^ (ε / 2) * E ≤ y * L ^ (-γ0 + ε) := by
    have hLe : L ^ (ε / 2) * L ≤ L ^ 2 * L ^ (-γ0 + ε) := by
      have h1 : L ^ (ε / 2) * L = L ^ (ε / 2 + 1) := by
        rw [Real.rpow_add hLpos (ε / 2) 1, Real.rpow_one]
      have h2 : L ^ 2 * L ^ (-γ0 + ε) = L ^ (2 + (-γ0 + ε)) := by
        rw [Real.rpow_add hLpos 2 (-γ0 + ε), Real.rpow_two]
      rw [h1, h2]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h8 : 8 * L ^ 2 ≤ Real.sqrt y := by
      rw [Real.le_sqrt (by positivity) hy0]
      have h' : (8 * L ^ 2) ^ 2 = 64 * L ^ 4 := by ring
      rw [h']
      exact h64
    have hsy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0
    have hLε0 : 0 ≤ L ^ (ε / 2) := Real.rpow_nonneg hL0 _
    have hLg0 : 0 ≤ L ^ (-γ0 + ε) := Real.rpow_nonneg hL0 _
    have hsy0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    calc L ^ (ε / 2) * E ≤ L ^ (ε / 2) * (8 * Real.sqrt y * L) :=
          mul_le_mul_of_nonneg_left hEle hLε0
      _ = 8 * Real.sqrt y * (L ^ (ε / 2) * L) := by ring
      _ ≤ 8 * Real.sqrt y * (L ^ 2 * L ^ (-γ0 + ε)) := by
          apply mul_le_mul_of_nonneg_left hLe; positivity
      _ = (8 * L ^ 2) * Real.sqrt y * L ^ (-γ0 + ε) := by ring
      _ ≤ Real.sqrt y * Real.sqrt y * L ^ (-γ0 + ε) := by
          apply mul_le_mul_of_nonneg_right _ hLg0
          exact mul_le_mul_of_nonneg_right h8 hsy0
      _ = y * L ^ (-γ0 + ε) := by rw [hsy]
  -- the bound for one set T'
  have hLg0 : 0 ≤ L ^ (-γ0 + ε / 2) := Real.rpow_nonneg hL0 _
  have hL10 : 0 ≤ L ^ (-1 : ℝ) := Real.rpow_nonneg hL0 _
  have hAB0 : 0 ≤ |CA| + |CB| := by positivity
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, Mb = (|CA| + |CB|) * (y * (|CP| * L ^ (-γ0 + ε / 2))) +
      (|CA| + |CB|) * (y * L ^ (-1 : ℝ)) + E := ⟨_, rfl⟩
  have hMb0 : 0 ≤ Mb := by
    rw [hMb]
    exact add_nonneg (add_nonneg (mul_nonneg hAB0 (mul_nonneg hy0 (mul_nonneg (abs_nonneg _) hLg0)))
      (mul_nonneg hAB0 (mul_nonneg hy0 hL10))) hE0
  have hstep2 : ∀ T' ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
      (fun T' => T'.card < K),
      ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
        ∀ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'), ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν),
        (ArithmeticFunction.vonMangoldt n + Cof2.Lw w n) ≤ Mb := by
    intro T' hT'
    have hcard : T'.card ≤ K := (Finset.mem_filter.mp hT').2.le
    have hPi := (hP'x.1 T' hcard).1
    have hPi0 := prod_nonneg' (MobPlan.bandPrimes x κ θ c (Finset.univ \ T'))
    have hAx := hA'x y hy1 hy2 (Finset.univ \ T') w hw
    have hBx := hB'x y hy1 hy2 (Finset.univ \ T')
    have hΛ : ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
          ∀ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'), ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν),
          ArithmeticFunction.vonMangoldt n ≤
        ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => n.Prime ∧
          ∀ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'), ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν),
          Real.log n + E := by
      have hsplit := Finset.sum_filter_add_sum_filter_not ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
          ∀ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'), ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν))
        Nat.Prime (ArithmeticFunction.vonMangoldt : ℕ → ℝ)
      rw [← hsplit]
      apply add_le_add
      · apply le_of_eq
        have hset : ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
            ∀ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'), ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν)).filter
            Nat.Prime = (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => n.Prime ∧
            ∀ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'), ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν) := by
          ext n; simp only [Finset.mem_filter]; tauto
        rw [hset]
        apply Finset.sum_congr rfl
        intro n hn
        exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2.1
      · rw [hE]
        refine le_trans ?_ (hP ⌊2 * y⌋₊)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
          have h1 := hn.1.1.1
          refine ⟨⟨by omega, hn.1.1.2⟩, hn.2⟩
        · intro n _ _; exact ArithmeticFunction.vonMangoldt_nonneg
    obtain ⟨Pr, hPr⟩ : ∃ Pr : ℝ,
        Pr = ∏ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'), (1 - 1 / (q : ℝ)) := ⟨_, rfl⟩
    rw [← hPr] at hPi hPi0 hAx hBx
    have hPr' : Pr ≤ |CP| * L ^ (-γ0 + ε / 2) :=
      le_trans hPi (mul_le_mul_of_nonneg_right (le_abs_self CP) hLg0)
    have hyPr0 : 0 ≤ y * Pr := mul_nonneg hy0 hPi0
    have hyPr : y * Pr ≤ y * (|CP| * L ^ (-γ0 + ε / 2)) := mul_le_mul_of_nonneg_left hPr' hy0
    have hA1 : CA * y * Pr ≤ |CA| * (y * (|CP| * L ^ (-γ0 + ε / 2))) := by
      calc CA * y * Pr = CA * (y * Pr) := by ring
        _ ≤ |CA| * (y * Pr) := mul_le_mul_of_nonneg_right (le_abs_self CA) hyPr0
        _ ≤ |CA| * (y * (|CP| * L ^ (-γ0 + ε / 2))) := mul_le_mul_of_nonneg_left hyPr (abs_nonneg CA)
    have hB1 : CB * y * Pr ≤ |CB| * (y * (|CP| * L ^ (-γ0 + ε / 2))) := by
      calc CB * y * Pr = CB * (y * Pr) := by ring
        _ ≤ |CB| * (y * Pr) := mul_le_mul_of_nonneg_right (le_abs_self CB) hyPr0
        _ ≤ |CB| * (y * (|CP| * L ^ (-γ0 + ε / 2))) := mul_le_mul_of_nonneg_left hyPr (abs_nonneg CB)
    have hA2 : CA * y * L ^ (-1 : ℝ) ≤ |CA| * (y * L ^ (-1 : ℝ)) := by
      calc CA * y * L ^ (-1 : ℝ) = CA * (y * L ^ (-1 : ℝ)) := by ring
        _ ≤ |CA| * (y * L ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self CA) (mul_nonneg hy0 hL10)
    have hB2 : CB * y * L ^ (-1 : ℝ) ≤ |CB| * (y * L ^ (-1 : ℝ)) := by
      calc CB * y * L ^ (-1 : ℝ) = CB * (y * L ^ (-1 : ℝ)) := by ring
        _ ≤ |CB| * (y * L ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self CB) (mul_nonneg hy0 hL10)
    rw [Finset.sum_add_distrib, hMb]
    linarith [hΛ, hAx, hBx, hA1, hB1, hA2, hB2]
  -- the number of sets T'
  have hScard : ((((Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
      (fun T' => T'.card < K)).card : ℕ) : ℝ) ≤ L ^ (ε / 2) := by
    have h1 := (hMS.2.2.1 x κ θ c K).1
    have h2 : ((((Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
        (fun T' => T'.card < K)).card : ℕ) : ℝ) ≤ ((MobPlan.Nstar x κ θ c : ℝ) + 1) ^ K := by
      exact_mod_cast h1
    exact le_trans h2 hP'x.2.2.1
  -- the covering
  have hcov : ∀ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
      Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) < K),
      ∃ T' ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
        (fun T' => T'.card < K),
        ∀ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'), ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν := by
    intro n hn
    have hv := (Finset.mem_filter.mp hn).2
    obtain ⟨T', hT'K, hT'⟩ := hMS.2.1 x κ θ c K _ hv
    refine ⟨T', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hT'K⟩, ?_⟩
    intro q hq
    exact not_dvd_of_toNat (hT' q hq)
  have hg0 : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n + Cof2.Lw w n := fun n =>
    add_nonneg ArithmeticFunction.vonMangoldt_nonneg (Lw_nonneg w n)
  -- exponents
  have hstep4 : L ^ (ε / 2) * Mb ≤ ((|CA| + |CB|) * (|CP| + 1) + 1) * y * L ^ (-γ0 + ε) := by
    have e1 : L ^ (ε / 2) * L ^ (-γ0 + ε / 2) = L ^ (-γ0 + ε) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have e2 : L ^ (ε / 2) * L ^ (-1 : ℝ) ≤ L ^ (-γ0 + ε) := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have e2' : (|CA| + |CB|) * y * (L ^ (ε / 2) * L ^ (-1 : ℝ)) ≤ (|CA| + |CB|) * y * L ^ (-γ0 + ε) :=
      mul_le_mul_of_nonneg_left e2 (mul_nonneg hAB0 hy0)
    calc L ^ (ε / 2) * Mb
        = (|CA| + |CB|) * |CP| * y * (L ^ (ε / 2) * L ^ (-γ0 + ε / 2)) +
          (|CA| + |CB|) * y * (L ^ (ε / 2) * L ^ (-1 : ℝ)) + L ^ (ε / 2) * E := by
          rw [hMb]; ring
      _ = (|CA| + |CB|) * |CP| * y * L ^ (-γ0 + ε) +
          (|CA| + |CB|) * y * (L ^ (ε / 2) * L ^ (-1 : ℝ)) + L ^ (ε / 2) * E := by
          rw [e1]
      _ ≤ (|CA| + |CB|) * |CP| * y * L ^ (-γ0 + ε) +
          (|CA| + |CB|) * y * L ^ (-γ0 + ε) + y * L ^ (-γ0 + ε) := by
          linarith [e2', hkey]
      _ = ((|CA| + |CB|) * (|CP| + 1) + 1) * y * L ^ (-γ0 + ε) := by ring
  calc ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
          Amp.varpi (MobPlan.bands x κ θ c) (((fa : ℤ) * (n : ℤ) + ν).toNat) < K),
          (ArithmeticFunction.vonMangoldt n + Cof2.Lw w n)
      ≤ ∑ T' ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
            (fun T' => T'.card < K),
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ =>
            ∀ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'), ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν),
            (ArithmeticFunction.vonMangoldt n + Cof2.Lw w n) :=
        sum_le_sum_cover _ _ _ (fun T' n => ∀ q ∈ MobPlan.bandPrimes x κ θ c (Finset.univ \ T'),
            ¬ (q : ℤ) ∣ (fa : ℤ) * (n : ℤ) + ν)
          (fun n => ArithmeticFunction.vonMangoldt n + Cof2.Lw w n) hg0 (Finset.filter_subset _ _) hcov
    _ ≤ ∑ T' ∈ (Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
            (fun T' => T'.card < K), Mb := Finset.sum_le_sum hstep2
    _ = ((((Finset.univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
            (fun T' => T'.card < K)).card : ℕ) : ℝ) * Mb := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L ^ (ε / 2) * Mb := mul_le_mul_of_nonneg_right hScard hMb0
    _ ≤ ((|CA| + |CB|) * (|CP| + 1) + 1) * y * L ^ (-γ0 + ε) := hstep4

end UnmarkedBoundDraft
