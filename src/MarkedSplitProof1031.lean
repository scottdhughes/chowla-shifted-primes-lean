import MobPlan

/-!
# Local proof of the frozen `MobPlan.MarkedSplit` (node n102), unit

Fresh namespace `Opus1031Marked`. Imports the frozen `MobPlan` by name; no definition is restated.

Key fact (`coprime_prod_iff`): for a family `B` of sets of primes and the marked set
`M = {i | 1 ≤ ω_i(N)}`, `Coprime N (∏_{p ∈ ⋃_{i ∈ W} B i} p) ↔ Disjoint W M` (also at `N = 0`).
(a) Then the inner sum over `U ⊆ T'` is `[M ⊆ T'] ∑_{U ⊆ T' \ M} (-1)^{|U|} = [M ⊆ T'] [T' ⊆ M] = [T' = M]`,
 and the outer sum is `[|M| < K] = [ϖ(N) < K]`.
(b) `T' = M`.
(c) `#{t ⊆ s : |t| < K} + |s|^K ≤ (|s|+1)^K` by induction on `K` (with `C(n,K) ≤ n^K`); `C(n,K) ≤ (n+1)^K`;
 `∑_{|T'|<K} 2^{|T'|} ≤ 2^K #{|T'| < K}`.
(d) `g_W` is multiplicative in the disc; a prime `p > exp(L^θ)` is not a band prime, because
 `i < N_*` forces `c w_{i+1} ≤ L^θ` (the set defining `N_*` is down-closed, `x > 1`, `c ≥ 1`).
-/

namespace Opus1031Marked

open Finset

/-! ### The marked set and coprimality -/

lemma omega_eq_zero_iff {n : ℕ} (B : Fin n → Finset ℕ) (i : Fin n) (N : ℕ) :
    Amp.omega B i N = 0 ↔ ∀ p ∈ B i, ¬ p ∣ N := by
  unfold Amp.omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

lemma coprime_prod_iff {n : ℕ} (B : Fin n → Finset ℕ) (hB : ∀ i, ∀ p ∈ B i, p.Prime)
    (W : Finset (Fin n)) (N : ℕ) :
    Nat.Coprime N (∏ p ∈ W.biUnion B, p) ↔
      Disjoint W (Finset.univ.filter (fun i => 1 ≤ Amp.omega B i N)) := by
  rw [Nat.coprime_prod_right_iff, Finset.disjoint_left]
  constructor
  · intro h i hiW hiM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiM
    have hne : Amp.omega B i N ≠ 0 := by omega
    rw [Ne, omega_eq_zero_iff] at hne
    push Not at hne
    obtain ⟨p, hp, hpN⟩ := hne
    have hc := h p (Finset.mem_biUnion.mpr ⟨i, hiW, hp⟩)
    exact (Nat.Prime.coprime_iff_not_dvd (hB i p hp)).mp hc.symm hpN
  · intro h p hp
    obtain ⟨i, hiW, hpi⟩ := Finset.mem_biUnion.mp hp
    have hiM := h hiW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hiM
    have h0 : Amp.omega B i N = 0 := by omega
    rw [omega_eq_zero_iff] at h0
    exact ((Nat.Prime.coprime_iff_not_dvd (hB i p hpi)).mpr (h0 p hpi)).symm

/-! ### (a) the signed expansion -/

theorem partA {n : ℕ} (B : Fin n → Finset ℕ) (hB : ∀ i, ∀ p ∈ B i, p.Prime) (K N : ℕ) :
    (if Amp.varpi B N < K then (1 : ℤ) else 0) =
      ∑ T' ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T' => T'.card < K),
        ∑ U ∈ T'.powerset, (-1 : ℤ) ^ U.card *
          (if Nat.Coprime N (∏ p ∈ (U ∪ (Finset.univ \ T')).biUnion B, p) then 1 else 0) := by
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin n), M = Finset.univ.filter (fun i => 1 ≤ Amp.omega B i N) :=
    ⟨_, rfl⟩
  have hvarpi : Amp.varpi B N = M.card := by rw [hM]; rfl
  have inner : ∀ T' : Finset (Fin n),
      ∑ U ∈ T'.powerset, (-1 : ℤ) ^ U.card *
          (if Nat.Coprime N (∏ p ∈ (U ∪ (Finset.univ \ T')).biUnion B, p) then 1 else 0)
        = if T' = M then 1 else 0 := by
    intro T'
    have hcop : ∀ U : Finset (Fin n),
        Nat.Coprime N (∏ p ∈ (U ∪ (Finset.univ \ T')).biUnion B, p) ↔
          Disjoint U M ∧ Disjoint (Finset.univ \ T') M := by
      intro U
      rw [coprime_prod_iff B hB, ← hM, Finset.disjoint_union_left]
    by_cases hMT : M ⊆ T'
    · have hc : Disjoint (Finset.univ \ T') M := by
        rw [Finset.disjoint_left]
        intro i hi hiM
        rw [Finset.mem_sdiff] at hi
        exact hi.2 (hMT hiM)
      have step1 : ∀ U ∈ T'.powerset, (-1 : ℤ) ^ U.card *
          (if Nat.Coprime N (∏ p ∈ (U ∪ (Finset.univ \ T')).biUnion B, p) then 1 else 0)
            = if Disjoint U M then (-1 : ℤ) ^ U.card else 0 := by
        intro U _
        by_cases hU : Disjoint U M
        · have : Nat.Coprime N (∏ p ∈ (U ∪ (Finset.univ \ T')).biUnion B, p) :=
            (hcop U).mpr ⟨hU, hc⟩
          rw [ite_eq_left this, ite_eq_left hU, mul_one]
        · have : ¬ Nat.Coprime N (∏ p ∈ (U ∪ (Finset.univ \ T')).biUnion B, p) :=
            fun h => hU ((hcop U).mp h).1
          rw [ite_eq_right this, ite_eq_right hU, mul_zero]
      rw [Finset.sum_congr rfl step1, ← Finset.sum_filter]
      have hfil : T'.powerset.filter (fun U => Disjoint U M) = (T' \ M).powerset := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
      rw [hfil, Finset.sum_powerset_neg_one_pow_card]
      have hiff : T' \ M = ∅ ↔ T' = M := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        constructor
        · intro h
          exact Finset.Subset.antisymm h hMT
        · intro h
          rw [h]
      by_cases hTM : T' = M
      · rw [ite_eq_left (hiff.mpr hTM), ite_eq_left hTM]
      · rw [ite_eq_right (fun h => hTM (hiff.mp h)), ite_eq_right hTM]
    · have hc : ¬ Disjoint (Finset.univ \ T') M := by
        intro hd
        apply hMT
        intro i hiM
        by_contra hiT
        exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT⟩) hiM
      have step0 : ∀ U ∈ T'.powerset, (-1 : ℤ) ^ U.card *
          (if Nat.Coprime N (∏ p ∈ (U ∪ (Finset.univ \ T')).biUnion B, p) then 1 else 0) = 0 := by
        intro U _
        have : ¬ Nat.Coprime N (∏ p ∈ (U ∪ (Finset.univ \ T')).biUnion B, p) :=
          fun h => hc ((hcop U).mp h).2
        rw [ite_eq_right this, mul_zero]
      rw [Finset.sum_congr rfl step0, Finset.sum_const_zero]
      have hTM : ¬ T' = M := by
        intro h
        apply hMT
        rw [h]
      rw [ite_eq_right hTM]
  rw [Finset.sum_congr rfl (fun T' _ => inner T'), Finset.sum_ite_eq']
  have hmem : M ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T' => T'.card < K) ↔
      M.card < K := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  by_cases hK : M.card < K
  · rw [ite_eq_left (hmem.mpr hK), ite_eq_left (by rw [hvarpi]; exact hK)]
  · rw [ite_eq_right (fun h => hK (hmem.mp h)), ite_eq_right (by rw [hvarpi]; exact hK)]

/-! ### (b) the covering -/

theorem partB {n : ℕ} (B : Fin n → Finset ℕ) (K N : ℕ) (h : Amp.varpi B N < K) :
    ∃ T' : Finset (Fin n), T'.card < K ∧ ∀ p ∈ (Finset.univ \ T').biUnion B, ¬ p ∣ N := by
  refine ⟨Finset.univ.filter (fun i => 1 ≤ Amp.omega B i N), h, ?_⟩
  intro p hp
  obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le] at hi
  have h0 : Amp.omega B i N = 0 := by omega
  exact (omega_eq_zero_iff B i N).mp h0 p hpi

/-! ### (c) the numbers of sets -/

lemma card_filter_lt_add_pow {α : Type*} [DecidableEq α] (s : Finset α) (K : ℕ) :
    (s.powerset.filter (fun t => t.card < K)).card + s.card ^ K ≤ (s.card + 1) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsub : s.powerset.filter (fun t => t.card < K + 1) ⊆
        s.powerset.filter (fun t => t.card < K) ∪ s.powersetCard K := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_powerset] at ht
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht.2 with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨ht.1, h⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (s.powerset.filter (fun t => t.card < K)) (s.powersetCard K)
    rw [Finset.card_powersetCard] at h2
    have h3 : s.card.choose K ≤ s.card ^ K := Nat.choose_le_pow _ _
    have h4 : s.card ^ K ≤ (s.card + 1) ^ K := Nat.pow_le_pow_left (Nat.le_succ _) K
    have h5 : s.card ^ K * s.card ≤ (s.card + 1) ^ K * s.card := Nat.mul_le_mul_right _ h4
    have h6 : (s.card + 1) ^ (K + 1) = (s.card + 1) ^ K * s.card + (s.card + 1) ^ K := by ring
    have h7 : s.card ^ (K + 1) = s.card ^ K * s.card := pow_succ _ _
    rw [h6, h7]
    omega

theorem partC (n K : ℕ) :
    ((Finset.univ : Finset (Fin n)).powerset.filter (fun T' => T'.card < K)).card ≤ (n + 1) ^ K ∧
    ((Finset.univ : Finset (Fin n)).powersetCard K).card ≤ (n + 1) ^ K ∧
    ∑ T' ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T' => T'.card < K),
        T'.powerset.card ≤ (2 * n + 2) ^ K := by
  have hu : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hc1 : ((Finset.univ : Finset (Fin n)).powerset.filter (fun T' => T'.card < K)).card ≤
      (n + 1) ^ K := by
    have := card_filter_lt_add_pow (Finset.univ : Finset (Fin n)) K
    rw [hu] at this
    exact (Nat.le_add_right _ _).trans this
  refine ⟨hc1, ?_, ?_⟩
  · rw [Finset.card_powersetCard, hu]
    exact (Nat.choose_le_pow n K).trans (Nat.pow_le_pow_left (Nat.le_succ n) K)
  · calc ∑ T' ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T' => T'.card < K),
            T'.powerset.card
          ≤ ∑ T' ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T' => T'.card < K), 2 ^ K := by
            apply Finset.sum_le_sum
            intro T' hT'
            rw [Finset.card_powerset]
            exact Nat.pow_le_pow_right (by norm_num) (le_of_lt (Finset.mem_filter.mp hT').2)
      _ = ((Finset.univ : Finset (Fin n)).powerset.filter (fun T' => T'.card < K)).card * 2 ^ K := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n + 1) ^ K * 2 ^ K := Nat.mul_le_mul_right _ hc1
      _ = (2 * n + 2) ^ K := by
            rw [← mul_pow]
            congr 1
            ring

/-! ### (d) `g_W` -/

lemma bands_prime (x κ θ c : ℝ) :
    ∀ i : Fin (MobPlan.Nstar x κ θ c), ∀ p ∈ MobPlan.bands x κ θ c i, p.Prime := by
  intro i p hp
  unfold MobPlan.bands MobPlan.band at hp
  exact (Finset.mem_filter.mp hp).2.1

lemma cbw_mono (x κ c : ℝ) (hx : 1 < x) (hc : 1 ≤ c) {i j : ℕ} (hij : i ≤ j) :
    c * MobPlan.bw x κ c i ≤ c * MobPlan.bw x κ c j := by
  unfold MobPlan.bw
  have hL : 0 < Real.log x := Real.log_pos hx
  have hLk : 0 < Real.log x ^ κ := Real.rpow_pos_of_pos hL κ
  have h8 : 1 ≤ 8 * c := by linarith
  have hp : (8 * c) ^ i ≤ (8 * c) ^ j := pow_le_pow_right₀ h8 hij
  have hc0 : 0 ≤ c := by linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hLk.le) hc0

lemma lt_Nstar (x κ θ c : ℝ) (hx : 1 < x) (hc : 1 ≤ c) (i : ℕ) (hi : i < MobPlan.Nstar x κ θ c) :
    c * MobPlan.bw x κ c i ≤ Real.log x ^ θ := by
  by_contra hcon
  push Not at hcon
  have hsub : {j : ℕ | c * MobPlan.bw x κ c j ≤ Real.log x ^ θ} ⊆ ((Finset.range i : Finset ℕ) : Set ℕ) := by
    intro j hj
    simp only [Set.mem_ofPred_eq] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hji
    push Not at hji
    have := cbw_mono x κ c hx hc hji
    linarith
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_range] at hle
  unfold MobPlan.Nstar at hi
  omega

theorem partD (x κ θ c : ℝ) (W : Finset (Fin (MobPlan.Nstar x κ θ c))) (f : ℕ → ℂ)
    (hx : 1 < x) (hc : 1 ≤ c) (hf : Mob.MultD f) :
    Mob.MultD (MobPlan.gW f (MobPlan.PiW x κ θ c W)) ∧
      ∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ θ) < (p : ℝ) →
        MobPlan.gW f (MobPlan.PiW x κ θ c W) p = f p := by
  obtain ⟨hf1, hfmul, hfnorm⟩ := hf
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · unfold MobPlan.gW
      rw [ite_eq_left (Nat.coprime_one_left _), hf1]
    · intro a b hab
      unfold MobPlan.gW
      by_cases ha : Nat.Coprime a (MobPlan.PiW x κ θ c W)
      · by_cases hb : Nat.Coprime b (MobPlan.PiW x κ θ c W)
        · have hab' : Nat.Coprime (a * b) (MobPlan.PiW x κ θ c W) := Nat.Coprime.mul_left ha hb
          rw [ite_eq_left hab', ite_eq_left ha, ite_eq_left hb, hfmul a b hab]
        · have hab' : ¬ Nat.Coprime (a * b) (MobPlan.PiW x κ θ c W) :=
            fun h => hb (Nat.Coprime.coprime_mul_left h)
          rw [ite_eq_right hab', ite_eq_right hb, mul_zero]
      · have hab' : ¬ Nat.Coprime (a * b) (MobPlan.PiW x κ θ c W) :=
          fun h => ha (Nat.Coprime.coprime_mul_right h)
        rw [ite_eq_right hab', ite_eq_right ha, zero_mul]
    · intro m
      unfold MobPlan.gW
      split_ifs
      · exact hfnorm m
      · simp
  · intro p hp hpx
    have hcop : Nat.Coprime p (MobPlan.PiW x κ θ c W) := by
      unfold MobPlan.PiW
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      unfold MobPlan.bandPrimes at hq
      obtain ⟨i, _, hqi⟩ := Finset.mem_biUnion.mp hq
      have hqi' : q ∈ MobPlan.band x κ c (i : ℕ) := hqi
      unfold MobPlan.band at hqi'
      rw [Finset.mem_filter, Finset.mem_range] at hqi'
      obtain ⟨hqlt, hqprime, _⟩ := hqi'
      have hqle : (q : ℝ) ≤ Real.exp (c * MobPlan.bw x κ c i) := by
        have h1 : q ≤ ⌊Real.exp (c * MobPlan.bw x κ c i)⌋₊ := Nat.lt_succ_iff.mp hqlt
        exact (Nat.le_floor_iff (Real.exp_pos _).le).mp h1
      have hbw := lt_Nstar x κ θ c hx hc i i.isLt
      have hexp : Real.exp (c * MobPlan.bw x κ c i) ≤ Real.exp (Real.log x ^ θ) :=
        Real.exp_le_exp.mpr hbw
      have hqp : (q : ℝ) < p := by linarith
      have hne : p ≠ q := by
        intro h
        rw [h] at hqp
        exact lt_irrefl _ hqp
      exact (Nat.coprime_primes hp hqprime).mpr hne
    unfold MobPlan.gW
    rw [ite_eq_left hcop]

/-! ### Assembly -/

theorem markedSplit : MobPlan.MarkedSplit := by
  unfold MobPlan.MarkedSplit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x κ θ c K N
    exact partA (MobPlan.bands x κ θ c) (bands_prime x κ θ c) K N
  · intro x κ θ c K N h
    exact partB (MobPlan.bands x κ θ c) K N h
  · intro x κ θ c K
    exact partC (MobPlan.Nstar x κ θ c) K
  · intro x κ θ c W f hx _ hc hf
    exact partD x κ θ c W f hx hc hf

end Opus1031Marked
