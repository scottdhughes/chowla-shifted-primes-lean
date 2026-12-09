import OmFinalPlan

/-! Proofs against the DRAFT `OmFinalPlan.lean` (node n30, sha256 aa3d6265...; not frozen): its exact `F3`,
and its exact `F9` from its `F7`. Self-contained over Mathlib and the plan file (fresh namespace `Pre1630P`;
the arguments are those of unit's `Pre1630F3`, `Pre1630F9`). NOT submitted. -/

namespace Pre1630P

open Finset

theorem dvd_iff {M e k : ℕ} (he : e < M) (hk : k < M) : M ∣ e + (M - k) ↔ e = k := by
  constructor
  · rintro ⟨c, hc⟩
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c
      · omega
      · omega
    · have : M * 2 ≤ M * c := Nat.mul_le_mul_left M h
      omega
  · intro h
    subst h
    exact ⟨1, by omega⟩

theorem orth {ζ : ℂ} {M : ℕ} (hprim : IsPrimitiveRoot ζ M) (m : ℕ) :
    ∑ j ∈ range M, (ζ ^ m) ^ j = if M ∣ m then (M : ℂ) else 0 := by
  split_ifs with hd
  · have : ζ ^ m = 1 := (hprim.pow_eq_one_iff_dvd m).2 hd
    simp [this]
  · have hne : ζ ^ m ≠ 1 := fun h => hd ((hprim.pow_eq_one_iff_dvd m).1 h)
    rw [geom_sum_eq hne]
    have : (ζ ^ m) ^ M = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    simp [this]

theorem avg (s : Finset ℕ) (a : ℕ → ℂ) (e : ℕ → ℕ) {ζ : ℂ} {M k : ℕ}
    (hprim : IsPrimitiveRoot ζ M) (hk : k < M) (he : ∀ i ∈ s, e i < M) :
    ∑ j ∈ range M, (ζ ^ (M - k)) ^ j * ∑ i ∈ s, a i * (ζ ^ j) ^ e i =
      (M : ℂ) * ∑ i ∈ s.filter (fun i => e i = k), a i := by
  have h1 : ∀ j : ℕ, (ζ ^ (M - k)) ^ j * ∑ i ∈ s, a i * (ζ ^ j) ^ e i =
      ∑ i ∈ s, a i * (ζ ^ (e i + (M - k))) ^ j := by
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    have : ζ ^ ((M - k) * j) * (a i * ζ ^ (j * e i)) = a i * (ζ ^ ((M - k) * j) * ζ ^ (j * e i)) := by ring
    rw [this, ← pow_add]
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth hprim]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : e i = k
  · rw [ite_eq_left ((dvd_iff (he i hi) hk).2 h), ite_eq_left h]
    ring
  · rw [ite_eq_right (fun hd => h ((dvd_iff (he i hi) hk).1 hd)), ite_eq_right h]
    ring

/-- The plan's `F3`, exactly. -/
theorem f3 : OmFinalPlan.F3 := by
  intro s a e B0 k hB
  classical
  set M : ℕ := s.sup e + k + 1 with hM
  have hM0 : M ≠ 0 := by omega
  have hkM : k < M := by omega
  have heM : ∀ i ∈ s, e i < M := fun i hi => by
    have := Finset.le_sup (f := e) hi
    omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M) with hζ
  have hprim : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM0
  have hnorm : ‖ζ‖ = 1 := hprim.norm'_eq_one hM0
  have hbound : ‖∑ j ∈ range M, (ζ ^ (M - k)) ^ j * ∑ i ∈ s, a i * (ζ ^ j) ^ e i‖ ≤ (M : ℝ) * B0 := by
    calc _ ≤ ∑ j ∈ range M, ‖(ζ ^ (M - k)) ^ j * ∑ i ∈ s, a i * (ζ ^ j) ^ e i‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range M, B0 := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, norm_pow, norm_pow, hnorm, one_pow, one_pow, one_mul]
          exact hB _ (by rw [norm_pow, hnorm, one_pow])
      _ = (M : ℝ) * B0 := by simp
  rw [avg s a e hprim hkM heM, norm_mul, Complex.norm_natCast] at hbound
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
  exact le_of_mul_le_mul_left hbound hMpos

theorem factUpper (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : Stirling.stirlingSeq (n + 1) ≤ Stirling.stirlingSeq 1 := by
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
    simpa using this
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h1
  have hpos : 0 < √(2 * ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by positivity
  rw [div_le_iff₀ hpos] at h1
  calc ((n + 1).factorial : ℝ)
      ≤ Real.exp 1 / √2 * (√(2 * ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1)) := h1
    _ = Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have : (0 : ℝ) < √2 := by positivity
        field_simp

theorem factLower (y : ℝ) (hy : 0 < y) (m : ℕ) (hm : 1 ≤ m) :
    Real.exp (y * ((m : ℝ) / y - (m : ℝ) / y * Real.log ((m : ℝ) / y))) / (Real.exp 1 * Real.sqrt m) ≤
      y ^ m / (m.factorial : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hα : (0 : ℝ) < (m : ℝ) / y := div_pos hm' hy
  have hexp : Real.exp (y * ((m : ℝ) / y - (m : ℝ) / y * Real.log ((m : ℝ) / y))) =
      (Real.exp 1 * y / m) ^ m := by
    have h1 : y * ((m : ℝ) / y - (m : ℝ) / y * Real.log ((m : ℝ) / y)) =
        (m : ℝ) * (1 - Real.log ((m : ℝ) / y)) := by
      field_simp
    rw [h1, Real.exp_nat_mul, Real.exp_sub, Real.exp_log hα]
    congr 1
    field_simp
  rw [hexp]
  have hF := factUpper m hm
  have hfpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hsq : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 hm'
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  calc (Real.exp 1 * y / m) ^ m / (Real.exp 1 * Real.sqrt m)
      = y ^ m / (Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m) := by
        rw [div_pow, div_pow, mul_pow]
        field_simp
    _ ≤ y ^ m / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hy.le m) hfpos hF

theorem shapeLower (x : ℝ) (hx : Real.exp 1 < x) (k : ℕ) (hk : 2 ≤ k) :
    Real.log x ^ (((k : ℝ) - 1) / Real.log (Real.log x) -
        ((k : ℝ) - 1) / Real.log (Real.log x) * Real.log (((k : ℝ) - 1) / Real.log (Real.log x))) /
      (Real.exp 1 * Real.sqrt ((k : ℝ) - 1)) ≤
    Real.log (Real.log x) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
  have hL : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])]
    exact hx
  have hy : 0 < Real.log (Real.log x) := Real.log_pos hL
  have hk1 : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h := factLower (Real.log (Real.log x)) hy (k - 1) (by omega)
  rw [hk1, Real.rpow_def_of_pos (by linarith)]
  exact h

/-- The plan's `F9`, exactly, from the plan's `F7` only (no `F0`, no `OmegaSDPlan.StirlingUpper`: Stirling's
upper bound is proved above). Constant `c = g/(6e)`, threshold `x0 = 3`. -/
theorem f9_of_f7 (h7 : OmFinalPlan.F7) : OmFinalPlan.F9 := by
  obtain ⟨⟨C, g, hg, hG⟩, hΓ⟩ := h7
  intro a b ha hab hb
  refine ⟨g / (6 * Real.exp 1), 3, by positivity, ?_⟩
  intro x hx k hk1 hk2
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hxe : Real.exp 1 < x := lt_of_lt_of_le he3 hx
  have hx0 : 0 < x := by linarith [Real.exp_pos 1]
  have hL1 : 1 < Real.log x := by rw [Real.lt_log_iff_exp_lt hx0]; exact hxe
  have hL0 : 0 < Real.log x := by linarith
  have hy : 0 < Real.log (Real.log x) := Real.log_pos hL1
  have hal : OmFinalPlan.al k x = ((k : ℝ) - 1) / Real.log (Real.log x) := rfl
  rw [hal] at hk1 hk2 ⊢
  set y := Real.log (Real.log x) with hydef
  set L := Real.log x with hLdef
  set α := ((k : ℝ) - 1) / y with hαdef
  have hα0 : 0 < α := lt_of_lt_of_le ha hk1
  have hα3 : α < 3 := lt_of_le_of_lt hk2 hb
  have hky : (k : ℝ) - 1 = α * y := by rw [hαdef, div_mul_cancel₀ _ hy.ne']
  have hkpos : 0 < (k : ℝ) - 1 := by rw [hky]; exact mul_pos hα0 hy
  have hk2' : 2 ≤ k := by
    have h1 : (1 : ℝ) < k := by linarith
    have : 1 < k := by exact_mod_cast h1
    omega
  have hS := shapeLower x hxe k hk2'
  obtain ⟨hGg, -⟩ := hG α hα0.le hα3
  obtain ⟨hΓ0, hΓ6⟩ := hΓ α hα0.le hα3.le
  have hsq : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt (3 * y + 1) := by
    apply Real.sqrt_le_sqrt
    rw [hky]
    nlinarith
  have hsq0 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.2 hkpos
  set s := α - α * Real.log α with hsdef
  have hY : L ^ s / (Real.exp 1 * Real.sqrt (3 * y + 1)) ≤ y ^ (k - 1) / ((k - 1).factorial : ℝ) := by
    refine le_trans ?_ hS
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) (by positivity)
      (mul_le_mul_of_nonneg_left hsq (Real.exp_pos 1).le)
  have hGpos : 0 < OmFinal.G α := lt_of_lt_of_le hg hGg
  have hGΓ : g / 6 ≤ OmFinal.G α / Real.Gamma (1 + α) := by
    rw [div_le_div_iff₀ (by norm_num) hΓ0]
    nlinarith
  have hQ : L ^ (-1 - OmFinalPlan.Qf α) = L ^ s / L ^ 2 := by
    have : -1 - OmFinalPlan.Qf α = s - 2 := by
      simp only [OmFinalPlan.Qf, hsdef]; ring
    rw [this, Real.rpow_sub hL0, Real.rpow_two]
  have hYnn : 0 ≤ y ^ (k - 1) / ((k - 1).factorial : ℝ) := by positivity
  calc g / (6 * Real.exp 1) * x * L ^ (-1 - OmFinalPlan.Qf α) / Real.sqrt (3 * y + 1)
      = x / L ^ 2 * (L ^ s / (Real.exp 1 * Real.sqrt (3 * y + 1)) * (g / 6)) := by
        rw [hQ]
        field_simp
    _ ≤ x / L ^ 2 * (y ^ (k - 1) / ((k - 1).factorial : ℝ) * (OmFinal.G α / Real.Gamma (1 + α))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hY hGΓ (by positivity) hYnn
    _ = OmFinal.mainX k x := rfl

/-! ## (F2) dyadic tiling -/


/-- `g j = ⌊x/2^j⌋₊` is antitone in `j`, for every real `x`. -/
theorem g_anti (x : ℝ) : Antitone (fun j : ℕ => ⌊x / 2 ^ j⌋₊) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases le_or_gt 0 x with hx | hx
  · apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_left hx (by positivity)
    rw [pow_succ]
    have : (0 : ℝ) < 2 ^ j := by positivity
    linarith
  · have : x / 2 ^ (j + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.le (by positivity)
    rw [Nat.floor_of_nonpos this]
    exact Nat.zero_le _

theorem two_mul_floor (x : ℝ) (j : ℕ) : ⌊2 * (x / 2 ^ (j + 1))⌋₊ = ⌊x / 2 ^ j⌋₊ := by
  congr 1
  rw [pow_succ]
  field_simp

/-- The range of index `j ≥ 1` is `Ioc (g j) (g (j − 1))`. -/
theorem range_eq (x : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    Ioc ⌊x / 2 ^ j⌋₊ ⌊2 * (x / 2 ^ j)⌋₊ = Ioc ⌊x / 2 ^ j⌋₊ ⌊x / 2 ^ (j - 1)⌋₊ := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [two_mul_floor, Nat.add_sub_cancel]

theorem disj (x : ℝ) (J : ℕ) : ∀ i ∈ Icc 1 J, ∀ j ∈ Icc 1 J, i ≠ j →
    Disjoint (Ioc ⌊x / 2 ^ i⌋₊ ⌊2 * (x / 2 ^ i)⌋₊) (Ioc ⌊x / 2 ^ j⌋₊ ⌊2 * (x / 2 ^ j)⌋₊) := by
  -- the case `i < j`, then symmetry
  have key : ∀ i j : ℕ, 1 ≤ i → i < j →
      Disjoint (Ioc ⌊x / 2 ^ i⌋₊ ⌊2 * (x / 2 ^ i)⌋₊) (Ioc ⌊x / 2 ^ j⌋₊ ⌊2 * (x / 2 ^ j)⌋₊) := by
    intro i j hi hij
    rw [range_eq x i hi, range_eq x j (by omega)]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Ioc] at hn1 hn2
    have : ⌊x / 2 ^ (j - 1)⌋₊ ≤ ⌊x / 2 ^ i⌋₊ := g_anti x (show i ≤ j - 1 by omega)
    omega
  intro i hi j hj hij
  rw [Finset.mem_Icc] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j hi.1 h
  · exact (key j i hj.1 h).symm

theorem union (x : ℝ) : ∀ J : ℕ,
    (Icc 1 J).biUnion (fun j => Ioc ⌊x / 2 ^ j⌋₊ ⌊2 * (x / 2 ^ j)⌋₊) = Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊ := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
    have hI : Icc 1 (J + 1) = insert (J + 1) (Icc 1 J) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.biUnion_insert, ih, range_eq x (J + 1) (by omega), Nat.add_sub_cancel]
    have h0 : ⌊x⌋₊ = ⌊x / 2 ^ 0⌋₊ := by simp
    rw [h0]
    exact Finset.Ioc_union_Ioc_eq_Ioc (g_anti x (Nat.le_succ J)) (g_anti x (Nat.zero_le J))

/-- (F2) the dyadic tiling, stated inline (ingredient of the plan's `F5`): no hypothesis on `x` or `J`. -/
theorem dyadicTile (x : ℝ) (J : ℕ) :
    (∀ i ∈ Icc 1 J, ∀ j ∈ Icc 1 J, i ≠ j →
      Disjoint (Ioc ⌊x / 2 ^ i⌋₊ ⌊2 * (x / 2 ^ i)⌋₊) (Ioc ⌊x / 2 ^ j⌋₊ ⌊2 * (x / 2 ^ j)⌋₊)) ∧
    (Icc 1 J).biUnion (fun j => Ioc ⌊x / 2 ^ j⌋₊ ⌊2 * (x / 2 ^ j)⌋₊) = Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊ ∧
    ∀ (M : Type) [AddCommMonoid M] (f : ℕ → M),
      ∑ n ∈ Ioc ⌊x / 2 ^ J⌋₊ ⌊x⌋₊, f n = ∑ j ∈ Icc 1 J, ∑ n ∈ Ioc ⌊x / 2 ^ j⌋₊ ⌊2 * (x / 2 ^ j)⌋₊, f n := by
  refine ⟨disj x J, union x J, ?_⟩
  intro M _ f
  rw [← union x J]
  apply Finset.sum_biUnion
  intro i hi j hj hij
  exact disj x J i (Finset.mem_coe.1 hi) j (Finset.mem_coe.1 hj) hij


/-! ## (R2) pointwise -/


/-- `3/2 ≤ b^{θ}` from `(3/2)^5 ≤ b^{5θ}`, with `5θ` a natural number. -/
theorem three_halves_le (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (h : (3 / 2 : ℝ) ^ 5 ≤ b ^ n) :
    (3 / 2 : ℝ) ≤ b ^ ((n : ℝ) / 5) := by
  have hpos : 0 ≤ b ^ ((n : ℝ) / 5) := Real.rpow_nonneg hb _
  apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hpos
  rw [← Real.rpow_natCast (b ^ ((n : ℝ) / 5)) 5, ← Real.rpow_mul hb]
  have : (n : ℝ) / 5 * ((5 : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
  rw [this, Real.rpow_natCast]
  exact h

theorem base35 (p : ℕ) (hp : p.Prime) : (3 / 2 : ℝ) ≤ (p : ℝ) ^ (3 / 5 : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have := three_halves_le (p : ℝ) (by positivity) 3 (by
    calc (3 / 2 : ℝ) ^ 5 ≤ 2 ^ 3 := by norm_num
      _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3)
  simpa using this

theorem base25 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) : (3 / 2 : ℝ) ≤ (p : ℝ) ^ (2 / 5 : ℝ) := by
  have h3 : (3 : ℝ) ≤ p := by
    have := hp.two_le
    have : 3 ≤ p := by omega
    exact_mod_cast this
  have := three_halves_le (p : ℝ) (by positivity) 2 (by
    calc (3 / 2 : ℝ) ^ 5 ≤ 3 ^ 2 := by norm_num
      _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2)
  simpa using this

/-- The induction: if `3/2 ≤ p^θ` for every prime `p` with `Q p`, then `(3/2)^{Ω(N)} ≤ N^θ` for every `N ≥ 1` all of
whose prime factors satisfy `Q`. -/
theorem induct (θ : ℝ) (Q : ℕ → Prop) (hQ : ∀ p : ℕ, p.Prime → Q p → (3 / 2 : ℝ) ≤ (p : ℝ) ^ θ) :
    ∀ N : ℕ, 1 ≤ N → (∀ p : ℕ, p.Prime → p ∣ N → Q p) →
      (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors N ≤ (N : ℝ) ^ θ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN hdiv
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · have : N = 1 := by omega
      subst this
      simp
    · have hN1 : N ≠ 1 := by omega
      set p := N.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime hN1
      have hpd : p ∣ N := Nat.minFac_dvd N
      set m := N / p with hmdef
      have hNm : N = p * m := (Nat.mul_div_cancel' hpd).symm
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hNm; omega
        · exact h0
      have hmlt : m < N := by
        rw [hmdef]; exact Nat.div_lt_self (by omega) hp.one_lt
      have ihm := ih m hmlt hm1 (fun q hq hqd => hdiv q hq (hqd.trans ⟨p, by rw [hNm]; ring⟩))
      have hpQ := hQ p hp (hdiv p hp hpd)
      have hOm : ArithmeticFunction.cardFactors N = 1 + ArithmeticFunction.cardFactors m := by
        rw [hNm, ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega), ArithmeticFunction.cardFactors_apply_prime hp]
      rw [hOm, pow_add, pow_one, hNm]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul hpQ ihm (by positivity) (by positivity)

/-- (R2, pointwise) `r^{Ω(N)} ≤ N^{3/5}` for `N ≥ 1`, `≤ N^{2/5}` for odd `N`, `0 ≤ r ≤ 3/2`, stated inline
(ingredient of the plan's `R2`). -/
theorem omegaPow (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 3 / 2) (N : ℕ) (hN : 1 ≤ N) :
    r ^ ArithmeticFunction.cardFactors N ≤ (N : ℝ) ^ (3 / 5 : ℝ) ∧
    (Odd N → r ^ ArithmeticFunction.cardFactors N ≤ (N : ℝ) ^ (2 / 5 : ℝ)) := by
  have hle : r ^ ArithmeticFunction.cardFactors N ≤ (3 / 2 : ℝ) ^ ArithmeticFunction.cardFactors N :=
    pow_le_pow_left₀ hr0 hr1 _
  refine ⟨hle.trans (induct (3 / 5) (fun _ => True) (fun p hp _ => base35 p hp) N hN (fun _ _ _ => trivial)), ?_⟩
  intro hodd
  refine hle.trans (induct (2 / 5) (fun p => p ≠ 2) (fun p hp h2 => base25 p hp h2) N hN ?_)
  intro p hp hpd h2
  subst h2
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpd)


end Pre1630P
