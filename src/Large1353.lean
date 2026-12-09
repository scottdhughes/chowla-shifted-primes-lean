import DkPlan

namespace Large1353
open Finset
noncomputable def d (k N : ℕ) : ℝ := ((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) N : ℕ)
noncomputable def cnt (P : ℕ) (E : ℝ) (n : ℕ) : ℝ :=
  ((P.divisors.filter (fun e => e ∣ n ∧ E < (e : ℝ))).card : ℝ)
noncomputable def cntZ (P : ℕ) (E : ℝ) (m : ℤ) : ℝ :=
  ((P.divisors.filter (fun e : ℕ => (e : ℤ) ∣ m ∧ E < (e : ℝ))).card : ℝ)

lemma norm_dk (k N : ℕ) : ‖Titch.dk k N‖ = d k N := by
  simp [Titch.dk, d]

lemma shift_data (h : ℤ) (x : ℝ) (hx : 1 ≤ x) (habs : (h.natAbs : ℝ) ≤ x)
    (N : ℕ) (hN : N ∈ DkPlan.Ival x h) :
    1 ≤ N ∧ 0 < (N : ℤ) - h ∧ ((N : ℤ) - h).toNat ∈ Icc 1 ⌊x⌋₊ ∧
      N ∈ Icc 1 ⌊2*x⌋₊ := by
  have hm := mem_Ioc.mp hN
  have hn : 1 ≤ N := by omega
  have hz : 0 < (N : ℤ) - h := by omega
  have hu : (N : ℤ) ≤ (⌊x⌋₊ : ℤ) + h := by omega
  have ht : ((N : ℤ) - h).toNat ∈ Icc 1 ⌊x⌋₊ := by
    simp only [mem_Icc]; constructor <;> omega
  have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcast : (N : ℝ) ≤ (⌊x⌋₊ : ℝ) + (h : ℝ) := by exact_mod_cast hu
  have hh : (h : ℝ) ≤ (h.natAbs : ℝ) := by
    simpa using (le_abs_self (h : ℝ))
  exact ⟨hn, hz, ht, mem_Icc.mpr ⟨hn, Nat.le_floor (by linarith)⟩⟩

lemma cntZ_eq (P : ℕ) (E : ℝ) (m : ℤ) (hm : 0 ≤ m) :
    cntZ P E m = cnt P E m.toNat := by
  unfold cntZ cnt
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext e
  simp only [mem_filter]
  have hd : (e : ℤ) ∣ m ↔ e ∣ m.toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hm]
  rw [hd]

lemma norm_large (k : ℕ) (h : ℤ) (x w E : ℝ) :
    ‖∑ e ∈ (DkPlan.Pw w h).divisors.filter (fun e : ℕ => E < (e : ℝ)),
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.Ae k h x e‖ ≤
    ∑ N ∈ DkPlan.Ival x h, d k N * cntZ (DkPlan.Pw w h) E ((N : ℤ)-h) := by
  classical
  let s := (DkPlan.Pw w h).divisors.filter (fun e : ℕ => E < (e : ℝ))
  have hmu (e : ℕ) : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_intCast, ← Int.cast_abs, Int.cast_le, Int.cast_one] using
      (show (|ArithmeticFunction.moebius e| : ℝ) ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e))
  calc
    _ ≤ ∑ e ∈ s, ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) * DkPlan.Ae k h x e‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ s, ∑ N ∈ DkPlan.Ival x h,
        if (e : ℤ) ∣ (N : ℤ)-h then d k N else 0 := by
      apply sum_le_sum
      intro e he
      calc
        _ ≤ ‖DkPlan.Ae k h x e‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hmu e)
        _ ≤ ∑ N ∈ (DkPlan.Ival x h).filter (fun N : ℕ => Nat.Coprime N h.natAbs ∧ (e : ℤ) ∣ (N : ℤ)-h), ‖Titch.dk k N‖ := norm_sum_le _ _
        _ ≤ _ := by
          rw [sum_filter]
          apply sum_le_sum
          intro N hN
          rw [norm_dk]
          split_ifs <;> simp_all [d]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro N hN
      unfold cntZ
      rw [mul_comm, ← nsmul_eq_mul]
      rw [← sum_const]
      rw [sum_filter]
      rw [sum_filter]
      apply sum_congr rfl
      intro e he
      split_ifs <;> simp_all

lemma moment_interval (hm : DkModel.DkMoment) (k : ℕ) (hk : 1 ≤ k)
    (h : ℤ) (x : ℝ) (hx : 1 ≤ x) (habs : (h.natAbs : ℝ) ≤ x) :
    ∑ N ∈ DkPlan.Ival x h, d k N ^ 2 ≤ 2*x*(1+Real.log (2*x))^(k^2-1) := by
  have ht : ∑ N ∈ DkPlan.Ival x h, d k N ^ 2 ≤
      ∑ N ∈ Icc 1 ⌊2*x⌋₊, d k N ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro N hN; exact (shift_data h x hx habs N hN).2.2.2
    · intros; positivity
  refine ht.trans ((hm k ⌊2*x⌋₊ hk).trans ?_)
  have hf : (⌊2*x⌋₊ : ℝ) ≤ 2*x := Nat.floor_le (by linarith)
  have hone : 1 ≤ ⌊2*x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hpos : (0 : ℝ) < ⌊2*x⌋₊ := by exact_mod_cast (by omega : 0 < ⌊2*x⌋₊)
  apply mul_le_mul hf
  · apply pow_le_pow_left₀
    · have := Real.log_nonneg (show (1:ℝ) ≤ ⌊2*x⌋₊ by exact_mod_cast hone); linarith
    · exact add_le_add_right (Real.log_le_log hpos hf) 1
  · positivity
  · linarith

lemma count_interval (hR : DkPlan.Rankin) (hr : DkModel.RecipAbs) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (h : ℤ) (x w E : ℝ), h ≠ 0 → 1 ≤ x →
      (h.natAbs : ℝ) ≤ x → 2 ≤ w → 1 ≤ E →
      ∑ N ∈ DkPlan.Ival x h, cntZ (DkPlan.Pw w h) E ((N : ℤ)-h)^2 ≤
      R*x*Real.log w^7*E^(-(1/Real.log w)) := by
  classical
  obtain ⟨R, hR⟩ := hR hr
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro h x w E hh hx habs hw hE
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, cnt (DkPlan.Pw w h) E n ^ 2 := by
      apply sum_le_sum_of_injOn (fun N : ℕ => ((N : ℤ)-h).toNat)
      · intro N hN M hM he
        have h1 := (shift_data h x hx habs N hN).2.1
        have h2 := (shift_data h x hx habs M hM).2.1
        change ((N : ℤ)-h).toNat = ((M : ℤ)-h).toNat at he
        have hez := congrArg (fun n : ℕ => (n : ℤ)) he
        rw [Int.toNat_of_nonneg (le_of_lt h1), Int.toNat_of_nonneg (le_of_lt h2)] at hez
        omega
      · intro n hn
        obtain ⟨N,hN,rfl⟩ := mem_image.mp hn
        exact (shift_data h x hx habs N hN).2.2.1
      · intro N hN
        rw [cntZ_eq _ _ _ (le_of_lt (shift_data h x hx habs N hN).2.1)]
      · intros; positivity
    _ ≤ R*x*Real.log w^7*E^(-(1/Real.log w)) := hR h x w E hh hx hw hE
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        · exact pow_nonneg (Real.log_nonneg (by linarith)) _
      · positivity

lemma sqrt_power (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a^n) = a ^ ((n : ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  ring

lemma sqrt_decay (k : ℕ) (hk : 1 ≤ k) (x w : ℝ) (hx : 1 ≤ x) (hw : 2 ≤ w) :
    Real.sqrt (DkPlan.E0 k x ^ (-(1/Real.log w))) =
      Real.exp (-Real.log x / (8*(k : ℝ)*Real.log w)) := by
  have xp : 0 < x := by linarith
  have kp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have wp : 0 < Real.log w := Real.log_pos (by linarith)
  unfold DkPlan.E0
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.rpow_nonneg (le_of_lt xp) _),
    Real.rpow_def_of_pos (Real.rpow_pos_of_pos xp _), Real.log_rpow xp]
  congr 1
  field_simp
  <;> ring

lemma sqrt_bound_form (R : ℝ) (hR : 0 ≤ R) (k : ℕ) (hk : 1 ≤ k)
    (x w : ℝ) (hx : 1 ≤ x) (hw : 2 ≤ w) :
    Real.sqrt (2*x*(1+Real.log (2*x))^(k^2-1)) *
      Real.sqrt (R*x*Real.log w^7*DkPlan.E0 k x^(-(1/Real.log w))) =
    (Real.sqrt 2 * Real.sqrt R) * x *
      (1+Real.log (2*x))^(((k : ℝ)^2-1)/2) *
      Real.log w^((7 : ℝ)/2) * Real.exp (-Real.log x/(8*(k : ℝ)*Real.log w)) := by
  have x0 : 0 ≤ x := by linarith
  have a0 : 0 ≤ 1+Real.log (2*x) := by
    have := Real.log_nonneg (show 1 ≤ 2*x by linarith); linarith
  have t0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*x), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    sqrt_power _ a0, Real.sqrt_mul (by positivity : 0 ≤ R*x*Real.log w^7),
    Real.sqrt_mul (by positivity : 0 ≤ R*x), Real.sqrt_mul hR,
    sqrt_power _ t0, sqrt_decay k hk x w hx hw]
  have hc : ((k^2-1 : ℕ) : ℝ) = (k : ℝ)^2-1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ k^2)]
    push_cast
    rfl
  rw [hc]
  calc
    _ = (Real.sqrt 2 * Real.sqrt R) * (Real.sqrt x * Real.sqrt x) *
      (1+Real.log (2*x))^(((k : ℝ)^2-1)/2) *
      Real.log w^((7 : ℝ)/2) * Real.exp (-Real.log x/(8*(k : ℝ)*Real.log w)) := by norm_num; ring
    _ = _ := by rw [Real.mul_self_sqrt x0]

theorem large_of (hRankin : DkPlan.Rankin) : DkPlan.Large := by
  intro hr hm k h hk hh
  obtain ⟨R, hR0, hR⟩ := count_interval hRankin hr
  refine ⟨Real.sqrt 2 * Real.sqrt R, max 1 (h.natAbs : ℝ), ?_⟩
  intro x w hx hw hhw
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have habs : (h.natAbs : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hE : 1 ≤ DkPlan.E0 k x := by
    unfold DkPlan.E0
    exact Real.one_le_rpow hx1 (by positivity)
  calc
    _ ≤ ∑ N ∈ DkPlan.Ival x h, d k N * cntZ (DkPlan.Pw w h) (DkPlan.E0 k x) ((N : ℤ)-h) :=
      norm_large k h x w (DkPlan.E0 k x)
    _ ≤ Real.sqrt (∑ N ∈ DkPlan.Ival x h, d k N^2) *
      Real.sqrt (∑ N ∈ DkPlan.Ival x h, cntZ (DkPlan.Pw w h) (DkPlan.E0 k x) ((N : ℤ)-h)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (2*x*(1+Real.log (2*x))^(k^2-1)) *
      Real.sqrt (R*x*Real.log w^7*DkPlan.E0 k x^(-(1/Real.log w))) := by
      apply mul_le_mul
      · exact Real.sqrt_le_sqrt (moment_interval hm k hk h x hx1 habs)
      · exact Real.sqrt_le_sqrt (hR h x w (DkPlan.E0 k x) hh hx1 habs hw hE)
      · positivity
      · positivity
    _ = _ := sqrt_bound_form R hR0 k hk x w hx1 hw

end Large1353
