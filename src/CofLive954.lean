import CofPins

/-! Band-only proof for the frozen CofPins.Live, adapted in a fresh namespace from the
band construction and Bertrand lemmas of EngLive853. No alpha/beta construction.
The source statement and full 29-file closure remain byte for byte unchanged. -/
namespace CofLive954

open Filter Topology Dirty

private def rootPosition : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau, Count.e1]

private def rootCompanion : Count.CompanionChoice rootPosition where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    norm_num [Count.det, Count.e1]

noncomputable def bandWidth (c F x : ℝ) (i : ℕ) : ℝ :=
  (8 * c) ^ i * F * Real.log (Real.log x)

noncomputable def bandData (K0 : ℕ) (c F x : ℝ) : Data where
  K := K0
  J := 0
  band := fun i => (Finset.range (⌊Real.exp (c * bandWidth c F x i)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp (bandWidth c F x i) < (p : ℝ))
  w := fun i => bandWidth c F x i
  ρ := 0
  Zz := rootPosition
  W := rootCompanion

/-- Real form of Bertrand, including the floor boundary M=1. -/
lemma realBertrand (M : ℝ) (hM : 1 ≤ M) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ (p : ℝ) ≤ 2 * M := by
  have h0 : ⌊M⌋₊ ≠ 0 := (Nat.floor_pos.mpr hM).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊M⌋₊ h0
  refine ⟨p, hp, ?_, ?_⟩
  · have h1 : M < ⌊M⌋₊ + 1 := Nat.lt_floor_add_one M
    have h2 : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hlt
    push_cast at h2
    linarith
  · have h1 : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le (by linarith)
    have h2 : (p : ℝ) ≤ ((2 * ⌊M⌋₊ : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at h2
    linarith

lemma nonemptyBand (c w : ℝ) (hc : 2 ≤ c) (hw : 1 ≤ w) :
    ((Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))).Nonempty := by
  have he1 : (1 : ℝ) ≤ Real.exp w := Real.one_le_exp (by linarith)
  obtain ⟨p, hp, hlo, hhi⟩ := realBertrand (Real.exp w) he1
  have heq : Real.exp (c * w) = Real.exp w * Real.exp ((c - 1) * w) := by
    rw [← Real.exp_add]
    ring_nf
  have hfactor : (2 : ℝ) ≤ Real.exp ((c - 1) * w) := by
    have harg : (1 : ℝ) ≤ (c - 1) * w := by nlinarith
    have hexp := Real.exp_le_exp.mpr harg
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  have hupper : (p : ℝ) ≤ Real.exp (c * w) := by
    rw [heq]
    nlinarith [Real.exp_pos w]
  have hfloor : p ≤ ⌊Real.exp (c * w)⌋₊ := Nat.le_floor hupper
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hlo⟩⟩

/-- Stronger than Live: no kappa or admissibility inequality, and K0=0 is allowed. -/
theorem bandsExist (K0 : ℕ) (c θ Cflat : ℝ) (hc : 2 ≤ c) (hθ : 0 < θ) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∃ X : Data, X.K = K0 ∧
        (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
        (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
        (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) ∧
        (∀ i : Fin X.K, (X.band i).Nonempty) := by
  let F : ℝ := max Cflat 1
  have hF : 1 ≤ F := le_max_right _ _
  have hCF : Cflat ≤ F := le_max_left _ _
  have hc0 : 0 < c := by linarith
  have hF0 : 0 < F := by linarith
  have hApos : 0 < c * (8 * c) ^ K0 * F := by positivity
  have ev1 : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)
  have ev2 : ∀ᶠ x : ℝ in atTop,
      ‖Real.log (Real.log x)‖ ≤ (c * (8 * c) ^ K0 * F)⁻¹ * ‖Real.log x ^ θ‖ :=
    ((isLittleO_log_rpow_atTop hθ).comp_tendsto Real.tendsto_log_atTop).def
      (inv_pos.mpr hApos)
  apply Filter.eventually_atTop.mp
  filter_upwards [ev1, ev2] with x h1 h2
  have hLpos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) h1
  have hlogL : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogL0 : 0 ≤ Real.log (Real.log x) := by linarith
  have hLθ : 0 ≤ Real.log x ^ θ := Real.rpow_nonneg hLpos.le θ
  have hAlog : c * (8 * c) ^ K0 * F * Real.log (Real.log x) ≤ Real.log x ^ θ := by
    rw [Real.norm_of_nonneg hlogL0, Real.norm_of_nonneg hLθ] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 hApos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul] at hmul
  refine ⟨bandData K0 c F x, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro i j hij
    show 8 * c * bandWidth c F x i ≤ bandWidth c F x j
    unfold bandWidth
    rw [← hij, pow_succ]
    apply le_of_eq
    ring
  · intro i
    show Cflat * Real.log (Real.log x) ≤ bandWidth c F x i
    have h8c : (1 : ℝ) ≤ (8 * c) ^ (i : ℕ) := one_le_pow₀ (by linarith)
    have hnn : 0 ≤ F * Real.log (Real.log x) := mul_nonneg hF0.le hlogL0
    calc Cflat * Real.log (Real.log x) ≤ F * Real.log (Real.log x) :=
          mul_le_mul_of_nonneg_right hCF hlogL0
      _ ≤ bandWidth c F x i := by unfold bandWidth; nlinarith
  · intro i
    show c * bandWidth c F x i ≤ Real.log x ^ θ
    unfold bandWidth
    have hi : (8 * c) ^ (i : ℕ) ≤ (8 * c) ^ K0 :=
      pow_le_pow_right₀ (by linarith) (le_of_lt (show (i : ℕ) < K0 from i.isLt))
    have hnn : 0 ≤ c * F * Real.log (Real.log x) :=
      mul_nonneg (mul_nonneg hc0.le hF0.le) hlogL0
    calc c * ((8 * c) ^ (i : ℕ) * F * Real.log (Real.log x))
        = (8 * c) ^ (i : ℕ) * (c * F * Real.log (Real.log x)) := by ring
      _ ≤ (8 * c) ^ K0 * (c * F * Real.log (Real.log x)) :=
        mul_le_mul_of_nonneg_right hi hnn
      _ = c * (8 * c) ^ K0 * F * Real.log (Real.log x) := by ring
      _ ≤ Real.log x ^ θ := hAlog
  · intro i
    show ((bandData K0 c F x).band i).Nonempty
    have hw1 : 1 ≤ bandWidth c F x i := by
      unfold bandWidth
      have h8c : (1 : ℝ) ≤ (8 * c) ^ (i : ℕ) := one_le_pow₀ (by linarith)
      have hprod : 1 ≤ F * Real.log (Real.log x) := by nlinarith
      nlinarith
    exact nonemptyBand c (bandWidth c F x i) hc hw1

theorem live : CofPins.Live := by
  intro c κ θ hc _hκ hθ _hadm K0 _hK0 Cflat
  obtain ⟨x0, hx0⟩ := bandsExist K0 c θ Cflat hc hθ
  refine ⟨x0, ?_⟩
  intro x hx
  obtain ⟨X, hK, hb, hs, hlo, hhi, hne⟩ := hx0 x hx
  refine ⟨X, hK, hb, hs, hlo, hhi, ?_⟩
  intro i
  obtain ⟨p, hp⟩ := hne i
  refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
  rw [hb i] at hp
  exact (Finset.mem_filter.mp hp).2.1

end CofLive954
