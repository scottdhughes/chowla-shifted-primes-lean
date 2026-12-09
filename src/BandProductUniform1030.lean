import BandProductFactor1030

noncomputable section
open scoped BigOperators

namespace BandPort1030.UniformLocal

theorem width_ge_one (c κ L : ℝ) (hc : 1 < c) (hκ : 0 < κ) (hL : 1 ≤ L) (i : ℕ) :
    1 ≤ width c κ L i := by
  calc
    _ ≤ L ^ κ := Real.one_le_rpow hL hκ.le
    _ = width c κ L 0 := (Core.width_zero c κ L).symm
    _ ≤ width c κ L i := FactorLocal.width_le c κ L hc hL 0 i (Nat.zero_le i)

theorem exp_ge_two (w : ℝ) (hw : 1 ≤ w) : 2 ≤ Real.exp w := by
  have h := Real.add_one_le_exp w
  linarith

theorem exp_base (c eps : ℝ) (hc : 1 < c) (r : ℕ) :
    Real.exp (-(r : ℝ) * (Real.log c - eps)) = (Real.exp eps / c) ^ r := by
  have hc0 : 0 < c := by linarith
  rw [show -(r : ℝ) * (Real.log c - eps) = (r : ℝ) * (eps - Real.log c) by ring,
    Real.exp_nat_mul, Real.exp_sub, Real.exp_log hc0]

theorem finite_bound (c κ L eps : ℝ) (I : Finset ℕ) (r : ℕ)
    (hc : 1 < c) (hκ : 0 < κ) (hL : 1 ≤ L) (hr : r ≤ 2)
    (hV : ∀ i ∈ I, Real.log c - eps ≤ Band.Vsum c (width c κ L i)) :
    euler (r : ℝ) (bandUnion c κ L I) ≤ (Real.exp eps / c) ^ (r * I.card) := by
  rw [FactorLocal.factorization c κ L hc hκ hL I]
  have hwr : ∀ i : ℕ, (r : ℝ) ≤ Real.exp (width c κ L i) := by
    intro i
    have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    exact hr'.trans (exp_ge_two _ (width_ge_one c κ L hc hκ hL i))
  calc
    _ ≤ ∏ i ∈ I, (Real.exp eps / c) ^ r := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact (Core.one_band c (width c κ L i) (r : ℝ) (Nat.cast_nonneg r) (hwr i)).1
      · intro i hi
        rw [← exp_base c eps hc r]
        exact Core.one_band_from_lower c (width c κ L i) (r : ℝ) eps
          (Nat.cast_nonneg r) (hwr i) (hV i hi)
    _ = _ := by rw [Finset.prod_const, ← pow_mul]

theorem rpow_ge_threshold (κ L W : ℝ) (hκ : 0 < κ) (hL : 1 ≤ L)
    (hW : 1 ≤ W) (hLW : Real.exp (Real.log W / κ) ≤ L) : W ≤ L ^ κ := by
  have hL0 : 0 < L := by linarith
  have hW0 : 0 < W := by linarith
  rw [← Real.log_le_log_iff hW0 (Real.rpow_pos_of_pos hL0 κ), Real.log_rpow hL0]
  have hlog := (Real.le_log_iff_exp_le hL0).mpr hLW
  have hmul := (div_le_iff₀ hκ).mp hlog
  nlinarith

theorem uniform (hV3 : Mob.VThree) : UniformStatement := by
  intro c κ θ eps K hc hκ hκθ heps hepsb
  obtain ⟨W0, hW0⟩ := Core.vthree_lower hV3 c eps hc heps
  let W : ℝ := max 1 W0
  let B : ℝ := Real.exp ((Real.log c + ((K : ℝ) - 1) * Real.log (8 * c)) / (θ - κ))
  let L0 : ℝ := max 1 (max (Real.exp (Real.log W / κ)) B)
  refine ⟨L0, le_max_left _ _, ?_⟩
  intro L hLL0
  have hL : 1 ≤ L := (le_max_left _ _).trans hLL0
  have hLW : Real.exp (Real.log W / κ) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hLL0)
  have hLB : B ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLL0)
  have hw0 : W ≤ L ^ κ := rpow_ge_threshold κ L W hκ hL (le_max_left _ _) hLW
  have hKN : K ≤ count c κ θ L := by
    by_cases hK : K = 0
    · simp [hK]
    · exact (CountLocal.count_threshold c κ θ L hc hκθ hL K (by omega)).mpr hLB
  refine ⟨hKN, ?_⟩
  intro T hT hTK r hr
  have hr2 : r ≤ 2 := by rcases hr with rfl | rfl <;> omega
  have hV : ∀ i ∈ retained c κ θ L T,
      Real.log c - eps ≤ Band.Vsum c (width c κ L i) := by
    intro i hi
    apply hW0
    calc
      W0 ≤ W := le_max_right _ _
      _ ≤ L ^ κ := hw0
      _ = width c κ L 0 := (Core.width_zero c κ L).symm
      _ ≤ width c κ L i := FactorLocal.width_le c κ L hc hL 0 i (Nat.zero_le i)
  have hf := finite_bound c κ L eps (retained c κ θ L T) r hc hκ hL hr2 hV
  rw [Core.retained_card c κ θ L T hT] at hf
  refine ⟨hf, hf.trans ?_⟩
  have hc0 : 0 < c := by linarith
  have hbase0 : 0 ≤ Real.exp eps / c := (div_pos (Real.exp_pos eps) hc0).le
  have hbase1 : Real.exp eps / c ≤ 1 := by
    apply (div_le_one hc0).mpr
    exact ((Real.exp_le_exp.mpr hepsb.le).trans_eq (Real.exp_log hc0))
  apply pow_le_pow_of_le_one hbase0 hbase1
  exact Nat.mul_le_mul_left r (Nat.sub_le_sub_left hTK.le _)

end BandPort1030.UniformLocal
