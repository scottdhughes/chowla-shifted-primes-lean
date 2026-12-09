import LocalCheck3
import LocalCheck4
/-! Local check (not a submission): full proofs of seven MobPins statements as frozen. -/
namespace LocalAll
open ArithmeticFunction Finset

theorem multD_mu : Mob.MultD (fun n : ℕ => ((moebius n : ℤ) : ℂ)) := by
  refine ⟨by simp, fun m n h => ?_, fun n => ?_⟩
  · simp [isMultiplicative_moebius.map_mul_of_coprime h]
  · rcases moebius_eq_or n with h | h | h <;> simp [h]

theorem multD_liouville : Mob.MultD (fun n : ℕ => ((liouville n : ℤ) : ℂ)) := by
  refine ⟨?_, fun m n _ => ?_, fun n => ?_⟩
  · simp [liouville_apply one_ne_zero]
  · simp [liouville_apply_mul]
  · by_cases hn : n = 0
    · simp [hn]
    · simp [liouville_apply hn]

theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]; norm_num

theorem pinMultD : MobPins.MultDMuLiouville := by
  refine ⟨multD_mu, multD_liouville, fun p hp => ⟨by simp [moebius_apply_prime hp], by simp [liouville_prime hp]⟩,
    ?_, ?_, by simp, by simp⟩
  · have : ¬ Squarefree 4 := by
      intro h
      have := h 2 ⟨1, by norm_num⟩
      exact absurd this (by decide)
    simp [moebius_eq_zero_of_not_squarefree this]
  · rw [liouville_apply (by norm_num)]
    have : cardFactors 4 = 2 := by
      rw [show (4:ℕ) = 2 ^ 2 by norm_num, cardFactors_apply_prime_pow Nat.prime_two]
    simp [this]

theorem pinAtInt : MobPins.AtIntPin := by
  refine ⟨fun f m hm => ?_, fun f m hm => ?_, fun f n hn => ?_, fun f => ⟨?_, ?_, ?_⟩⟩
  · simp [Mob.atInt, not_lt.2 hm]
  · simp [Mob.atInt, hm]
  · simp only [Mob.atInt]
    rw [if_pos (by omega)]
    simp
  · simp [Mob.atInt]
  · simp [Mob.atInt]
  · simp [Mob.atInt]

theorem pinV3 : MobPins.VThreeV3 := Iff.rfl

theorem pinMobTypeMultD : MobPins.MobTypeMultD := LocalMT.mobTypeMultD multD_mu

theorem pinMobTypeScale : MobPins.MobTypeScale := by
  intro η κ δ hκ0 hκη hη1 hδ
  obtain ⟨L1, hL11, hL⟩ := LocalMS.scale η κ δ hκ0 hκη hη1 hδ
  refine ⟨Real.exp L1, fun x hx x' hx' => ?_⟩
  have hLx : L1 ≤ Real.log x := by
    rw [← Real.log_exp L1]; exact Real.log_le_log (Real.exp_pos _) hx
  have hcmp : Real.exp (Real.log x ^ (1 - η)) ≤ Real.exp (Real.log x' ^ (1 - κ)) :=
    Real.exp_le_exp.2 (hL _ hLx _ hx')
  exact ⟨hcmp, fun g hg hp => pinMobTypeMultD x' κ g hg (fun p hpp hlt => hp p hpp (lt_of_le_of_lt hcmp hlt))⟩

theorem pinMuMuTwo : MobPins.MuMuTwo := by
  have hsum : ∀ x : ℝ,
      ∑ n ∈ Icc 1 ⌊x⌋₊,
          Mob.atInt (fun n : ℕ => ((moebius n : ℤ) : ℂ)) (((1 : ℕ) : ℤ) * (n : ℤ) + 0) *
            Mob.atInt (fun n : ℕ => ((moebius n : ℤ) : ℂ)) (((1 : ℕ) : ℤ) * (n : ℤ) + 2) =
        (((∑ n ∈ Icc 1 ⌊x⌋₊, moebius n * moebius (n + 2) : ℤ)) : ℂ) := by
    intro x
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    have h1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hpos1 : (0 : ℤ) < 1 * (n : ℤ) + 0 := by omega
    have hpos2 : (0 : ℤ) < 1 * (n : ℤ) + 2 := by omega
    have e1 : (1 * (n : ℤ) + 0).toNat = n := by omega
    have e2 : (1 * (n : ℤ) + 2).toNat = n + 2 := by omega
    simp only [Mob.atInt, hpos1, hpos2, if_true, e1, e2]
  refine ⟨hsum, ?_⟩
  intro hB η h0 h1
  obtain ⟨C, x0, hC⟩ := hB η 1 1 0 2 h0 h1 le_rfl le_rfl (by norm_num)
  refine ⟨C, x0, fun x hx => ?_⟩
  have := hC x hx _ _ multD_mu multD_mu (fun p hp _ => by simp [moebius_apply_prime hp])
  rw [hsum x] at this
  rwa [Complex.norm_intCast] at this

theorem pinLiveFun : MobPins.LiveFun := by
  refine ⟨⟨by norm_num, by norm_num, le_rfl, by norm_num⟩, multD_mu, multD_liouville,
    ⟨rfl, fun _ _ _ => by simp, fun _ => by simp⟩, fun q χ => ⟨by simp, fun m n _ => by simp,
    fun n => DirichletCharacter.norm_le_one χ _⟩, fun x η p hp _ =>
    ⟨by simp [moebius_apply_prime hp], by simp [liouville_prime hp]⟩⟩

end LocalAll
