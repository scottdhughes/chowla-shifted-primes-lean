import CofTIISum

namespace F982Sum

open Dirty EngineEnd ArcsAL Finset CofTII

theorem natIntFb : NatIntFb := by
  intro X ξ γ h hh
  unfold TypeI.Fb
  refine Finset.sum_congr rfl (fun a _ => ?_)
  change (if aval a ∣ h.toNat then sig ξ (aval a) * γ (h.toNat / aval a) else 0) = _
  generalize aval a = Q
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, h = (N : ℤ) := ⟨h.toNat, (Int.toNat_of_nonneg hh.le).symm⟩
  have hN : 0 < N := by exact_mod_cast hh
  simp only [Int.toNat_natCast]
  by_cases hd : Q ∣ N
  · have hd' : (Q : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hd
    have hQ : 0 < Q := Nat.pos_of_dvd_of_pos hd hN
    have hq : 0 < N / Q := Nat.div_pos (Nat.le_of_dvd hN hd) hQ
    have hcast : ((N : ℤ) / (Q : ℤ)) = ((N / Q : ℕ) : ℤ) := by push_cast; rfl
    have hG : Gam γ ((N : ℤ) / (Q : ℤ)) = γ (N / Q) := by
      unfold Gam; rw [hcast, ite_eq_left_iff.mpr (fun h => absurd (by exact_mod_cast hq) h), Int.toNat_natCast]
    simp only [hd, hd', ite_true, hG]
  · have hd' : ¬ (Q : ℤ) ∣ (N : ℤ) := fun h' => hd (Int.natCast_dvd_natCast.mp h')
    simp only [hd, hd', ite_false]

theorem sig_norm_le (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

theorem gam_norm_le (γ : ℕ → ℂ) (hγ : ∀ t, ‖γ t‖ ≤ 1) (z : ℤ) : ‖Gam γ z‖ ≤ 1 := by
  unfold Gam; split_ifs
  · exact hγ _
  · simp

theorem fbMajorant : FbMajorant := by
  intro X ξ γ h hh hξ hγ
  rw [natIntFb X ξ γ h hh]
  unfold CofPlan.WX
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
  by_cases hd : ((aval a : ℕ) : ℤ) ∣ h
  · simp only [hd, ite_true, norm_mul]
    calc ‖sig ξ (aval a)‖ * ‖Gam γ (h / ↑(aval a))‖ ≤ 1 * 1 :=
          mul_le_mul (sig_norm_le ξ hξ _) (gam_norm_le γ hγ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp only [hd, ite_false, norm_zero, le_refl]

theorem WX_nonneg (X : Data) (N : ℤ) : 0 ≤ CofPlan.WX X N := by
  unfold CofPlan.WX
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem tailSum : TailSum := by
  intro X ξ γ fa ν x H f g hH hξ hγ hpos hfg
  unfold CofPlan.Sfa
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
  rw [← sub_mul, norm_mul]
  have h1 := fbMajorant X ξ γ _ (hpos n hn) hξ hγ
  have h2 := hfg n hn
  have hW := WX_nonneg X (↑fa * ↑n + ν)
  calc ‖f n - g n‖ * ‖TypeI.Fb X (sig ξ) γ (↑fa * ↑n + ν).toNat‖
      ≤ (↑n.divisors.card ^ 3 / H) * CofPlan.WX X (↑fa * ↑n + ν) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = ↑n.divisors.card ^ 3 * CofPlan.WX X (↑fa * ↑n + ν) / H := by ring

theorem bandTail : BandTail := by
  intro hBS hShiu c θ Cp K0 fa hc hθ hθ1 hfa Cflat hCflat ν hν
  obtain ⟨C, x0, hC⟩ := hBS hShiu c θ 1 K0 fa hc hθ hθ1 le_rfl hfa Cflat hCflat ν hν
  refine ⟨max C 0, max x0 (max (Real.exp 1) (|(ν:ℝ)| + 1)), le_max_right _ _, ?_⟩
  intro x hx X hK ξ γ f g hB hξ hγ hfg
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxν : |(ν:ℝ)| + 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have he1 : (1:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0); linarith
  have hx1 : 1 < x := lt_of_lt_of_le he1 hxe
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hHpos : 0 < Real.log x ^ Cp := Real.rpow_pos_of_pos hLpos Cp
  have hpos : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (0:ℤ) < ↑fa * ↑n + ν := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : x < (n:ℝ) := (Nat.floor_lt hxpos.le).mp hn.1
    have hfa' : (1:ℝ) ≤ fa := by exact_mod_cast hfa
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hab := neg_abs_le (ν:ℝ)
    have : (0:ℝ) < (fa:ℝ) * n + ν := by nlinarith
    exact_mod_cast this
  have hT := tailSum X ξ γ fa ν x (Real.log x ^ Cp) f g hHpos hξ hγ hpos hfg
  have h34 : x ^ (3/4:ℝ) ≤ x := by
    calc x ^ (3/4:ℝ) ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
      _ = x := Real.rpow_one x
  have hS := hC x hx0 X hK hB x x le_rfl (by linarith) h34 le_rfl
  rw [show x + x = 2 * x by ring] at hS
  refine hT.trans ?_
  rw [div_le_iff₀ hHpos]
  have h7 : 0 ≤ Real.log x ^ (7:ℝ) := Real.rpow_nonneg hLpos.le _
  calc _ ≤ C * x * Real.log x ^ (7:ℝ) := hS
    _ ≤ max C 0 * x * Real.log x ^ (7:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le) h7
    _ = max C 0 * x * Real.log x ^ ((7:ℝ) - Cp) * Real.log x ^ Cp := by
        rw [mul_assoc (max C 0 * x) (Real.log x ^ ((7:ℝ) - Cp)) (Real.log x ^ Cp),
          ← Real.rpow_add hLpos, sub_add_cancel]

theorem dyadicUnique : DyadicUnique := by
  intro U y hU hUy
  have hex : ∃ i : ℕ, y ≤ 2 * (U * (2:ℝ)^i) := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (y / U) (by norm_num : (1:ℝ) < 2)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hU] at hN
    have := pow_pos (by norm_num : (0:ℝ) < 2) N
    nlinarith
  classical
  refine ⟨Nat.find hex, ⟨?_, Nat.find_spec hex⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simpa using hUy
    · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at hmin
      have h2 : (2:ℝ) ^ (Nat.find hex) = 2 * 2 ^ (Nat.find hex - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h2]; linarith
  · intro j hj
    obtain ⟨hj1, hj2⟩ := hj
    have hij : Nat.find hex ≤ j := Nat.find_min' hex hj2
    by_contra hne
    have hlt : Nat.find hex < j := lt_of_le_of_ne hij (Ne.symm hne)
    have hp : (2:ℝ) ^ (Nat.find hex + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hlt
    have hspec := Nat.find_spec hex
    rw [pow_succ] at hp
    nlinarith

end F982Sum
