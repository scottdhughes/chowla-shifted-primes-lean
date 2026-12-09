import CofTIIArith
import CofTIISum
import Blk991

/-!
Bundle for n87: AssembleTII.lean with the four CofTIIBlock hypotheses replaced by
the theorems of Blk991 (the gate job cannot import CofTIIBlock). The assembly of `CofPlan.TypeIITerm` from the pieces of
the split, `CofPlan.CutOff` (n110), `CofPlan.BandShiu` (n85) and `CofPlan.RoughIdentity` (n76).
One `EngineBody` call at `(c, κ, θ, A+8, 3A+24, 2fa)`; `CutOff` at `(B, C) = (2A+20, A+8)` once per block.
-/

namespace Asm991

open Dirty EngineEnd ArcsAL Finset CofTII

theorem typeII_of
    (hDT : CofTII.DivisorTail) (hBT : CofTII.BandTail)
    (hGF : CofTII.GridFacts) (hPC : CofTII.ProductCoefficient)
    (hDH : CofTII.DyadicHypSum)
    (hES : CofTII.EventualSmooth) (hCS : CofTII.CoefSupport)
    (hCut : CofPlan.CutOff) (hBS : CofPlan.BandShiu) (hRI : CofPlan.RoughIdentity) :
    CofPlan.TypeIITerm := by
  have hAA := Blk991.alphaAdm
  have hBH := Blk991.betaHyp
  have hCF := Blk991.cellFit
  have hCL := Blk991.ceilLedger
  intro hEB hS c κ θ A fa hc hκ hθ hθκ hA hfa
  have hθ1 : θ < 1 := by linarith
  have hκ1 : κ < 1 := by linarith
  have hfaR : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
  obtain ⟨K0, hK0, Cf0, hEng⟩ := hEB c κ θ (A + 8) (3 * A + 24) (2 * (fa : ℝ)) hc hκ hθ hθκ
    (by linarith) (by linarith) (by linarith)
  refine ⟨K0, hK0, max 1 Cf0, ?_⟩
  intro Cflat hCflat ν hν
  have hCf1 : 1 ≤ Cflat := le_trans (le_max_left _ _) hCflat
  have hCfE : Cf0 ≤ Cflat := le_trans (le_max_right _ _) hCflat
  have hCfpos : 0 < Cflat := by linarith
  obtain ⟨Ch, xh, hEngB⟩ := hEng Cflat hCfE ν hν
  obtain ⟨Ct, xt, hCt0, hTail⟩ := hBT hBS hS c θ (A + 8) K0 fa hc hθ hθ1 hfa Cflat hCfpos ν hν
  obtain ⟨Cc, xc, hCutB⟩ := hCut hS c θ (2 * A + 20) (A + 8) K0 fa hc hθ hθ1 (by linarith)
    (by linarith) hfa Cflat hCfpos ν hν
  obtain ⟨xs, hxs⟩ := hES κ fa hκ1 hfa
  refine ⟨Ct + Hfa fa ^ 2 * max Cc 0 + 2 * Hfa fa ^ 2 * max Ch 0,
    max (max (max xh xt) (max xc xs)) (|(ν : ℝ)| + 1), ?_⟩
  intro x hx X hXK ξ γ g0 hBand hξ hγ hg0
  have hx' := hx
  rw [max_le_iff, max_le_iff, max_le_iff, max_le_iff] at hx'
  obtain ⟨⟨⟨hxh, hxt⟩, hxc, hxs'⟩, hxν⟩ := hx'
  obtain ⟨hxe, _hfaZ, hsm⟩ := hxs x hxs'
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx1 : 1 < x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hL0 : 0 < Real.log x := by linarith
  have hH : 0 < Real.log x ^ (A + 8) := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hb1, hb2, hb3, hb4⟩ := id hBand
  -- unit bounds
  have hGs : ∀ S, ‖Gs x fa g0 S‖ ≤ 1 := by
    intro S; unfold Gs; split_ifs
    · exact hg0 _
    · simp
  have hGam : ∀ h : ℤ, ‖Gam γ h‖ ≤ 1 := by
    intro h; unfold Gam; split_ifs
    · exact hγ _
    · simp
  -- step 1: the divisor cut, paid by BandTail
  have htail : ‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c3 x κ g0) -
      CofPlan.Sfa X ξ γ fa ν x (c3H x κ (Real.log x ^ (A + 8)) g0)‖ ≤
      Ct * x * Real.log x ^ (7 - (A + 8)) := by
    refine hTail x hxt X hXK ξ γ _ _ hBand hξ hγ ?_
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.1 hn).1; omega
    exact hDT hRI x κ _ g0 n hH hn1 hg0
  -- step 2: the cut coefficient as a sum of HypSum over the blocks
  have hfaxν : 0 ≤ (fa : ℝ) * x + (ν : ℝ) := by
    have h1 : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
    have h2 : x ≤ (fa : ℝ) * x := by nlinarith
    linarith
  have hCS' := hCS hRI x κ (Real.log x ^ (A + 8)) fa g0
  have hid : CofPlan.Sfa X ξ γ fa ν x (c3H x κ (Real.log x ^ (A + 8)) g0) =
      ∑ ij ∈ gR x fa, CofPlan.HypSum X ν (gM x ij.1) (gM x ij.2) ((fa : ℝ) * x) (Gam γ) ξ
        (dmask (gM x ij.1) (aZ x κ (Gs x fa g0))) (dmask (gM x ij.2) (bZ x κ (Real.log x ^ (A + 8)))) := by
    rw [← hDH X ξ γ ν fa x (aZ x κ (Gs x fa g0)) (bZ x κ (Real.log x ^ (A + 8))) hxe hfa hfaxν
      hCS'.1 hCS'.2]
    unfold CofPlan.Sfa
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.1 hn).1; omega
    rw [hPC x κ _ fa n g0 hfa hn1 hsm]
    congr 1
  -- step 3: one block
  have hGF' := hGF x fa hxe hfa
  have hHf0 : 0 ≤ Hfa fa := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlf : 0 ≤ Real.log (2 * (fa : ℝ)) := Real.log_nonneg (by linarith)
    unfold Hfa
    have := div_nonneg (add_nonneg hlf (by norm_num : (0 : ℝ) ≤ 3 / 5)) hl2.le
    linarith
  have hCL' := hCL A (Real.log x) Ct (max Cc 0) (max Ch 0) (Hfa fa) (gR x fa).card hA hL1 hCt0
    (le_max_right _ _) (le_max_right _ _) hHf0 hGF'.1
  have hJ : 1 ≤ ⌈Real.log x ^ (2 * A + 20)⌉₊ := hCL'.1
  have hx16 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
  have hblock : ∀ ij ∈ gR x fa,
      ‖CofPlan.HypSum X ν (gM x ij.1) (gM x ij.2) ((fa : ℝ) * x) (Gam γ) ξ
        (dmask (gM x ij.1) (aZ x κ (Gs x fa g0))) (dmask (gM x ij.2) (bZ x κ (Real.log x ^ (A + 8))))‖ ≤
      max Cc 0 * x * Real.log x ^ (A + 8 + 8 - (2 * A + 20)) +
        (⌈Real.log x ^ (2 * A + 20)⌉₊ : ℝ) * (max Ch 0 * x * Real.log x ^ (-(3 * A + 24))) := by
    intro ij hij
    obtain ⟨hMi, hMj, hMM⟩ := hGF'.2.1 ij hij
    have hMi1 : 1 ≤ gM x ij.1 := le_trans hx16 hMi
    have hMj1 : 1 ≤ gM x ij.2 := le_trans hx16 hMj
    have hMi0 : 0 < gM x ij.1 := by linarith
    have hMj0 : 0 < gM x ij.2 := by linarith
    have hα := hAA x κ (gM x ij.1) (Gs x fa g0) hx1.le hMi0 hGs
    have hβ := hBH hRI x κ (gM x ij.2) (A + 8) hx1 hMj0
    have hαsupp : ∀ m : ℤ, dmask (gM x ij.1) (aZ x κ (Gs x fa g0)) m ≠ 0 →
        gM x ij.1 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * gM x ij.1 := by
      intro m hm
      unfold dmask at hm
      split_ifs at hm with h
      · exact h
      · exact absurd rfl hm
    have hcut := hCutB x hxc X hXK (gM x ij.1) (gM x ij.2) (Gam γ) ξ
      (dmask (gM x ij.1) (aZ x κ (Gs x fa g0))) (dmask (gM x ij.2) (bZ x κ (Real.log x ^ (A + 8))))
      hBand hMi1 hMj1 hGam hξ hαsupp (fun k hk => ⟨(hβ.1 k hk).1, (hβ.1 k hk).2.1⟩) hα.2 hβ.2
    have hcut' := le_trans hcut
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cc 0) hx0)
        (Real.rpow_nonneg hL0.le _))
    have heng : ∀ j ∈ range ⌈Real.log x ^ (2 * A + 20)⌉₊,
        ‖EngineAsm.EngSum X ν (gM x ij.1) (gM x ij.2) (Gam γ) ξ
          (CofPlan.cellA (gM x ij.1) ⌈Real.log x ^ (2 * A + 20)⌉₊ j
            (dmask (gM x ij.1) (aZ x κ (Gs x fa g0))))
          (CofPlan.cellB (gM x ij.1) ((fa : ℝ) * x) ⌈Real.log x ^ (2 * A + 20)⌉₊ j
            (dmask (gM x ij.2) (bZ x κ (Real.log x ^ (A + 8)))))‖ ≤
        max Ch 0 * x * Real.log x ^ (-(3 * A + 24)) := by
      intro j hj
      have hcf := hCF x κ (gM x ij.1) (gM x ij.2) ((fa : ℝ) * x) (A + 8)
        ⌈Real.log x ^ (2 * A + 20)⌉₊ j _ _ hMi0 hJ (Finset.mem_range.1 hj) hα.1
        (fun k hk => ⟨(hβ.1 k hk).1, (hβ.1 k hk).2.1, (hβ.1 k hk).2.2.2⟩) hβ.2
      have he := hEngB x hxh X hXK (gM x ij.1) (gM x ij.2) (Gam γ) ξ _ _ hb1 hb2 hb3 hb4 hMi hMj hMM
        hGam hξ hcf.1 hcf.2.1 hcf.2.2
      exact le_trans he
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Ch 0) hx0)
          (Real.rpow_nonneg hL0.le _))
    calc _ = ‖(CofPlan.HypSum X ν (gM x ij.1) (gM x ij.2) ((fa : ℝ) * x) (Gam γ) ξ
            (dmask (gM x ij.1) (aZ x κ (Gs x fa g0))) (dmask (gM x ij.2) (bZ x κ (Real.log x ^ (A + 8)))) -
          ∑ j ∈ range ⌈Real.log x ^ (2 * A + 20)⌉₊,
            EngineAsm.EngSum X ν (gM x ij.1) (gM x ij.2) (Gam γ) ξ
              (CofPlan.cellA (gM x ij.1) ⌈Real.log x ^ (2 * A + 20)⌉₊ j
                (dmask (gM x ij.1) (aZ x κ (Gs x fa g0))))
              (CofPlan.cellB (gM x ij.1) ((fa : ℝ) * x) ⌈Real.log x ^ (2 * A + 20)⌉₊ j
                (dmask (gM x ij.2) (bZ x κ (Real.log x ^ (A + 8)))))) +
          ∑ j ∈ range ⌈Real.log x ^ (2 * A + 20)⌉₊,
            EngineAsm.EngSum X ν (gM x ij.1) (gM x ij.2) (Gam γ) ξ
              (CofPlan.cellA (gM x ij.1) ⌈Real.log x ^ (2 * A + 20)⌉₊ j
                (dmask (gM x ij.1) (aZ x κ (Gs x fa g0))))
              (CofPlan.cellB (gM x ij.1) ((fa : ℝ) * x) ⌈Real.log x ^ (2 * A + 20)⌉₊ j
                (dmask (gM x ij.2) (bZ x κ (Real.log x ^ (A + 8)))))‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hcut' (norm_sum_le _ _)
      _ ≤ _ := by
          gcongr
          refine le_trans (Finset.sum_le_sum heng) ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- step 4: sum over the blocks and the ledger
  have hsumB := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hblock)
  rw [Finset.sum_const, nsmul_eq_mul] at hsumB
  have hled := hCL'.2.2
  calc ‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c3 x κ g0)‖
      = ‖(CofPlan.Sfa X ξ γ fa ν x (CofPlan.c3 x κ g0) -
          CofPlan.Sfa X ξ γ fa ν x (c3H x κ (Real.log x ^ (A + 8)) g0)) +
          CofPlan.Sfa X ξ γ fa ν x (c3H x κ (Real.log x ^ (A + 8)) g0)‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ Ct * x * Real.log x ^ (7 - (A + 8)) +
        ((gR x fa).card : ℝ) * (max Cc 0 * x * Real.log x ^ (A + 8 + 8 - (2 * A + 20)) +
          (⌈Real.log x ^ (2 * A + 20)⌉₊ : ℝ) * (max Ch 0 * x * Real.log x ^ (-(3 * A + 24)))) := by
        exact add_le_add htail (by rw [hid]; exact hsumB)
    _ = x * (Ct * Real.log x ^ (7 - (A + 8)) +
          ((gR x fa).card : ℝ) * max Cc 0 * Real.log x ^ (A + 8 + 8 - (2 * A + 20)) +
          ((gR x fa).card : ℝ) * (⌈Real.log x ^ (2 * A + 20)⌉₊ : ℝ) * max Ch 0 *
            Real.log x ^ (-(3 * A + 24))) := by ring
    _ ≤ x * ((Ct + Hfa fa ^ 2 * max Cc 0 + 2 * Hfa fa ^ 2 * max Ch 0) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hled hx0
    _ = _ := by ring


end Asm991
