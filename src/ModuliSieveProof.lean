import ModuliSieveSupport
import ModuliSieveDecay
import ModuliSieveCombine

namespace ModuliSieveProof
open Filter Finset ModuliPlan ModuliSieveCore ModuliSliceGeometry ModuliSieveDensity
  ModuliSieveLimits ModuliSieveSupport ModuliSieveDecay

/-- The corrected frozen sieve implication, with no hypothesis beyond its three inputs. -/
theorem sieve : ModuliPlanPatch.Sieve := by
  intro hAP hLower hDim
  obtain ⟨Ks,hKs,hDim⟩ := hDim
  intro ν hν κ hκ B N
  obtain ⟨C,hC,hRem⟩ := remainder_bound hAP (apPower Ks B κ) (apPower_pos hKs hκ B)
  let E : ℝ := 2*C*(2 : ℝ)^(2*sieveS Ks)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num) hC)
    (Real.rpow_nonneg (by norm_num) _)
  have hlarge : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ 1 ≤ Real.log x ∧ 2 ≤ W B x ∧
      max (z B x : ℝ) 2 < Real.exp (Real.log x ^ k κ) ∧
      (∀ h ∈ moduli ν N κ x, ∀ a : Prefix N κ x,
        ModuliPlanPatch.SliceFacts ν N κ x h (prefixProd N κ x a)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), bands_eventually ν B hκ,
      slice_eventually ν N hκ] with x hx hb hs
    exact ⟨hx, hb.1, hb.2.1, hb.2.2, hs⟩
  obtain ⟨xs,hxs⟩ := eventually_atTop.mp hlarge
  refine ⟨E, max xs 2, hE, le_max_right _ _, ?_⟩
  intro x hx h hh a
  obtain ⟨hx2,hL,hW,hsmall,hSlice⟩ := hxs x ((le_max_left _ _).trans hx)
  have hs := hSlice h hh a
  have hx0 : 0 ≤ x := by linarith
  have hL0 : 0 ≤ Real.log x := by linarith
  have hz : 2 ≤ (z B x : ℝ) := by
    unfold z
    push_cast
    linarith [Nat.lt_floor_add_one (W B x)]
  have hw : 0 < wLast N κ x := by
    unfold wLast w
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by positivity)
  let aa : ℕ := prefixProd N κ x a
  let XX : ℝ := X ν N κ x h aa
  let RR : ℝ := FundLemma.Rem (siftSet ν N κ x h aa) (siftWeight ν N κ x h aa)
    XX (density h ν) (z B x) (sieveD Ks B x)
  have hXX : 0 ≤ XX := X_nonneg ν N κ x h aa
  have hR0 := hRem ν N κ x h a B (sieveD Ks B x) hh hs hx0 hL0 hw hsmall
  have hR : RR ≤ E * y2 ν h aa x * Real.log x ^ (-2 : ℝ) := by
    have hbudget := ap_budget N hKs hκ hL (B := B)
    have hy2 : 0 ≤ y2 ν h aa x :=
      (le_trans (by norm_num) hs.2.1).trans (y1_le_y2 ν hs.1 (by have := (mem_moduli hh).1; omega) hx0)
    have hm := mul_le_mul_of_nonneg_left hbudget
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hy2)
    dsimp [RR, XX, aa, E]
    calc
      _ ≤ (2*C*y2 ν h (prefixProd N κ x a) x * wLast N κ x ^ (-apPower Ks B κ)) *
          (sieveD Ks B x)^(2 : ℕ) := hR0
      _ ≤ 2*C*(2 : ℝ)^(2*sieveS Ks) * y2 ν h (prefixProd N κ x a) x *
          Real.log x ^ (-2 : ℝ) := by
        nlinarith only [hm]
  have hLow := lower_half hLower hKs hz (density h ν)
    (fun q hq => density_admissible h ν (ModuliAux.mem_primesLT_iff _ q |>.mp hq).1)
    (hDim h ν (z B x) hz) (siftSet ν N κ x h aa) (siftWeight ν N κ x h aa)
    XX (fun n _ => siftWeight_nonneg ν N κ x h aa n) hXX
  have hmodel := weightedModel_eq ν N B κ x h aa (by linarith : 0 ≤ W B x)
    (fun p hp => last_shift_pos hx0 hp)
  have hc := cW_nonneg B x
  have hV := cW_mul_V B x hW h ν
  have hfinal := ModuliSieveCombine.combine XX (FundLemma.V (density h ν) (z B x))
    (cW B x) RR (FundLemma.S (siftSet ν N κ x h aa) (siftWeight ν N κ x h aa) (z B x))
    (E*y2 ν h aa x*Real.log x^(-2 : ℝ)) hc hXX hV hLow hR
  refine ⟨hs, ?_⟩
  rw [hmodel]
  change XX/2 - E*cW B x*y2 ν h aa x*Real.log x^(-2 : ℝ) ≤ _
  convert hfinal using 1 <;> ring

end ModuliSieveProof
