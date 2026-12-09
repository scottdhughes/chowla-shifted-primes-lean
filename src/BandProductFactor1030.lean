import BandProductCount1030

noncomputable section
open scoped BigOperators
namespace BandPort1030.FactorLocal

theorem width_pos (c κ L : ℝ) (hc : 1 < c) (hL : 1 ≤ L) (i : ℕ) :
    0 < width c κ L i := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < 8 * c := by linarith
  exact mul_pos (Real.rpow_pos_of_pos hL0 κ) (pow_pos ha0 i)

theorem width_le (c κ L : ℝ) (hc : 1 < c) (hL : 1 ≤ L)
    (i j : ℕ) (hij : i ≤ j) : width c κ L i ≤ width c κ L j := by
  have hL0 : 0 < L := by linarith
  have ha1 : 1 ≤ 8 * c := by linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hij)
    (Real.rpow_pos_of_pos hL0 κ).le

theorem band_gap (c κ L : ℝ) (hc : 1 < c) (hL : 1 ≤ L)
    (i j : ℕ) (hij : i < j) : c * width c κ L i < width c κ L j := by
  have hw := width_pos c κ L hc hL i
  have hc0 : 0 < c := by linarith
  calc
    _ < width c κ L (i + 1) := by rw [Core.width_succ]; nlinarith
    _ ≤ width c κ L j := width_le c κ L hc hL (i+1) j (by omega)

theorem bands_disjoint (c κ L : ℝ) (hc : 1 < c) (hL : 1 ≤ L)
    (i j : ℕ) (hij : i ≠ j) :
    Disjoint (primes c (width c κ L i)) (primes c (width c κ L j)) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hi := (Core.mem_primes c (width c κ L i) p).mp hpi
  have hj := (Core.mem_primes c (width c κ L j) p).mp hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have he := Real.exp_lt_exp.mpr (band_gap c κ L hc hL i j hlt)
    linarith [hi.2.2, hj.2.1]
  · have he := Real.exp_lt_exp.mpr (band_gap c κ L hc hL j i hgt)
    linarith [hj.2.2, hi.2.1]

theorem factorization : FactorizationStatement := by
  intro c κ L hc hκ hL I r
  have hdis : (↑I : Set ℕ).PairwiseDisjoint (fun i => primes c (width c κ L i)) := by
    intro i hi j hj hij
    exact bands_disjoint c κ L hc hL i j hij
  exact Finset.prod_biUnion hdis

end BandPort1030.FactorLocal
