import ArithCore1590

namespace OmegaSD1590

open Finset OmegaSD OmegaSDPlan

theorem arithId (hInv : DzInv) : ArithId := by
  intro w z n
  have hi : dzAF z * dzAF (-z) = 1 := by
    ext m
    exact (hInv z m).trans (ArithmeticFunction.one_apply (x := m)).symm
  have he : dzAF z * bAF w z = aAF w z := by
    rw [bAF, mul_left_comm, hi, mul_one]
  rw [bwz_eq_bAF]
  change (dzAF z * bAF w z) n = _
  rw [he, aAF_plan]


end OmegaSD1590
