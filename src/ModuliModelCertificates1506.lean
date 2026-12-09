import Mathlib
namespace ModuliModelCertificates1506

theorem slice_lower (c T X err : Real) (hX : c*T/8 <= X) (he : err <= c*T/32) :
    c*T/32 <= X/2-err := by
  have cert : X/2-err-c*T/32 = (X-c*T/8)/2 + (c*T/32-err) := by ring
  linarith

theorem normalize (u v c r Y : Real) (hu : u > 0) (hv : v > 0) :
    2*(u*v)*(c*r/(64*v)*Y*u^(-1 : Int)) = c*Y*r/32 := by
  simp only [zpow_neg_one]
  field_simp [ne_of_gt hu, ne_of_gt hv]
  ring

end ModuliModelCertificates1506
