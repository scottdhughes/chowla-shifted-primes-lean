import Par2Plan
import Par2NonSquare1565

/-! Local consumability check against the unchanged plan draft from graph n14.
No statement filing or stage gate submission is made by this file. -/
namespace Par2NonSqWrap1565
open Finset

lemma PP_eq (ν : ℤ) (x : ℝ) : Par2Square1565.PP ν x = Par2Plan.PP ν x := by
  classical
  ext p
  simp only [Par2Square1565.PP, Par2Plan.PP, ModuliLowAux1533.apInterval,
    mem_filter, Nat.mod_one, and_true]
  norm_cast
  simp

lemma bad_eq (ν : ℤ) (x Z : ℝ) :
    (Par2Square1565.bad ν x Z).card = Par2Plan.NSq ν Z x := by
  unfold Par2Square1565.bad Par2Plan.NSq
  rw [PP_eq]
  rfl

theorem nonSq : Par2Plan.NonSq := by
  intro hBV hUpper hBand ν hν he
  obtain ⟨C,x2,hC,h⟩ := Par2NonSquare1565.non_squarefree hBV hUpper hBand ν hν he
  refine ⟨C,x2,?_⟩
  intro x hx Z hZ hZhi
  have hb := h x hx Z hZ hZhi
  rw [bad_eq, PP_eq] at hb
  exact hb

end Par2NonSqWrap1565
