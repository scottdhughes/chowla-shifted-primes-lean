import Par2Plan
import RoughExtras1564

namespace Par2RoughWrap1573

/-- Required intermediate (i), consuming the explicit prework without new inputs. -/
theorem roughCount : Par2Plan.RoughCount := by
  classical
  intro hBV hLower hUpper hBand ν hν he
  obtain ⟨C, x1, _hC, h⟩ :=
    RoughExtras1564.rough_count_explicit hBV hLower hUpper hBand ν hν he
  refine ⟨C, x1, ?_⟩
  intro x hx Z hZ hZhi
  have hg : Par2Plan.dens ν =
      (fun q : ℕ => if (q : ℤ) ∣ ν then (0 : ℝ) else 1 / ((q : ℝ) - 1)) := by
    funext q
    by_cases hq : (q : ℤ) ∣ ν <;> simp [Par2Plan.dens, hq]
  dsimp only [Par2Plan.R, Par2Plan.PP, Par2Plan.shiftNat, Par2Plan.V, Par2Plan.zc]
  rw [hg]
  exact h x hx Z hZ hZhi

end Par2RoughWrap1573
