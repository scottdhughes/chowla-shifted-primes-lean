import Moduli2Plan
import Moduli2Tuple

/-! Bridge from the literal interval sieve to frozen intermediate (i). -/
namespace Moduli2OneTuple1523

lemma model_eq {B x : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    Moduli2Tuple.model B x a = Moduli2Plan.modelSum B x a := by
  simpa [Moduli2Plan.modelSum, Moduli2Plan.hPrimes,
    Moduli2Plan.shift, Moduli2Tuple.shift] using
    (Moduli2Tuple.model_eq_bounded (B := B) hx ha)

/-- The exact frozen Prop, with no premise beyond its four named inputs. -/
theorem main : Moduli2Plan.OneTuple := by
  intro hAP hLower hDy hBand κ hκ B N
  obtain ⟨m, X0, hm, hbound⟩ :=
    Moduli2Tuple.lower_normalized hAP hLower hDy hBand N hκ B
  refine ⟨m, max X0 0, hm, ?_⟩
  intro x hx a
  have hx0 : 0 ≤ x := (le_max_right X0 0).trans hx
  have hb := hbound x ((le_max_left X0 0).trans hx) a
  rw [model_eq hx0 (Moduli2Tuple.tuple_bounds a).1] at hb
  exact hb

end Moduli2OneTuple1523
