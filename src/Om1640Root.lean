import OmFinalPlan
import TruncPlan

/-!
# Root of `OmFinal.MainRomega` from the plan statements. NOTHING SUBMITTED.

`Om1640Root.mainRomega_of : TruncPlan.RecipAbs → OmFinalPlan.R2 → OmFinalPlan.R3 → OmFinalPlan.R3S →
OmFinalPlan.R4 → OmFinalPlan.R5 → OmFinalPlan.R6 → OmFinal.MainRomega`, the hypotheses in the order of the header
of the frozen plan file `OmFinalPlan.lean` (sha256 aa3d626587afce50...). Fresh namespace; no definitions of the plan
file or of the chain are restated.

The proof. Take `D` (Mertens, both directions), `C₂, X₂` (prime powers), `S` (the squarefull series), `C₄, X₄` (the
tail `sqf > (log X)^80`), `C₅, X₅` and `C₆, X₆` (Pollack for one `d`, after `Pollack11`), all before `X, r, w, P`.
Put `K = max(C₂+C₄, 0) e^{3D/2} + (max(C₅,0) + max(C₆,0)) max(S,0)`, `X₀ = max(X₂, X₄, X₅, X₆, 3)`.
For `X ≥ X₀`, `0 < r ≤ 3/2`, `3 ≤ w ≤ X`, `P` odd primes `≤ X`, with `T = (log X)^{r−1} e^{−rV}`:
* first sum: each term `≤` its share in [the `n` not prime] + [`n` prime, `sqf(n+2) > D₀`] + [`n` prime,
 `sqf(n+2) ≤ D₀`, `(n+2, P) = 1`]; the last is split by `d = sqf(n+2)`, which is odd (it divides the odd `n + 2`,
 `n > ⌊X⌋ ≥ 3` prime), squarefull, `1 ≤ d ≤ ⌊D₀⌋` (R3, direction `←`), and its fibre lies in the set of `R5` at
 `d`; `∑_d C₅ W(d) (X/d) T ≤ max(C₅,0) X T ∑_d W(d) d^{−19/20} ≤ max(C₅,0) max(S,0) X T` (`d^{−1} ≤ d^{−19/20}`,
 `R3S` at `M = ⌊D₀⌋`);
* second sum: the same with `R6` (`v_w ≥ 0` from the definition);
* `R2` and `R4` give `(C₂ + C₄) X/log X`, and `X/log X ≤ e^{3D/2} X T` because `V ≤ ∑_{p ≤ X} 1/p ≤ log log X + D`
 (`RecipAbs` at `y = X`, upper direction) and `rD ≤ 3D/2` (`D ≥ 0`); nothing divides by `r`.
Only the direction `d = sqf N → IsSqfull d ∧ Split d N` of `R3` is used (the fibres of `n ↦ sqf(n+2)` are disjoint by
construction), and the hypothesis `w ≤ X` of `RomegaBody` is not used.
-/

namespace Om1640Root

open Finset

/-- `v_w(N) ≥ 0` (every factor `p/(p−1)` of `c(w)` and every `1 − 1/(p−1)` is `≥ 0` at a prime `p ≥ 2`). -/
theorem vw_nonneg (ν : ℤ) (w : ℝ) (N : ℕ) : 0 ≤ SqModel.vw ν w N := by
  unfold SqModel.vw Rough.cZ
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2.two_le
      exact_mod_cast this
    apply div_nonneg <;> linarith
  · apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2.1.two_le
      exact_mod_cast this
    have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h1
    linarith

/-- `W(d) ≥ 0`. -/
theorem W_nonneg (d : ℕ) : 0 ≤ OmFinalPlan.W d := by
  unfold OmFinalPlan.W
  positivity

/-- A sum of a guarded nonnegative function is at most the three pieces [`¬A`], [`A ∧ B`], [`A ∧ ¬B ∧ guard`]. -/
theorem split3 (I : Finset ℕ) (f : ℕ → ℝ) (G A B : ℕ → Prop) [DecidablePred G] [DecidablePred A]
    [DecidablePred B] (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ I, (if G n then f n else 0) ≤
      ∑ n ∈ I.filter (fun n => ¬ A n), f n + ∑ n ∈ I.filter (fun n => A n ∧ B n), f n +
        ∑ n ∈ I.filter (fun n => A n ∧ ¬ B n ∧ G n), f n := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have h0 := hf n
  by_cases hG : G n <;> by_cases hA : A n <;> by_cases hB : B n <;> simp [hG, hA, hB, h0]

/-- The same for a filtered sum: [`A ∧ B`] + [`A ∧ ¬B ∧ guard`] when every element satisfies `A`. -/
theorem split2 (I : Finset ℕ) (f : ℕ → ℝ) (G B : ℕ → Prop) [DecidablePred G] [DecidablePred B]
    (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ I.filter G, f n ≤
      ∑ n ∈ I.filter (fun n => B n), f n + ∑ n ∈ I.filter (fun n => ¬ B n ∧ G n), f n := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have h0 := hf n
  by_cases hG : G n <;> by_cases hB : B n <;> simp [hG, hB, h0]

/-- Splitting a nonnegative sum by the fibres of `g` (all in `t`), each fibre inside a set `U d`. -/
theorem fiber_le (s t : Finset ℕ) (g : ℕ → ℕ) (f : ℕ → ℝ) (U : ℕ → Finset ℕ)
    (hmaps : ∀ n ∈ s, g n ∈ t) (hsub : ∀ d ∈ t, ∀ n ∈ s, g n = d → n ∈ U d) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ s, f n ≤ ∑ d ∈ t, ∑ n ∈ U d, f n := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro d hd
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact hsub d hd n hn.1 hn.2
  · intro n _ _
    exact hf n

/-- The sum over `d` of the Pollack bounds: `∑_d C W(d) (X/d) T ≤ max(C,0) max(S,0) X T`. -/
theorem dsum_bound (Dset : Finset ℕ) (S C X T : ℝ) (b : ℕ → ℝ) (hX : 0 ≤ X) (hT : 0 ≤ T)
    (hpos : ∀ d ∈ Dset, 1 ≤ d)
    (hS : ∑ d ∈ Dset, OmFinalPlan.W d * (d : ℝ) ^ (-(19 / 20 : ℝ)) ≤ S)
    (hb : ∀ d ∈ Dset, b d ≤ C * OmFinalPlan.W d * (X / d) * T) :
    ∑ d ∈ Dset, b d ≤ max C 0 * max S 0 * (X * T) := by
  have hm : 0 ≤ max C 0 := le_max_right _ _
  calc ∑ d ∈ Dset, b d
      ≤ ∑ d ∈ Dset, max C 0 * (X * T) * (OmFinalPlan.W d * (d : ℝ) ^ (-(19 / 20 : ℝ))) := by
        apply Finset.sum_le_sum
        intro d hd
        have hW := W_nonneg d
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hpos d hd
        have hrp : 1 / (d : ℝ) ≤ (d : ℝ) ^ (-(19 / 20 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
        have h1 : C * OmFinalPlan.W d * (X / d) * T ≤ max C 0 * OmFinalPlan.W d * (X / d) * T := by
          have hQ : 0 ≤ OmFinalPlan.W d * (X / d) * T :=
            mul_nonneg (mul_nonneg hW (div_nonneg hX (Nat.cast_nonneg d))) hT
          have := mul_le_mul_of_nonneg_right (le_max_left C 0) hQ
          calc C * OmFinalPlan.W d * (X / d) * T = C * (OmFinalPlan.W d * (X / d) * T) := by ring
            _ ≤ max C 0 * (OmFinalPlan.W d * (X / d) * T) := this
            _ = _ := by ring
        have h2 : max C 0 * OmFinalPlan.W d * (X / d) * T ≤
            max C 0 * (X * T) * (OmFinalPlan.W d * (d : ℝ) ^ (-(19 / 20 : ℝ))) := by
          have hXd : X / d ≤ X * (d : ℝ) ^ (-(19 / 20 : ℝ)) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hrp hX
          have hc : 0 ≤ max C 0 * OmFinalPlan.W d * T := mul_nonneg (mul_nonneg hm hW) hT
          calc max C 0 * OmFinalPlan.W d * (X / d) * T = (max C 0 * OmFinalPlan.W d * T) * (X / d) := by
                ring
            _ ≤ (max C 0 * OmFinalPlan.W d * T) * (X * (d : ℝ) ^ (-(19 / 20 : ℝ))) :=
                mul_le_mul_of_nonneg_left hXd hc
            _ = _ := by ring
        linarith [hb d hd]
    _ = max C 0 * (X * T) * ∑ d ∈ Dset, OmFinalPlan.W d * (d : ℝ) ^ (-(19 / 20 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ max C 0 * (X * T) * max S 0 := by
        exact mul_le_mul_of_nonneg_left (le_trans hS (le_max_left _ _)) (mul_nonneg hm (mul_nonneg hX hT))
    _ = max C 0 * max S 0 * (X * T) := by ring

/-- (R1): `X / log X ≤ e^{3D/2} X (log X)^{r−1} e^{−rV}` when `V ≤ log log X + D`, `D ≥ 0`, `0 < r ≤ 3/2`. -/
theorem r1_bound (X r V D : ℝ) (hX : 0 ≤ X) (hL : 0 < Real.log X) (hr0 : 0 < r) (hr1 : r ≤ 3 / 2)
    (hD : 0 ≤ D) (hV : V ≤ Real.log (Real.log X) + D) :
    X / Real.log X ≤ Real.exp (3 * D / 2) * (X * (Real.log X ^ (r - 1) * Real.exp (-(r * V)))) := by
  have key : 1 / Real.log X ≤ Real.exp (3 * D / 2) * (Real.log X ^ (r - 1) * Real.exp (-(r * V))) := by
    rw [Real.rpow_def_of_pos hL, ← Real.exp_add, ← Real.exp_add]
    have h1 : 1 / Real.log X = Real.exp (-(Real.log (Real.log X))) := by
      rw [Real.exp_neg, Real.exp_log hL, one_div]
    rw [h1, Real.exp_le_exp]
    have hrV : r * V ≤ r * (Real.log (Real.log X) + D) := mul_le_mul_of_nonneg_left hV hr0.le
    have hrD : r * D ≤ 3 / 2 * D := mul_le_mul_of_nonneg_right hr1 hD
    linarith
  calc X / Real.log X = X * (1 / Real.log X) := by ring
    _ ≤ X * (Real.exp (3 * D / 2) * (Real.log X ^ (r - 1) * Real.exp (-(r * V)))) :=
        mul_le_mul_of_nonneg_left key hX
    _ = _ := by ring

/-- ROOT: the seven plan statements, in the order of the plan header, give `OmFinal.MainRomega`. -/
theorem mainRomega_of (hRA : TruncPlan.RecipAbs) (h2 : OmFinalPlan.R2) (h3 : OmFinalPlan.R3)
    (h3S : OmFinalPlan.R3S) (h4 : OmFinalPlan.R4) (h5 : OmFinalPlan.R5) (h6 : OmFinalPlan.R6) :
    OmFinal.MainRomega := by
  unfold OmFinal.MainRomega OmFinal.RomegaBody
  intro hPo
  obtain ⟨D, hD⟩ := hRA
  obtain ⟨C2, X2, hC2⟩ := h2
  obtain ⟨S, hS⟩ := h3S
  obtain ⟨C4, X4, hC4⟩ := h4
  obtain ⟨C5, X5, hC5⟩ := h5 hPo
  obtain ⟨C6, X6, hC6⟩ := h6 hPo
  refine ⟨max (C2 + C4) 0 * Real.exp (3 * D / 2) + (max C5 0 + max C6 0) * max S 0,
    max (max (max X2 X4) (max X5 X6)) 3, ?_⟩
  -- `w ≤ X` is not needed; `2 < q` is passed unchanged to R5, R6; `q ≤ X` also gives `V ≤ ∑_{p ≤ X} 1/p`
  intro X hX r w hr0 hr1 hw3 _hwX P hP
  have hXs := hX
  simp only [max_le_iff] at hXs
  obtain ⟨⟨⟨hX2, hX4⟩, ⟨hX5, hX6⟩⟩, hX3⟩ := hXs
  -- basic facts
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hD0 : (0 : ℝ) ≤ Real.log X ^ (80 : ℕ) := pow_nonneg hL.le _
  have hfl : 3 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX3)
  have hDnn : 0 ≤ D := le_trans (abs_nonneg _) (hD X (by linarith))
  -- V ≤ ∑_{p ≤ X} 1/p ≤ log log X + D
  have hV : ∑ q ∈ P, (1 : ℝ) / (q : ℝ) ≤ Real.log (Real.log X) + D := by
    have hsub : P ⊆ (Icc 1 ⌊X⌋₊).filter Nat.Prime := by
      intro q hq
      obtain ⟨hqp, _, hqX⟩ := hP q hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hqp.one_lt.le, Nat.le_floor hqX⟩, hqp⟩
    have h1 : ∑ q ∈ P, (1 : ℝ) / (q : ℝ) ≤ ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    have h2 := (abs_le.mp (hD X (by linarith))).2
    linarith
  -- the common factor T = (log X)^{r-1} e^{-rV}
  have hT : 0 ≤ Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) :=
    mul_nonneg (Real.rpow_nonneg hL.le _) (Real.exp_pos _).le
  -- (R1)
  have hR1 := r1_bound X r (∑ q ∈ P, (1 : ℝ) / (q : ℝ)) D hX0 hL hr0 hr1 hDnn hV
  -- the squarefull parts d ≤ D₀ that occur
  have hmem : ∀ N : ℕ, 1 ≤ N → Odd N → ¬ Real.log X ^ (80 : ℕ) < (OmFinalPlan.sqf N : ℝ) →
      OmFinalPlan.sqf N ∈ (Icc 1 ⌊Real.log X ^ (80 : ℕ)⌋₊).filter
        (fun d : ℕ => OmFinalPlan.IsSqfull d ∧ Odd d) := by
    intro N hN hodd hle
    obtain ⟨hsq, hdvd, _, _⟩ := (h3 N hN (OmFinalPlan.sqf N)).mpr rfl
    have hpos : 0 < OmFinalPlan.sqf N := Nat.pos_of_dvd_of_pos hdvd (by omega)
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, Nat.le_floor (not_lt.mp hle)⟩, hsq, Odd.of_dvd_nat hodd hdvd⟩
  have hDset1 : ∀ d ∈ (Icc 1 ⌊Real.log X ^ (80 : ℕ)⌋₊).filter
      (fun d : ℕ => OmFinalPlan.IsSqfull d ∧ Odd d), 1 ≤ d := by
    intro d hd
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hDsetD0 : ∀ d ∈ (Icc 1 ⌊Real.log X ^ (80 : ℕ)⌋₊).filter
      (fun d : ℕ => OmFinalPlan.IsSqfull d ∧ Odd d), (d : ℝ) ≤ Real.log X ^ (80 : ℕ) := by
    intro d hd
    exact (Nat.le_floor_iff hD0).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
  have hS' := hS ⌊Real.log X ^ (80 : ℕ)⌋₊
  -- nonnegativity of the two summands
  have hfnn : ∀ n : ℕ,
      0 ≤ ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2) :=
    fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (pow_nonneg hr0.le _)
  have hgnn : ∀ N : ℕ, 0 ≤ SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N :=
    fun N => mul_nonneg (vw_nonneg 2 w N) (pow_nonneg hr0.le _)
  -- the first sum
  have hS1 := split3 (Ioc ⌊X⌋₊ ⌊2 * X⌋₊)
    (fun n => ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2))
    (fun n => ∀ q ∈ P, ¬ q ∣ n + 2) (fun n => n.Prime)
    (fun n => Real.log X ^ (80 : ℕ) < (OmFinalPlan.sqf (n + 2) : ℝ)) hfnn
  have hS1small := fiber_le
    ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n.Prime ∧
      ¬ Real.log X ^ (80 : ℕ) < (OmFinalPlan.sqf (n + 2) : ℝ) ∧ ∀ q ∈ P, ¬ q ∣ n + 2))
    ((Icc 1 ⌊Real.log X ^ (80 : ℕ)⌋₊).filter (fun d : ℕ => OmFinalPlan.IsSqfull d ∧ Odd d))
    (fun n => OmFinalPlan.sqf (n + 2))
    (fun n => ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2))
    (fun d => (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
      (fun n : ℕ => n.Prime ∧ OmFinalPlan.Split d (n + 2) ∧ ∀ q ∈ P, ¬ q ∣ n + 2))
    (by
      intro n hn
      obtain ⟨hnI, hnp, hle, _⟩ := Finset.mem_filter.mp hn
      have hn3 : 3 < n := lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hnI).1
      have hodd : Odd (n + 2) := by
        have := hnp.odd_of_ne_two (by omega)
        exact this.add_even even_two
      exact hmem (n + 2) (by omega) hodd hle)
    (by
      intro d _ n hn hnd
      obtain ⟨hnI, hnp, _, hPn⟩ := Finset.mem_filter.mp hn
      have hsplit := ((h3 (n + 2) (by omega) d).mpr hnd.symm).2
      exact Finset.mem_filter.mpr ⟨hnI, hnp, hsplit, hPn⟩)
    hfnn
  have hS1d := dsum_bound
    ((Icc 1 ⌊Real.log X ^ (80 : ℕ)⌋₊).filter (fun d : ℕ => OmFinalPlan.IsSqfull d ∧ Odd d))
    S C5 X (Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))))
    (fun d => ∑ n ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
      (fun n : ℕ => n.Prime ∧ OmFinalPlan.Split d (n + 2) ∧ ∀ q ∈ P, ¬ q ∣ n + 2),
        ArithmeticFunction.vonMangoldt n * r ^ ArithmeticFunction.cardFactors (n + 2))
    hX0 hT hDset1 hS'
    (by
      intro d hd
      have := hC5 X hX5 r hr0 hr1 P hP d (hDset1 d hd) (hDsetD0 d hd)
      calc _ ≤ _ := this
        _ = _ := by ring)
  -- the second sum
  have hS2 := split2 ((Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter (fun N : ℕ => Odd N))
    (fun N => SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N)
    (fun N => ∀ q ∈ P, ¬ q ∣ N)
    (fun N => Real.log X ^ (80 : ℕ) < (OmFinalPlan.sqf N : ℝ)) hgnn
  have hS2eq : ∑ N ∈ (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter (fun N : ℕ => Odd N ∧ ∀ q ∈ P, ¬ q ∣ N),
        SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N =
      ∑ N ∈ ((Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter (fun N : ℕ => Odd N)).filter (fun N => ∀ q ∈ P, ¬ q ∣ N),
        SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N := by
    rw [Finset.filter_filter]
  have hS2big : ∑ N ∈ ((Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter (fun N : ℕ => Odd N)).filter
        (fun N => Real.log X ^ (80 : ℕ) < (OmFinalPlan.sqf N : ℝ)),
        SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N =
      ∑ N ∈ (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter
        (fun N : ℕ => Odd N ∧ Real.log X ^ (80 : ℕ) < (OmFinalPlan.sqf N : ℝ)),
        SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N := by
    rw [Finset.filter_filter]
  have hS2small := fiber_le
    (((Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter (fun N : ℕ => Odd N)).filter (fun N =>
      ¬ Real.log X ^ (80 : ℕ) < (OmFinalPlan.sqf N : ℝ) ∧ ∀ q ∈ P, ¬ q ∣ N))
    ((Icc 1 ⌊Real.log X ^ (80 : ℕ)⌋₊).filter (fun d : ℕ => OmFinalPlan.IsSqfull d ∧ Odd d))
    (fun N => OmFinalPlan.sqf N)
    (fun N => SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N)
    (fun d => (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter
      (fun N : ℕ => Odd N ∧ OmFinalPlan.Split d N ∧ ∀ q ∈ P, ¬ q ∣ N))
    (by
      intro N hN
      obtain ⟨hN1, hle, _⟩ := Finset.mem_filter.mp hN
      obtain ⟨hNI, hodd⟩ := Finset.mem_filter.mp hN1
      have hN0 : 1 ≤ N := by
        have := (Finset.mem_Ioc.mp hNI).1
        omega
      exact hmem N hN0 hodd hle)
    (by
      intro d _ N hN hNd
      obtain ⟨hN1, _, hPN⟩ := Finset.mem_filter.mp hN
      obtain ⟨hNI, hodd⟩ := Finset.mem_filter.mp hN1
      have hN0 : 1 ≤ N := by
        have := (Finset.mem_Ioc.mp hNI).1
        omega
      have hsplit := ((h3 N hN0 d).mpr hNd.symm).2
      exact Finset.mem_filter.mpr ⟨hNI, hodd, hsplit, hPN⟩)
    hgnn
  have hS2d := dsum_bound
    ((Icc 1 ⌊Real.log X ^ (80 : ℕ)⌋₊).filter (fun d : ℕ => OmFinalPlan.IsSqfull d ∧ Odd d))
    S C6 X (Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))))
    (fun d => ∑ N ∈ (Ioc ⌊X⌋₊ ⌊3 * X⌋₊).filter
      (fun N : ℕ => Odd N ∧ OmFinalPlan.Split d N ∧ ∀ q ∈ P, ¬ q ∣ N),
        SqModel.vw 2 w N * r ^ ArithmeticFunction.cardFactors N)
    hX0 hT hDset1 hS'
    (by
      intro d hd
      have := hC6 X hX6 r w hr0 hr1 hw3 P hP d (hDset1 d hd) (hDsetD0 d hd)
      calc _ ≤ _ := this
        _ = _ := by ring)
  -- R2 and R4
  have hR2 := hC2 X hX2 r hr0 hr1
  have hR4 := hC4 X hX4 r w hr0 hr1 hw3
  -- (C₂ + C₄) X / log X ≤ max(C₂ + C₄, 0) e^{3D/2} X T
  have hXL : 0 ≤ X / Real.log X := div_nonneg hX0 hL.le
  have hC24 : (C2 + C4) * (X / Real.log X) ≤
      max (C2 + C4) 0 * (Real.exp (3 * D / 2) *
        (X * (Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ)))))) := by
    calc (C2 + C4) * (X / Real.log X) ≤ max (C2 + C4) 0 * (X / Real.log X) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hXL
      _ ≤ _ := mul_le_mul_of_nonneg_left hR1 (le_max_right _ _)
  -- assemble
  have e3 : (max (C2 + C4) 0 * Real.exp (3 * D / 2) + (max C5 0 + max C6 0) * max S 0) * X *
      Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) =
      max (C2 + C4) 0 * (Real.exp (3 * D / 2) *
        (X * (Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ)))))) +
      max C5 0 * max S 0 * (X * (Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))))) +
      max C6 0 * max S 0 * (X * (Real.log X ^ (r - 1) * Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))))) := by
    ring
  have e2 : C2 * X / Real.log X + C4 * X / Real.log X = (C2 + C4) * (X / Real.log X) := by ring
  linarith [hS1, hS1small, hS1d, hS2, hS2small, hS2d, hR2, hR4, hC24, e2, e3, hS2eq, hS2big]

end Om1640Root
