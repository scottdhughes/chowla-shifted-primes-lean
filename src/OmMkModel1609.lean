import OmModelPlan
import MobPlan
import MobPinsBase1034

/-!
# unit : (C5) `OmPlan.OmMarkedModel` of the DRAFT plan (n27, OmModelPlan.lean, sha256 12bf376c...)

Local prework, NOT a gate submission. `OmMarkedModel1609.main` derives the DRAFT `OmPlan.OmMarkedModel` from
`SqPlan.VrClosed`, `OmPlan.OmMarkedTwist` (C4) and `MobPlan.AmpBridge`, in that order of hypotheses (the order of
the plan's "Uses" line for (C5)). Adapted from the pack proof SqMarkedModel1437 (SqModel) with
`b → z^Ω` (`SqModel.bC → OmModel.zOm z`), `T.card = 1 → T.card = K0`, `MarkedTwist → OmMarkedTwist`,
`Sq.BTwistBody → OmModel.OmTwistBody` (passed through to (C4)), `ν → 2`, the filter `Coprime n (2|ν|)` →
`Coprime n (Cof2Plan.M0 1 2)` (the filter of `Cof2Plan.TI`, `Cof2Plan.MT` at `𝔞 = 1`, `ν = 2`, unchanged), and a
binder `z` (`‖z‖ = 1`) after `w`. Pack file `MobPinsBase1034` (mobcram, unchanged) for `MobPins1034.nstar_iff`.

Uses of the hypotheses: `VrClosed` (i), (iii) only; `OmMarkedTwist` at `A4 = Asv + 3 B1 + 1` (the draft's accounting:
at most `r` primitive characters modulo `r`, `|c(w) μ(r)/φ(r)| ≤ c(w)`); `AmpBridge` (iii) only (`|ρ_T z^Ω| ≤ 1`,
`|𝔉_T| ≤ 1`, from `|z^Ω| ≤ 1`). `T.card = K0` is used only as `1 ≤ T.card` (AmpBridge (iii)), `X.K = K0`
(ModelTypeI, T12TypeI at `K0`) and as the hypothesis of (C4) with the same `K0`.

UNIFORMITY IN z: the constants of ModelTypeI (iii) and T12TypeI are chosen before `X, ξ, γ, w` and see only
`‖ξ p‖ ≤ 1`, `‖γ h‖ ≤ 1`; those of `MainTerm` are chosen before `z` (z enters only through (C4), whose `C, x0` come
before `z`). So `K, x0` are chosen after `c, κ, θ, Asv, K0` and before `x, y, T, X, w, z`, as the draft asks.

Route (`L = log x`, scale `y`, `x^{1/2}/2 ≤ y ≤ x`, `θ' = (2θ + 1 − 3κ)/4`, `B1 = 3(|C3| + Asv + 2)`,
`C_♭ = 10 B1`):
* E1: `Cof2PlanB.ModelTypeI` (iii) at `(c, κ, θ', A = Asv, 𝔞 = 1, K0, C_♭, ν = 2)` at the scale `y`:
 `‖Sn (Λ_w) − TI 1 (Wmod)‖ ≤ C1 y (log y)^{−Asv}`.
* E2: `Cof2Plan.T12TypeI`, fourth part, at `(c, κ, θ', 𝔞 = 1, K0, B1, C_♭, ν = 2)` at the scale `y`:
 `‖TI 1 (Wmod) − MT 1 (Wmod) (log y)^{B1}‖ ≤ C2 y (log y)^{C3 − B1/3} ≤ C2 y (log y)^{−Asv−2}`.
* E3-E5: `MainTerm`, proved by `mainTerm_of`: the term `r = 1` by VrClosed (i), (iii); each `2 ≤ r ≤ R0`
 (at most `R0` primitive characters, `|ψ(2)| ≤ 1`) by VrClosed (iii) and (C4); then
 `R0^3 L L^{−(Asv+3B1+1)} = L^{−Asv}` (`R0 ≤ L^{B1}`) and `4 (L^{2B1} + 1) e^{−L^{1/2}/300} ≤ L^{−Asv}`.
* band hypothesis at the scale `y` from `TData` (as in WCMarkedTerm1272): `log y ≥ L/3`,
 `C_♭ log log y ≤ L^κ ≤ X.w`, `c X.w ≤ L^θ ≤ (L/3)^{θ'} ≤ (log y)^{θ'}`, and
 `w ≤ exp(L^{1/2}) ≤ exp((L/3)^{1−κ}) ≤ exp((log y)^{1−κ})`; `(log y)^{−Asv} ≤ 3^{Asv} L^{−Asv}`.
Constant `K = (|C1| + |C2|) 3^{Asv} + |K3|`.
-/

open Finset Filter
open Classical

namespace OmMarkedModel1609

/-- `|z^{Ω(n)}| ≤ 1` for `|z| = 1` (replaces `norm_bC_le`). -/
theorem norm_zOm_le {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : ‖OmModel.zOm z n‖ ≤ 1 := by
  unfold OmModel.zOm
  rw [norm_pow, hz, one_pow]

/-- `K L^b ≤ L^{b+a}` for large `L`, when `a > 0`. -/
lemma ev_gap {a b K : ℝ} (ha : 0 < a) : ∀ᶠ L : ℝ in atTop, K * L ^ b ≤ L ^ (b + a) := by
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop K, eventually_gt_atTop (0 : ℝ)]
    with L h1 h0
  rw [Real.rpow_add h0]
  have hb : 0 < L ^ b := Real.rpow_pos_of_pos h0 b
  nlinarith

/-- `K log L ≤ L^a` for large `L`, when `a > 0` and `K > 0`. -/
lemma ev_log {a K : ℝ} (ha : 0 < a) (hK : 0 < K) : ∀ᶠ L : ℝ in atTop, K * Real.log L ≤ L ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).bound (show (0 : ℝ) < 1 / K by positivity)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 a)] at hL
  calc K * Real.log L ≤ K * |Real.log L| := mul_le_mul_of_nonneg_left (le_abs_self _) hK.le
    _ ≤ K * (1 / K * L ^ a) := mul_le_mul_of_nonneg_left hL hK.le
    _ = L ^ a := by field_simp

/-- `c(w) ≤ C log w` for `w ≥ 3`, from the second part of `Cof2Plan.PrimeBounds`. -/
theorem cZ_le_log (hPB : Cof2Plan.PrimeBounds) :
    ∃ C : ℝ, ∀ w : ℝ, 3 ≤ w → Rough.cZ w ≤ C * Real.log w := by
  obtain ⟨C, hC⟩ := hPB.2
  refine ⟨C, fun w hw => ?_⟩
  have heq : Rough.cZ w = ∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    unfold Rough.cZ
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    rw [one_sub_div hp0, inv_div]
  rw [heq]
  exact hC w hw

theorem cZ_pos (w : ℝ) : 0 < Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  apply div_pos <;> linarith

theorem char_one_apply (ψ : DirichletCharacter ℂ 1) (a : ZMod 1) : ψ a = 1 := by
  have h1 : ψ = 1 := Subsingleton.elim _ _
  subst h1
  exact MulChar.one_apply (isUnit_of_subsingleton a)

theorem prim_one_eq :
    (univ : Finset (DirichletCharacter ℂ 1)).filter (fun ψ => ψ.IsPrimitive) = {1} := by
  ext ψ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro _; exact Subsingleton.elim _ _
  · intro h; rw [h]; exact DirichletCharacter.isPrimitive_one_level_one

theorem card_prim_le (r : ℕ) [NeZero r] :
    (((univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)).card : ℝ) ≤ r := by
  have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ r)) (fun ψ => ψ.IsPrimitive)
  have h2 : (univ : Finset (DirichletCharacter ℂ r)).card = r.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
  have h3 := Nat.totient_le r
  have h4 : ((univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)).card ≤ r := by
    rw [h2] at h1; omega
  exact_mod_cast h4

/-- `ψ(N) M(N) = ψ(N) G` when `M(N) = 1_{(r,N)=1} G`: a character modulo `r` vanishes off the units. -/
theorem char_mul_coprime {r : ℕ} (ψ : DirichletCharacter ℂ r) (N : ℕ) (P : Prop) [Decidable P] (g : ℝ) :
    ψ (N : ZMod r) * (((if P ∧ Nat.Coprime r N then g else 0 : ℝ)) : ℂ) =
      ψ (N : ZMod r) * (((if P then g else 0 : ℝ)) : ℂ) := by
  by_cases hc : Nat.Coprime r N
  · by_cases hP : P <;> simp [hP, hc]
  · have hu : ¬ IsUnit (N : ZMod r) := by
      rw [ZMod.isUnit_iff_coprime]; exact fun h => hc h.symm
    rw [MulChar.map_nonunit ψ hu]; simp

/-- The growth fact for `mainTerm_of`: `4 (L^{2B} + 1) e^{−L^{1/2}/300} ≤ L^{−A}` for large `x`. -/
theorem ev_mt (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 < x ∧ 16 ≤ Real.log x ∧
      4 * (Real.log x ^ (2 * B) + 1) * Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) ≤
        Real.log x ^ (-A) := by
  have hK : (0:ℝ) < 1 / (600 * (2 * B + A + 1)) := by positivity
  have e1 : ∀ᶠ t : ℝ in atTop, Real.log t ≤ (1 / (600 * (2 * B + A + 1))) * t ^ (1 / 2 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).bound hK
    filter_upwards [h, eventually_ge_atTop (1:ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht
    exact ht
  have e2 : ∀ᶠ t : ℝ in atTop, 600 * Real.log 8 ≤ t ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).eventually_ge_atTop _
  have e3 := (e1.and e2).and (eventually_ge_atTop (16:ℝ))
  have e4 := Real.tendsto_log_atTop.eventually e3
  obtain ⟨X, hX⟩ := eventually_atTop.mp (e4.and (eventually_gt_atTop (1:ℝ)))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨⟨⟨hl1, hl2⟩, hl16⟩, hx1⟩ := hX x hx
  refine ⟨hx1, hl16, ?_⟩
  set t := Real.log x with ht
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hP : (1:ℝ) ≤ t ^ (2 * B) := Real.one_le_rpow ht1 (by linarith)
  -- `4 (t^{2B} + 1) ≤ 8 t^{2B}`, and `8 t^{2B} t^{A} e^{−t^{1/2}/300} ≤ 1`
  have hr : t ^ (2 * B) * t ^ A = Real.exp (Real.log t * (2 * B + A)) := by
    rw [← Real.rpow_add ht0, Real.rpow_def_of_pos ht0]
  have hkey : 8 * (t ^ (2 * B) * t ^ A) * Real.exp (-(t ^ (1 / 2 : ℝ)) / 300) ≤ 1 := by
    rw [hr]
    have h8 : (8:ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
    rw [h8, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have hm : Real.log t * (2 * B + A) ≤ t ^ (1 / 2 : ℝ) / 600 := by
      have h' := mul_le_mul_of_nonneg_right hl1 (by linarith : (0:ℝ) ≤ 2 * B + A)
      have hle : 1 / (600 * (2 * B + A + 1)) * t ^ (1 / 2 : ℝ) * (2 * B + A) ≤ t ^ (1 / 2 : ℝ) / 600 := by
        have hs : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0.le _
        rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    linarith
  have hA0 : 0 < t ^ A := Real.rpow_pos_of_pos ht0 _
  have hneg : t ^ (-A) = (t ^ A)⁻¹ := Real.rpow_neg ht0.le _
  rw [hneg]
  have he0 : 0 ≤ Real.exp (-(t ^ (1 / 2 : ℝ)) / 300) := (Real.exp_pos _).le
  have hlhs : 4 * (t ^ (2 * B) + 1) * Real.exp (-(t ^ (1 / 2 : ℝ)) / 300) ≤
      8 * t ^ (2 * B) * Real.exp (-(t ^ (1 / 2 : ℝ)) / 300) := by
    apply mul_le_mul_of_nonneg_right _ he0; linarith
  have hfin : 8 * t ^ (2 * B) * Real.exp (-(t ^ (1 / 2 : ℝ)) / 300) ≤ (t ^ A)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hA0] at *
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    calc t ^ A * (8 * t ^ (2 * B) * Real.exp (-(t ^ (1 / 2 : ℝ)) / 300))
        = 8 * (t ^ (2 * B) * t ^ A) * Real.exp (-(t ^ (1 / 2 : ℝ)) / 300) := by ring
      _ ≤ 1 := hkey
  linarith

/-- The bookkeeping of `mainTerm_of`, as an inequality between reals. -/
theorem book2 (m R Rb L y cz cp c4 Jc ε P Pa : ℝ)
    (hm : m ≤ R) (hm0 : 0 ≤ m) (hR1 : 1 ≤ R) (hRb : R ≤ Rb) (hL : 0 < L) (hy : 0 ≤ y)
    (hcz0 : 0 ≤ cz) (hcz : cz ≤ cp * L) (hc4 : 0 ≤ c4) (hJ0 : 0 ≤ Jc) (hJ : Jc ≤ 2 * y) (hε : 0 ≤ ε)
    (hPa : 0 ≤ Pa) (hid : Rb ^ 3 * L * Pa = P) (hEv : 4 * (Rb ^ 2 + 1) * ε ≤ P) :
    m * (R * (cz * c4 * R * y * Pa + Jc * ε)) + Jc * ε ≤ (cp * c4 + 1) * y * P := by
  have hR0 : 0 ≤ R := by linarith
  have hRb0 : 0 ≤ Rb := by linarith
  have hX : 0 ≤ c4 * y * Pa := mul_nonneg (mul_nonneg hc4 hy) hPa
  have hmR3 : m * R * R ≤ Rb ^ 3 := by
    calc m * R * R ≤ R * R * R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hR0) hR0
      _ ≤ Rb * Rb * Rb := mul_le_mul (mul_le_mul hRb hRb hR0 hRb0) hRb hR0 (mul_nonneg hRb0 hRb0)
      _ = Rb ^ 3 := by ring
  have hmR2 : m * R ≤ Rb ^ 2 := by
    calc m * R ≤ R * R := mul_le_mul_of_nonneg_right hm hR0
      _ ≤ Rb * Rb := mul_le_mul hRb hRb hR0 hRb0
      _ = Rb ^ 2 := by ring
  have h1 : m * (R * (cz * c4 * R * y * Pa)) ≤ Rb ^ 3 * (cp * L) * (c4 * y * Pa) := by
    calc m * (R * (cz * c4 * R * y * Pa)) = (m * R * R) * cz * (c4 * y * Pa) := by ring
      _ ≤ Rb ^ 3 * (cp * L) * (c4 * y * Pa) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hmR3 hcz hcz0 (pow_nonneg hRb0 3)) hX
  have h2 : Rb ^ 3 * (cp * L) * (c4 * y * Pa) = cp * c4 * y * P := by rw [← hid]; ring
  have h3 : m * (R * (Jc * ε)) + Jc * ε ≤ y * P := by
    have e : m * (R * (Jc * ε)) + Jc * ε = (m * R + 1) * (Jc * ε) := by ring
    rw [e]
    have hJe : Jc * ε ≤ 2 * y * ε := mul_le_mul_of_nonneg_right hJ hε
    have hP2 : 2 * (Rb ^ 2 + 1) * ε ≤ P := by
      have : 0 ≤ 2 * (Rb ^ 2 + 1) * ε := mul_nonneg (by positivity) hε
      linarith
    calc (m * R + 1) * (Jc * ε) ≤ (Rb ^ 2 + 1) * (2 * y * ε) :=
          mul_le_mul (by linarith) hJe (mul_nonneg hJ0 hε) (by positivity)
      _ = y * (2 * (Rb ^ 2 + 1) * ε) := by ring
      _ ≤ y * P := mul_le_mul_of_nonneg_left hP2 hy
  calc m * (R * (cz * c4 * R * y * Pa + Jc * ε)) + Jc * ε
      = m * (R * (cz * c4 * R * y * Pa)) + (m * (R * (Jc * ε)) + Jc * ε) := by ring
    _ ≤ cp * c4 * y * P + y * P := add_le_add (h1.trans h2.le) h3
    _ = (cp * c4 + 1) * y * P := by ring

/-- E3 + E4 + E5, as a proposition: the main term `MT` of Lemma lem:typeI for the model weight at the
scale `y`, `R0 = (log y)^{B1}`, `ν = 2`, `ξ = z^Ω`, `T.card = K0`, against the model sum, for every `B1 ≥ 0`;
`K, x0` before `x, y, T, X, w, z`. -/
def MainTerm : Prop :=
  Cof2Plan.PrimeBounds → OmModel.OmTwistBody →
  ∀ (c κ θ Asv B1 : ℝ) (K0 : ℕ), 2 ≤ c → 0 < κ → κ < θ → 2 * θ + 3 * κ < 1 → 0 < Asv → 0 ≤ B1 → 1 ≤ K0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → y ≤ x →
      ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data), T.card = K0 →
        MobPlan.TData x κ θ c T X →
      ∀ w : ℝ, Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖Cof2Plan.MT X (OmModel.zOm z) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) 1 2 y (fun _ => 1)
            (Cof2Plan.Wmod y 1 2 w) (Real.log y ^ B1) -
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
            TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                (((n : ℤ) + 2).toNat) *
              ((SqModel.vw 2 w (((n : ℤ) + 2).toNat) : ℝ) : ℂ)‖ ≤
          K * y * Real.log x ^ (-Asv)

/-- Proved. `r = 1` (`j = 0`, the one character modulo 1, primitive):
`V_1 = c(w) G_1 + O(e^{−L^{1/2}/300}) = v_w + O(·)` by `VrClosed` (i), (iii); `2 ≤ r ≤ R0`, `ψ` primitive:
`V_r = 1_{Pfr r, (r,N)=1} c(w) μ(r)/φ(r) G_r(N) + O(·)`, `ψ(N) = 0` when `(r, N) > 1` (`MulChar.map_nonunit`,
`ZMod.isUnit_iff_coprime`), and `‖∑ 𝔉_T ψ G_r‖ ≤ C r y L^{−A4}` ((C4) `OmMarkedTwist` at `A4 = Asv + 3 B1 + 1`,
with the same `K0` and `z`); at most `φ(r) ≤ r` characters
(`DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity`, `Nat.totient_le`), `|ψ| ≤ 1`
(`DirichletCharacter.norm_le_one`), `c(w) ≤ C log w ≤ C L` (`PrimeBounds`), `|𝔉_T| ≤ 1` (`AmpBridge` (iii));
total `≪ y L^{1 + 3 B1 − A4} + (1 + R0²) y e^{−L^{1/2}/300} ≪ y L^{−Asv}`. -/
theorem mainTerm_of (hVR : SqPlan.VrClosed) (hMT : OmPlan.OmMarkedTwist) (hAB : MobPlan.AmpBridge) :
    MainTerm := by
  intro hPB hOT c κ θ Asv B1 K0 hc hκ hκθ hcon hAsv hB1 hK0
  obtain ⟨CP, hCP⟩ := cZ_le_log hPB
  obtain ⟨C4, x4, h4⟩ := hMT hPB hOT c κ θ (Asv + 3 * B1 + 1) K0 hc hκ hκθ hcon (by linarith) hK0
  obtain ⟨x5, h5⟩ := hVR.2.2.1 hPB B1 2 two_ne_zero
  obtain ⟨X0, hX0⟩ := ev_mt B1 Asv hB1 hAsv.le
  refine ⟨|CP| * |C4| + 1, max (max x4 x5) X0, ?_⟩
  intro x hx y hy1 hy2 T X hT hTX w hw1 hw2 z hz
  have hx4 : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx5 : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hX0' : X0 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx1, hL16, hEv⟩ := hX0 x hX0'
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hsqrt : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hypos : 0 < y := by linarith
  have hlogy : Real.log x / 3 ≤ Real.log y := by
    have h1' : Real.log (x ^ (1 / 2 : ℝ) / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy1
    rw [Real.log_div hsqrt.ne' (by norm_num), Real.log_rpow hxpos] at h1'
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hlogyL : Real.log y ≤ Real.log x := Real.log_le_log hypos hy2
  have hlogy1 : 1 ≤ Real.log y := by linarith
  have hy1' : 1 ≤ y := by
    have := Real.add_one_le_exp (Real.log y); rw [Real.exp_log hypos] at this; linarith
  have hR01 : 1 ≤ Real.log y ^ B1 := Real.one_le_rpow hlogy1 hB1
  have hR0L : Real.log y ^ B1 ≤ Real.log x ^ B1 := Real.rpow_le_rpow (by linarith) hlogyL hB1
  -- `c(w) ≤ |C| L`
  have hw3 : 3 ≤ w := by linarith
  have hwpos : 0 < w := by linarith
  have hlogw : Real.log w ≤ Real.log x := by
    have h1' : Real.log w ≤ Real.log x ^ (1 / 2 : ℝ) := by
      have := Real.log_le_log hwpos hw2
      rwa [Real.log_exp] at this
    have h2' : Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h2'
    linarith
  have hlogw0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hcz0 := (cZ_pos w).le
  have hcz : Rough.cZ w ≤ |CP| * Real.log x := by
    calc Rough.cZ w ≤ CP * Real.log w := hCP w hw3
      _ ≤ |CP| * Real.log w := mul_le_mul_of_nonneg_right (le_abs_self _) hlogw0
      _ ≤ |CP| * Real.log x := mul_le_mul_of_nonneg_left hlogw (abs_nonneg _)
  -- `|𝔉_T| ≤ 1` (AmpBridge (iii)) and `#J ≤ 2y`
  have hT1 : 1 ≤ T.card := by rw [hT]; exact hK0
  have hFb : ∀ N : ℕ,
      ‖TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) N‖ ≤ 1 :=
    (hAB.2.2.1 x κ θ c hx1.le (by linarith) T X hT1 hTX (OmModel.zOm z) (norm_zOm_le hz)).1
  have hJc : (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card : ℝ) ≤
      2 * y := by
    have h1' := Finset.card_filter_le (Ioc ⌊y⌋₊ ⌊2 * y⌋₊) (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))
    rw [Nat.card_Ioc] at h1'
    have hfl : ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := Nat.floor_mono (by linarith)
    have hsub : ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) ≤ y + 1 := by
      rw [Nat.cast_sub hfl]
      have a1 : (⌊2 * y⌋₊ : ℝ) ≤ 2 * y := Nat.floor_le (by linarith)
      have a2 : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
      linarith
    have h1'' : (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card : ℝ) ≤
        ((⌊2 * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1'
    linarith
  unfold Cof2Plan.MT
  simp only [Nat.cast_one, one_mul, Complex.ofReal_one]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌊Real.log y ^ B1⌋₊ = m + 1 :=
    ⟨⌊Real.log y ^ B1⌋₊ - 1, by have : 1 ≤ ⌊Real.log y ^ B1⌋₊ := Nat.le_floor (by exact_mod_cast hR01); omega⟩
  rw [hm, Finset.sum_range_succ']
  have hε0 : 0 ≤ Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) := (Real.exp_pos _).le
  -- the term `r = 1`: the one character modulo `1`, and `V_1 = v_w + O(ε)`
  have hprim0 : (univ : Finset (DirichletCharacter ℂ (0 + 1))).filter (fun ψ => ψ.IsPrimitive) = {1} :=
    prim_one_eq
  have hone : ∀ a : ZMod (0 + 1), (1 : DirichletCharacter ℂ (0 + 1)) a = 1 := fun a => char_one_apply 1 a
  rw [hprim0, Finset.sum_singleton]
  simp only [hone, map_one, one_mul, mul_one]
  have hPfr1 : Cof2Plan.Pfr 1 2 w (0 + 1) := by
    refine ⟨squarefree_one, Nat.coprime_one_left _, ?_⟩
    intro p hp; simp at hp
  have hV1 : ∀ N : ℕ,
      ‖TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊ (fun e => ((Cof2Plan.Wmod y 1 2 w e : ℝ) : ℂ)) (0 + 1) N -
        ((SqModel.vw 2 w N : ℝ) : ℂ)‖ ≤ Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) := by
    intro N
    have h := h5 x hx5 y hy1 hy2 w hw3 hw2 (0 + 1) N le_rfl (by push_cast; linarith)
    rw [if_pos ⟨hPfr1, Nat.coprime_one_left N⟩] at h
    have e : Rough.cZ w * Cof2Plan.mu (0 + 1) / (((0 + 1 : ℕ)).totient : ℝ) * SqPlan.Gr 2 w (0 + 1) N =
        SqModel.vw 2 w N := by
      rw [← hVR.1 2 w N]
      simp [Cof2Plan.mu, ArithmeticFunction.moebius_apply_one, Nat.totient_one]
    rw [e] at h
    exact h
  have hA0 : ‖∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
        TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) (((n : ℤ) + 2).toNat) *
          TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊ (fun e => ((Cof2Plan.Wmod y 1 2 w e : ℝ) : ℂ)) (0 + 1)
            (((n : ℤ) + 2).toNat) -
      ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
        TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) (((n : ℤ) + 2).toNat) *
          ((SqModel.vw 2 w (((n : ℤ) + 2).toNat) : ℝ) : ℂ)‖ ≤
      (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card : ℝ) *
        Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (norm_sum_le _ _) ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro n _
    rw [← mul_sub, norm_mul]
    calc _ ≤ 1 * Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) :=
          mul_le_mul (hFb _) (hV1 _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- the terms `2 ≤ r = k + 2 ≤ R0`
  have hAk : ∀ k ∈ range m,
      ‖∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1 + 1))).filter (fun ψ => ψ.IsPrimitive),
          (starRingEnd ℂ) (ψ ((2 : ℤ) : ZMod (k + 1 + 1))) *
            ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊ (fun e => ((Cof2Plan.Wmod y 1 2 w e : ℝ) : ℂ)) (k + 1 + 1)
                  (((n : ℤ) + 2).toNat)‖ ≤
        Real.log y ^ B1 * (Rough.cZ w * |C4| * Real.log y ^ B1 * y * Real.log x ^ (-(Asv + 3 * B1 + 1)) +
          (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card : ℝ) *
            Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300)) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hr2 : 2 ≤ k + 1 + 1 := by omega
    have hrR : ((k + 1 + 1 : ℕ) : ℝ) ≤ Real.log y ^ B1 := by
      have h1' : k + 1 + 1 ≤ ⌊Real.log y ^ B1⌋₊ := by omega
      exact le_trans (by exact_mod_cast h1') (Nat.floor_le (by linarith))
    have hPa0 : 0 ≤ Real.log x ^ (-(Asv + 3 * B1 + 1)) := Real.rpow_nonneg hLpos.le _
    have hBnn : 0 ≤ Rough.cZ w * |C4| * Real.log y ^ B1 * y * Real.log x ^ (-(Asv + 3 * B1 + 1)) +
        (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card : ℝ) *
          Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcz0 (abs_nonneg C4)) (by linarith : (0:ℝ) ≤
        Real.log y ^ B1)) hypos.le) hPa0
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ)
        ((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card) hε0
      linarith
    have hB : ∀ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1 + 1))).filter (fun ψ => ψ.IsPrimitive),
        ‖(starRingEnd ℂ) (ψ ((2 : ℤ) : ZMod (k + 1 + 1))) *
            ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊ (fun e => ((Cof2Plan.Wmod y 1 2 w e : ℝ) : ℂ)) (k + 1 + 1)
                  (((n : ℤ) + 2).toNat)‖ ≤
          Rough.cZ w * |C4| * Real.log y ^ B1 * y * Real.log x ^ (-(Asv + 3 * B1 + 1)) +
            (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card : ℝ) *
              Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) := by
      intro ψ hψ
      have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
      rw [norm_mul]
      have hc1 : ‖(starRingEnd ℂ) (ψ ((2 : ℤ) : ZMod (k + 1 + 1)))‖ ≤ 1 := by
        rw [Complex.norm_conj]; exact DirichletCharacter.norm_le_one ψ _
      have hsplit : ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊ (fun e => ((Cof2Plan.Wmod y 1 2 w e : ℝ) : ℂ)) (k + 1 + 1)
                  (((n : ℤ) + 2).toNat) =
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                (((if Cof2Plan.Pfr 1 2 w (k + 1 + 1) ∧ Nat.Coprime (k + 1 + 1) (((n : ℤ) + 2).toNat) then
                  Rough.cZ w * Cof2Plan.mu (k + 1 + 1) / (((k + 1 + 1 : ℕ)).totient : ℝ) *
                    SqPlan.Gr 2 w (k + 1 + 1) (((n : ℤ) + 2).toNat) else 0 : ℝ)) : ℂ) +
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                (TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊ (fun e => ((Cof2Plan.Wmod y 1 2 w e : ℝ) : ℂ)) (k + 1 + 1)
                  (((n : ℤ) + 2).toNat) -
                (((if Cof2Plan.Pfr 1 2 w (k + 1 + 1) ∧ Nat.Coprime (k + 1 + 1) (((n : ℤ) + 2).toNat) then
                  Rough.cZ w * Cof2Plan.mu (k + 1 + 1) / (((k + 1 + 1 : ℕ)).totient : ℝ) *
                    SqPlan.Gr 2 w (k + 1 + 1) (((n : ℤ) + 2).toNat) else 0 : ℝ)) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n _
        ring
      have herr : ‖∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                (TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊ (fun e => ((Cof2Plan.Wmod y 1 2 w e : ℝ) : ℂ)) (k + 1 + 1)
                  (((n : ℤ) + 2).toNat) -
                (((if Cof2Plan.Pfr 1 2 w (k + 1 + 1) ∧ Nat.Coprime (k + 1 + 1) (((n : ℤ) + 2).toNat) then
                  Rough.cZ w * Cof2Plan.mu (k + 1 + 1) / (((k + 1 + 1 : ℕ)).totient : ℝ) *
                    SqPlan.Gr 2 w (k + 1 + 1) (((n : ℤ) + 2).toNat) else 0 : ℝ)) : ℂ))‖ ≤
          (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card : ℝ) *
            Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) := by
        refine le_trans (norm_sum_le _ _) ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, norm_mul]
        have hv := h5 x hx5 y hy1 hy2 w hw3 hw2 (k + 1 + 1) (((n : ℤ) + 2).toNat) (by omega) hrR
        have hψn := DirichletCharacter.norm_le_one ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1))
        have hf := hFb (((n : ℤ) + 2).toNat)
        calc _ ≤ 1 * 1 * Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) :=
              mul_le_mul (mul_le_mul hf hψn (norm_nonneg _) zero_le_one) hv (norm_nonneg _)
                (by norm_num)
          _ = _ := by ring
      have hmain : ‖∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                (((if Cof2Plan.Pfr 1 2 w (k + 1 + 1) ∧ Nat.Coprime (k + 1 + 1) (((n : ℤ) + 2).toNat) then
                  Rough.cZ w * Cof2Plan.mu (k + 1 + 1) / (((k + 1 + 1 : ℕ)).totient : ℝ) *
                    SqPlan.Gr 2 w (k + 1 + 1) (((n : ℤ) + 2).toNat) else 0 : ℝ)) : ℂ)‖ ≤
          Rough.cZ w * |C4| * Real.log y ^ B1 * y * Real.log x ^ (-(Asv + 3 * B1 + 1)) := by
        by_cases hP : Cof2Plan.Pfr 1 2 w (k + 1 + 1)
        · have e : ∀ n : ℕ,
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                (((if Cof2Plan.Pfr 1 2 w (k + 1 + 1) ∧ Nat.Coprime (k + 1 + 1) (((n : ℤ) + 2).toNat) then
                  Rough.cZ w * Cof2Plan.mu (k + 1 + 1) / (((k + 1 + 1 : ℕ)).totient : ℝ) *
                    SqPlan.Gr 2 w (k + 1 + 1) (((n : ℤ) + 2).toNat) else 0 : ℝ)) : ℂ) =
              ((Rough.cZ w * Cof2Plan.mu (k + 1 + 1) / (((k + 1 + 1 : ℕ)).totient : ℝ) : ℝ) : ℂ) *
                (TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                ((SqPlan.Gr 2 w (k + 1 + 1) (((n : ℤ) + 2).toNat) : ℝ) : ℂ)) := by
            intro n
            rw [mul_assoc, char_mul_coprime, if_pos hP]
            push_cast
            ring
          rw [Finset.sum_congr rfl (fun n _ => e n), ← Finset.mul_sum, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          have hMT4 := h4 x hx4 y hy1 hy2 T X hT hTX w (k + 1 + 1) ψ hr2 hP hprim z hz
          have htot : (1 : ℝ) ≤ (((k + 1 + 1 : ℕ)).totient : ℝ) := by
            have : 0 < ((k + 1 + 1 : ℕ)).totient := Nat.totient_pos.mpr (by omega)
            exact_mod_cast this
          have hmu : |Cof2Plan.mu (k + 1 + 1)| ≤ 1 := by
            unfold Cof2Plan.mu
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hcoef : |Rough.cZ w * Cof2Plan.mu (k + 1 + 1) / (((k + 1 + 1 : ℕ)).totient : ℝ)| ≤
              Rough.cZ w := by
            have htot0 : (0:ℝ) < (((k + 1 + 1 : ℕ)).totient : ℝ) := by linarith
            rw [abs_div, abs_mul, abs_of_nonneg hcz0, abs_of_pos htot0, div_le_iff₀ htot0]
            have := mul_le_mul_of_nonneg_left (le_trans hmu htot) hcz0
            linarith
          have hS0 := norm_nonneg (∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                ((SqPlan.Gr 2 w (k + 1 + 1) (((n : ℤ) + 2).toNat) : ℝ) : ℂ))
          have hC4r : C4 * ((k + 1 + 1 : ℕ) : ℝ) * y * Real.log x ^ (-(Asv + 3 * B1 + 1)) ≤
              |C4| * Real.log y ^ B1 * y * Real.log x ^ (-(Asv + 3 * B1 + 1)) := by
            have h1' : C4 * ((k + 1 + 1 : ℕ) : ℝ) ≤ |C4| * Real.log y ^ B1 :=
              le_trans (mul_le_mul_of_nonneg_right (le_abs_self C4) (Nat.cast_nonneg _))
                (mul_le_mul_of_nonneg_left hrR (abs_nonneg _))
            have := mul_le_mul_of_nonneg_right h1' (mul_nonneg hypos.le hPa0)
            linarith [this]
          calc _ ≤ Rough.cZ w * (C4 * ((k + 1 + 1 : ℕ) : ℝ) * y * Real.log x ^ (-(Asv + 3 * B1 + 1))) :=
                mul_le_mul hcoef hMT4 hS0 hcz0
            _ ≤ Rough.cZ w * (|C4| * Real.log y ^ B1 * y * Real.log x ^ (-(Asv + 3 * B1 + 1))) :=
                mul_le_mul_of_nonneg_left hC4r hcz0
            _ = _ := by ring
        · have e : ∀ n : ℕ,
              TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
                  (((n : ℤ) + 2).toNat) *
                ψ ((((n : ℤ) + 2).toNat : ℕ) : ZMod (k + 1 + 1)) *
                (((if Cof2Plan.Pfr 1 2 w (k + 1 + 1) ∧ Nat.Coprime (k + 1 + 1) (((n : ℤ) + 2).toNat) then
                  Rough.cZ w * Cof2Plan.mu (k + 1 + 1) / (((k + 1 + 1 : ℕ)).totient : ℝ) *
                    SqPlan.Gr 2 w (k + 1 + 1) (((n : ℤ) + 2).toNat) else 0 : ℝ)) : ℂ) = 0 := by
            intro n
            rw [if_neg (fun h => hP h.1)]
            simp
          rw [Finset.sum_congr rfl (fun n _ => e n), Finset.sum_const_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcz0 (abs_nonneg C4))
            (by linarith : (0:ℝ) ≤ Real.log y ^ B1)) hypos.le) hPa0
      rw [hsplit]
      have hin := le_trans (norm_add_le _ _) (add_le_add hmain herr)
      calc _ ≤ 1 * (Rough.cZ w * |C4| * Real.log y ^ B1 * y * Real.log x ^ (-(Asv + 3 * B1 + 1)) +
            (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card : ℝ) *
              Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300)) :=
            mul_le_mul hc1 hin (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum hB) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (card_prim_le (k + 1 + 1)) hrR) hBnn
  -- summing over `k`, and the bookkeeping
  have hsumk := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hAk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsumk
  have hmR : (m : ℝ) ≤ Real.log y ^ B1 := by
    have h1' : ((m + 1 : ℕ) : ℝ) ≤ Real.log y ^ B1 := by
      rw [← hm]; exact Nat.floor_le (by linarith)
    push_cast at h1'
    linarith
  have hid : (Real.log x ^ B1) ^ 3 * Real.log x * Real.log x ^ (-(Asv + 3 * B1 + 1)) =
      Real.log x ^ (-Asv) := by
    have e1 : (Real.log x ^ B1) ^ 3 = Real.log x ^ (B1 * 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    rw [e1, show Real.log x ^ (B1 * 3) * Real.log x = Real.log x ^ (B1 * 3) * Real.log x ^ (1 : ℝ) by
      rw [Real.rpow_one], ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1; ring
  have hEv' : 4 * ((Real.log x ^ B1) ^ 2 + 1) * Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300) ≤
      Real.log x ^ (-Asv) := by
    have e2 : (Real.log x ^ B1) ^ 2 = Real.log x ^ (2 * B1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    rw [e2]; exact hEv
  have hfin := book2 (m : ℝ) (Real.log y ^ B1) (Real.log x ^ B1) (Real.log x) y (Rough.cZ w) |CP| |C4|
    (((Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2))).card : ℝ)
    (Real.exp (-(Real.log x ^ (1 / 2 : ℝ)) / 300)) (Real.log x ^ (-Asv))
    (Real.log x ^ (-(Asv + 3 * B1 + 1))) hmR (Nat.cast_nonneg m) hR01 hR0L hLpos hypos.le hcz0 hcz
    (abs_nonneg _) (Nat.cast_nonneg _) hJc hε0 (Real.rpow_nonneg hLpos.le _) hid hEv'
  rw [add_sub_assoc]
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add hsumk hA0) ?_
  exact hfin

/-- The reduction, sorry-free: `MarkedModel` from `MainTerm` and `AmpBridge` (iii). -/
theorem markedModel_of_main (hMain : MainTerm) (hAB : MobPlan.AmpBridge) : OmPlan.OmMarkedModel := by
  intro hTI hAp hVIn hT12 hMTI hPB hOT c κ θ Asv K0 hc hκ hκθ hcon hAsv hK0
  obtain ⟨C3, hC3⟩ := hT12 hTI hAp hVIn
  have hθ0 : 0 < θ := lt_trans hκ hκθ
  set θ' : ℝ := (2 * θ + 1 - 3 * κ) / 4 with hθ'
  set B1 : ℝ := 3 * (|C3| + Asv + 2) with hB1
  set Cflat : ℝ := 10 * B1 with hCflat
  have hθθ' : θ < θ' := by rw [hθ']; linarith
  have hθ'pos : 0 < θ' := lt_trans hθ0 hθθ'
  have hcon' : 2 * θ' + 3 * κ < 1 := by rw [hθ']; linarith
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  have hCflatpos : 0 < Cflat := by rw [hCflat, hB1]; positivity
  have hκ1 : κ < 1 / 2 := by linarith
  obtain ⟨C1, x1, h1⟩ := hMTI.2.2 c κ θ' Asv 1 K0 hc hκ hθ'pos hcon' hAsv le_rfl Cflat hCflatpos 2 two_ne_zero
  obtain ⟨C2, x2, h2⟩ := hC3 c κ θ' 1 K0 B1 hc hκ hθ'pos hcon' le_rfl hK0 hB10 Cflat hCflatpos
    hCflat.symm.le 2 two_ne_zero
  obtain ⟨K3, x3, h3⟩ := hMain hPB hOT c κ θ Asv B1 K0 hc hκ hκθ hcon hAsv hB10 hK0
  -- the conditions for large `x` (as in WCMarkedTerm1272)
  have hE1 : ∀ᶠ x : ℝ in atTop, max x1 x2 ≤ x ^ (1 / 2 : ℝ) / 2 := by
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
      (2 * max x1 x2)] with x hx
    linarith
  have hEL : ∀ᶠ L : ℝ in atTop, (6 * Real.log 2 ≤ L ∧ 3 ≤ L) ∧ Cflat * Real.log L ≤ L ^ κ ∧
      (3 : ℝ) ^ θ' * L ^ θ ≤ L ^ θ' ∧ (3 : ℝ) ^ (1 - κ) * L ^ (1 / 2 : ℝ) ≤ L ^ (1 - κ) := by
    have h4 := ev_gap (a := θ' - θ) (b := θ) (K := (3 : ℝ) ^ θ') (by linarith)
    have h5 := ev_gap (a := 1 / 2 - κ) (b := 1 / 2) (K := (3 : ℝ) ^ (1 - κ)) (by linarith)
    filter_upwards [eventually_ge_atTop (6 * Real.log 2), eventually_ge_atTop (3 : ℝ),
      ev_log hκ hCflatpos, h4, h5] with L hL1 hL2 hL3 hL4 hL5
    refine ⟨⟨hL1, hL2⟩, hL3, ?_, ?_⟩
    · have : θ + (θ' - θ) = θ' := by ring
      rwa [this] at hL4
    · have : (1 / 2 : ℝ) + (1 / 2 - κ) = 1 - κ := by ring
      rwa [this] at hL5
  have hev : ∀ᶠ x : ℝ in atTop, (1 < x ∧ x3 ≤ x) ∧ max x1 x2 ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      ((6 * Real.log 2 ≤ Real.log x ∧ 3 ≤ Real.log x) ∧ Cflat * Real.log (Real.log x) ≤ Real.log x ^ κ ∧
      (3 : ℝ) ^ θ' * Real.log x ^ θ ≤ Real.log x ^ θ' ∧
      (3 : ℝ) ^ (1 - κ) * Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x ^ (1 - κ)) :=
    ((eventually_gt_atTop (1 : ℝ)).and (eventually_ge_atTop x3)).and
      (hE1.and (Real.tendsto_log_atTop.eventually hEL))
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 hev
  refine ⟨(|C1| + |C2|) * (3 : ℝ) ^ Asv + |K3|, X0, ?_⟩
  intro x hx y hy1 hy2 T X hT hTX w hw1 hw2 z hz
  obtain ⟨⟨hx1, hx3⟩, hx0, ⟨hL6, hL3⟩, hflat, hth, hhalf⟩ := hX0 x hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hsqrt : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hypos : 0 < y := by linarith
  -- `log y ≥ L / 3`
  have hlogy : Real.log x / 3 ≤ Real.log y := by
    have h1' : Real.log (x ^ (1 / 2 : ℝ) / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy1
    rw [Real.log_div hsqrt.ne' (by norm_num), Real.log_rpow hxpos] at h1'
    linarith
  have hlogyL : Real.log y ≤ Real.log x := Real.log_le_log hypos hy2
  have hlogy1 : 1 ≤ Real.log y := by linarith
  have hlogypos : 0 < Real.log y := by linarith
  have hL3pos : 0 < Real.log x / 3 := by linarith
  -- the data `X`
  have hTX' := hTX
  obtain ⟨e, he, himg, hXe⟩ := hTX'
  have hXK : X.K = K0 := by
    rw [← hT, ← himg, Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have h8c : (1 : ℝ) ≤ 8 * c := by linarith
  have hLk : 0 ≤ Real.log x ^ κ := Real.rpow_nonneg hLpos.le _
  have hwX : ∀ i : Fin X.K, X.w i = Real.log x ^ κ * (8 * c) ^ ((e i : ℕ)) := fun i => (hXe i).2
  -- the band hypothesis at the scale `y`
  have hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := by
    intro i
    rw [(hXe i).1, (hXe i).2]
    rfl
  have hspace : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j := by
    intro i j hij
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have hlt' : (e i : ℕ) < (e j : ℕ) := he hlt
    rw [hwX i, hwX j]
    have hpow : (8 * c) ^ ((e i : ℕ) + 1) ≤ (8 * c) ^ ((e j : ℕ)) := pow_le_pow_right₀ h8c (by omega)
    calc 8 * c * (Real.log x ^ κ * (8 * c) ^ ((e i : ℕ))) = Real.log x ^ κ * (8 * c) ^ ((e i : ℕ) + 1) := by
          ring
      _ ≤ Real.log x ^ κ * (8 * c) ^ ((e j : ℕ)) := mul_le_mul_of_nonneg_left hpow hLk
  have hflat' : ∀ i : Fin X.K, Cflat * Real.log (Real.log y) ≤ X.w i := by
    intro i
    rw [hwX i]
    have h1' : Real.log (Real.log y) ≤ Real.log (Real.log x) := Real.log_le_log hlogypos hlogyL
    have h2' : (1 : ℝ) ≤ (8 * c) ^ ((e i : ℕ)) := one_le_pow₀ h8c
    calc Cflat * Real.log (Real.log y) ≤ Cflat * Real.log (Real.log x) :=
          mul_le_mul_of_nonneg_left h1' hCflatpos.le
      _ ≤ Real.log x ^ κ := hflat
      _ = Real.log x ^ κ * 1 := by ring
      _ ≤ Real.log x ^ κ * (8 * c) ^ ((e i : ℕ)) := mul_le_mul_of_nonneg_left h2' hLk
  have hthy : Real.log x ^ θ ≤ Real.log y ^ θ' := by
    have h1' : (Real.log x / 3) ^ θ' ≤ Real.log y ^ θ' := Real.rpow_le_rpow hL3pos.le hlogy hθ'pos.le
    rw [Real.div_rpow hLpos.le (by norm_num)] at h1'
    have h3' : 0 < (3 : ℝ) ^ θ' := Real.rpow_pos_of_pos (by norm_num) _
    have h2' : Real.log x ^ θ ≤ Real.log x ^ θ' / (3 : ℝ) ^ θ' := by
      rw [le_div_iff₀ h3']; linarith
    linarith
  have hcw : ∀ i : Fin X.K, c * X.w i ≤ Real.log y ^ θ' := by
    intro i
    have h1' : c * MobPlan.bw x κ c (e i : ℕ) ≤ Real.log x ^ θ :=
      (MobPins1034.nstar_iff x κ θ c hx1 hc1 (e i : ℕ)).mp (e i).isLt
    rw [(hXe i).2]
    exact h1'.trans hthy
  have hBH : Cof2Plan.BandHyp c θ' Cflat y X := ⟨hband, hspace, hflat', hcw⟩
  -- the coefficient bounds (AmpBridge (iii) for `|ρ_T b| ≤ 1`)
  have hT1 : 1 ≤ T.card := by rw [hT]; exact hK0
  have hγ : ∀ h : ℕ, ‖MobPlan.gamT x κ θ c T (OmModel.zOm z) h‖ ≤ 1 :=
    (hAB.2.2.1 x κ θ c hx1.le hc1 T X hT1 hTX (OmModel.zOm z) (norm_zOm_le hz)).2.2
  -- the range of `w` at the scale `y`
  have hw1' : Real.log y ≤ w := le_trans hlogyL hw1
  have hw2' : w ≤ Real.exp (Real.log y ^ (1 - κ)) := by
    have h1' : (Real.log x / 3) ^ (1 - κ) ≤ Real.log y ^ (1 - κ) :=
      Real.rpow_le_rpow hL3pos.le hlogy (by linarith)
    rw [Real.div_rpow hLpos.le (by norm_num)] at h1'
    have h3' : 0 < (3 : ℝ) ^ (1 - κ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2' : Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x ^ (1 - κ) / (3 : ℝ) ^ (1 - κ) := by
      rw [le_div_iff₀ h3']; linarith
    exact hw2.trans (Real.exp_le_exp.mpr (by linarith))
  have hx1y : x1 ≤ y := by have := le_max_left x1 x2; linarith
  have hx2y : x2 ≤ y := by have := le_max_right x1 x2; linarith
  -- E1, E2, E3-E5
  have hE1' := h1 y hx1y X hXK (OmModel.zOm z) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) w hBH (norm_zOm_le hz) hγ hw1' hw2'
  have hE2' := (h2 y hx2y X hXK (OmModel.zOm z) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) w hBH (norm_zOm_le hz) hγ
    hw1' hw2').2.2.2
  have hE3' := h3 x hx3 y hy1 hy2 T X hT hTX w hw1 hw2 z hz
  -- `(log y)^{−Asv} ≤ 3^{Asv} L^{−Asv}`
  have hpow : Real.log y ^ (-Asv) ≤ Real.log x ^ (-Asv) * (3 : ℝ) ^ Asv := by
    have h1' : Real.log y ^ (-Asv) ≤ (Real.log x / 3) ^ (-Asv) :=
      Real.rpow_le_rpow_of_nonpos hL3pos hlogy (by linarith)
    rw [Real.div_rpow hLpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3) Asv,
      div_inv_eq_mul] at h1'
    exact h1'
  -- `(log y)^{C3} ((log y)^{B1})^{−1/3} ≤ (log y)^{−Asv}`
  have hC3B : Real.log y ^ C3 * (Real.log y ^ B1) ^ (-(1 / 3 : ℝ)) ≤ Real.log y ^ (-Asv) := by
    rw [← Real.rpow_mul hlogypos.le, ← Real.rpow_add hlogypos]
    apply Real.rpow_le_rpow_of_exponent_le hlogy1
    rw [hB1]
    have := le_abs_self C3
    linarith
  have hyp0 : 0 ≤ Real.log y ^ (-Asv) := Real.rpow_nonneg hlogypos.le _
  have hxp0 : 0 ≤ Real.log x ^ (-Asv) := Real.rpow_nonneg hLpos.le _
  have h3p : (0 : ℝ) ≤ (3 : ℝ) ^ Asv := Real.rpow_nonneg (by norm_num) _
  have hb1 : C1 * y * Real.log y ^ (-Asv) ≤ |C1| * (3 : ℝ) ^ Asv * y * Real.log x ^ (-Asv) := by
    calc C1 * y * Real.log y ^ (-Asv) ≤ |C1| * y * Real.log y ^ (-Asv) := by
          apply mul_le_mul_of_nonneg_right _ hyp0
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hypos.le
      _ ≤ |C1| * y * (Real.log x ^ (-Asv) * (3 : ℝ) ^ Asv) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) hypos.le)
      _ = |C1| * (3 : ℝ) ^ Asv * y * Real.log x ^ (-Asv) := by ring
  have hb2 : C2 * y * Real.log y ^ C3 * (Real.log y ^ B1) ^ (-(1 / 3 : ℝ)) ≤
      |C2| * (3 : ℝ) ^ Asv * y * Real.log x ^ (-Asv) := by
    have hq0 : 0 ≤ Real.log y ^ C3 * (Real.log y ^ B1) ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hlogypos.le _) (Real.rpow_nonneg (Real.rpow_nonneg hlogypos.le _) _)
    calc C2 * y * Real.log y ^ C3 * (Real.log y ^ B1) ^ (-(1 / 3 : ℝ))
        = C2 * y * (Real.log y ^ C3 * (Real.log y ^ B1) ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ |C2| * y * (Real.log y ^ C3 * (Real.log y ^ B1) ^ (-(1 / 3 : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ hq0
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hypos.le
      _ ≤ |C2| * y * Real.log y ^ (-Asv) :=
          mul_le_mul_of_nonneg_left hC3B (mul_nonneg (abs_nonneg _) hypos.le)
      _ ≤ |C2| * y * (Real.log x ^ (-Asv) * (3 : ℝ) ^ Asv) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) hypos.le)
      _ = |C2| * (3 : ℝ) ^ Asv * y * Real.log x ^ (-Asv) := by ring
  have hb3 : K3 * y * Real.log x ^ (-Asv) ≤ |K3| * y * Real.log x ^ (-Asv) := by
    apply mul_le_mul_of_nonneg_right _ hxp0
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hypos.le
  -- the triangle inequality
  set Sn := Cof2Plan.Sn X (OmModel.zOm z) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) 1 2 y (Cof2.Lw w) with hSn
  set TI := Cof2Plan.TI X (OmModel.zOm z) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) 1 2 y (fun _ => 1)
    (Cof2Plan.Wmod y 1 2 w) with hTI'
  set MT := Cof2Plan.MT X (OmModel.zOm z) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) 1 2 y (fun _ => 1)
    (Cof2Plan.Wmod y 1 2 w) (Real.log y ^ B1) with hMT'
  set S := ∑ n ∈ (Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter (fun n : ℕ => Nat.Coprime n (Cof2Plan.M0 1 2)),
    TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z)) (((n : ℤ) + 2).toNat) *
      ((SqModel.vw 2 w (((n : ℤ) + 2).toNat) : ℝ) : ℂ) with hS
  have htri : ‖Sn - S‖ ≤ ‖Sn - TI‖ + ‖TI - MT‖ + ‖MT - S‖ := by
    have e : Sn - S = (Sn - TI) + (TI - MT) + (MT - S) := by ring
    rw [e]
    have a := norm_add_le (Sn - TI + (TI - MT)) (MT - S)
    have b := norm_add_le (Sn - TI) (TI - MT)
    linarith
  calc ‖Sn - S‖ ≤ ‖Sn - TI‖ + ‖TI - MT‖ + ‖MT - S‖ := htri
    _ ≤ |C1| * (3 : ℝ) ^ Asv * y * Real.log x ^ (-Asv) + |C2| * (3 : ℝ) ^ Asv * y * Real.log x ^ (-Asv) +
        |K3| * y * Real.log x ^ (-Asv) := by
        have a1 := le_trans hE1' hb1
        have a2 := le_trans hE2' hb2
        have a3 := le_trans hE3' hb3
        linarith
    _ = ((|C1| + |C2|) * (3 : ℝ) ^ Asv + |K3|) * y * Real.log x ^ (-Asv) := by ring

/-- The gate shape for (C5): `--uses SqPlan.VrClosed --uses (C4) --uses MobPlan.AmpBridge`. -/
theorem main (hVR : SqPlan.VrClosed) (hMT : OmPlan.OmMarkedTwist) (hAB : MobPlan.AmpBridge) :
    OmPlan.OmMarkedModel :=
  markedModel_of_main (mainTerm_of hVR hMT hAB) hAB

end OmMarkedModel1609
