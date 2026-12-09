import QBound857
import AssemblyHelpers866
import AuditEA
import AuditHeadline
import EngAsmCheck
import AuditEngineFinal
import AuditNS
import NSRoot1191
import NSAsm1191
import AuditC2
import AuditNoShiu
import T3RectB
import T3SplitProof
import T3CountProof
import AuditTypeIFinal
import AuditRoughFinal
import AuditTC
import CofLowRoot1162

/-!
# JointThmCof: Theorems thm:cofactor (Theorem 12) and thm:low (Theorem 36) with a SINGLE `K0`

Formalizes the printed statements of Theorems 12 and 36 with ONE `K0`, ONE `B` (depending on `A` only),
ONE `Cflat0`, ONE `C`, and ONE `x0` shared across both estimates simultaneously, from ONLY the four engine
literature inputs (`ArcsZS.FordZeta`, `ArcsMS.KhaleZF`, `ArcsMS.FordHurwitz`, `ArcsMS.SWIK`) and no axioms
beyond the three standard ones.

Strategy: every component below `EngineBody` (`HBody`, `MajBodyIn`, `ScaleFit`, `DyadicSplit`, `CauchyStep`,
`VIn`) and every non-engine component of `Cof.CofBody` and `Cof2.Cof2Body` already takes `K0` universally.
We lift `QBound857` + `AssemblyProof866` to `EngineBodyAt c κ θ C D cX K0` for every
`K0 ≥ max 1 ⌈(2 * E0 + 2) / κ⌉₊`, pass a common `K0 = max K1 K2` into both displays, and compose with the
existing audited pieces (`AuditTC`, `AuditNS`, `AuditC2`, `AuditEngineFinal`, `AuditTypeIFinal`,
`AuditRoughFinal`). No existing file is modified.
-/

namespace JointThmCof

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex Finset
open EngineAsm EngineAsm.Plan

/-! ## Target definitions (single `K0`, single `B`, single `Cflat0`) -/

/-- Theorem thm:low (lines 1162–1164) with a single `K0`, a single `B` (depending on `A` only),
and a single `Cflat0` for both estimates simultaneously. -/
def JointLowBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (w1 : ℝ) (X : Data) (_ : X.K = K0) (ξ : ℕ → ℂ),
            Cflat * Real.log (Real.log x) ≤ w1 → w1 ≤ Real.log x ^ κ →
            ThmCof.StartBands X c θ x w1 → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
            (∀ g : ℕ → ℂ, ThmCof.MultD g →
              (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - κ)) < (p : ℝ) → g p = -1) →
              ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), ‖ThmCof.Sh X (sig ξ) g ν x h‖ ≤
                C * x * Real.log x ^ (-A)) ∧
            (∀ w : ℝ, Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
              ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                  ‖ThmCof.Sh X (sig ξ)
                    (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h‖ ≤
                C * x * Real.log x ^ (-A))

/-- Theorem thm:cofactor (lines 180–187) with a single `K0` and a single `B` (depending on `A` only)
for both estimates simultaneously, at the standard start `w1 = (log x)^κ`. -/
def JointStdBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ : ℕ → ℂ),
            ThmCof.StartBands X c θ x (Real.log x ^ κ) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
            (∀ g : ℕ → ℂ, ThmCof.MultD g →
              (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - κ)) < (p : ℝ) → g p = -1) →
              ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), ‖ThmCof.Sh X (sig ξ) g ν x h‖ ≤
                C * x * Real.log x ^ (-A)) ∧
            (∀ w : ℝ, Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
              ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                  ‖ThmCof.Sh X (sig ξ)
                    (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h‖ ≤
                C * x * Real.log x ^ (-A))

/-! ## Step 1: EngineBody at any `K0 ≥ max 1 ⌈(2 * E0 + 2) / κ⌉₊` -/

/-- The conclusion of `EngineAsm.EngineBody` at a specified `K0`. -/
def EngineBodyAt (c κ θ C D cX : ℝ) (K0 : ℕ) : Prop :=
  ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
        (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
        (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
        Adm x κ M α →
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
        ‖EngSum X ν M N γ ξ α β‖ ≤ Ch * x * Real.log x ^ (-D)

/-- `QBound857.qBound` generalized to every `K0 ≥ max 1 ⌈(2 * E0 + 2) / κ⌉₊`. -/
private theorem qBoundAt (hAdm : AdmBasic) (hH : EngineHead.HBody) (hMaj : MajBodyIn) (hV : VIn)
    (c κ θ C D cX : ℝ) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1)
    (hC : 0 ≤ C) (hD : 0 < D) (hcX : 0 < cX)
    (K0 : ℕ) (hK0ge : max 1 ⌈(2 * ((2 * D + 2) + 2 * C + 1) + 2) / κ⌉₊ ≤ K0) :
    let F : ℝ := 2 * D + 2
    let E0 : ℝ := F + 2 * C + 1
    let A0 : ℝ := E0 + 2
    ∃ hK0 : 1 ≤ K0,
      ∀ (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ), Cutoffs η0 ψ ηm ψm T0 →
        ∃ v0 v1 : ℝ, 0 < v0 ∧ 0 < v1 ∧
        ∃ Cflat0 : ℝ, 1 ≤ Cflat0 ∧ 20 * ((K0 : ℝ) + 3 * A0 + E0 + 2) ≤ Cflat0 ∧
        ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
          ∃ Ch x0 : ℝ, 0 ≤ Ch ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ)
              (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
              RootHyp K0 hK0 c κ θ A0 Cflat 4 (K0 : ℝ) ηm (Real.log x) ψ X hX k →
              k.η = η0 → X.J = ⌊Real.log x ^ κ⌋₊ →
              x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
              (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
              (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
                ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) →
                  ¬ (p : ℤ) ∣ s) →
              (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
              (∀ i : Fin X.K, v0 ≤ Vb X i ∧ Vb X i ≤ v1) ∧
              ‖QXi X k ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-F) := by
  intro F E0 A0
  have hE0def : E0 = F + 2 * C + 1 := rfl
  have hK0 : 1 ≤ K0 := le_trans (le_max_left _ _) hK0ge
  have hFpos : 0 < F := by dsimp [F]; linarith
  have hE0 : 0 < E0 := by dsimp [E0, F]; linarith
  have hA0 : 1 ≤ A0 := by dsimp [A0, E0, F]; linarith
  have hE0A0 : E0 + 1 < A0 := by dsimp [A0]; linarith
  have hK0pos : (0 : ℝ) < (K0 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hK0)
  have hK0nn : (0 : ℝ) ≤ (K0 : ℝ) := hK0pos.le
  have hK0κ : 2 * E0 + 2 ≤ κ * (K0 : ℝ) := by
    have h1 : (2 * E0 + 2) / κ ≤ (⌈(2 * E0 + 2) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 * E0 + 2) / κ⌉₊ : ℝ) ≤ (K0 : ℝ) :=
      Nat.cast_le.2 (le_trans (le_max_right _ _) hK0ge)
    have h3 := (div_le_iff₀ hκ).1 (le_trans h1 h2)
    linarith
  refine ⟨hK0, ?_⟩
  intro η0 ψ ηm ψm T0 hCut
  obtain ⟨_hηm, _hψm, _hT0, hη0s, _hη0c, hη0z, _hη0b, _hη0p, hψs, hψc, hψb, hψT, hψ1⟩ := hCut
  obtain ⟨v0, v1, W0, hv0, hVb⟩ := hV c hc
  refine ⟨v0, max v1 1, hv0, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  obtain ⟨Cm, hCm⟩ := hMaj K0 hK0 c κ θ A0 C F 4 (K0 : ℝ) ηm cX v0 η0 ψ hη0s hη0z hψs hψc
    hc hκ hθ hθκ hA0 hC hFpos (by norm_num) hK0pos hcX hv0
  refine ⟨max (max 1 (20 * ((K0 : ℝ) + 3 * A0 + E0 + 2))) Cm,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro Cflat hCflat ν hν
  have hCf1 : 1 ≤ Cflat := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCflat
  have hCf20 : 20 * ((K0 : ℝ) + 3 * A0 + E0 + 2) ≤ Cflat :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCflat
  have hCfm : Cm ≤ Cflat := le_trans (le_max_right _ _) hCflat
  have hCf3 : 3 * (2 * C + 4 + 3 * A0 + F) ≤ Cflat := by
    nlinarith [hCf20, hK0nn, hA0, hE0, hE0def]
  obtain ⟨Ch1, x1, hH1⟩ := hH ν K0 hK0 c κ θ A0 E0 Cflat 4 (K0 : ℝ) ηm ψm T0 v0 ψ
    hψs hψc hψb hψT hψ1 hν hc hκ hθ hθκ hE0 hE0A0 hK0κ hCf20 (by norm_num) hK0pos hv0
  obtain ⟨Ch2, x2, hM2⟩ := hCm Cflat hCfm ν hν
  obtain ⟨x3, hx3⟩ := QBound857.asym (2 * C + 1 + F)
  refine ⟨3 * max Ch1 0 + max Ch2 0,
    max (max (max 2 x1) (max x2 x3)) (max cX (Real.exp (Real.exp (max W0 0)))),
    add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (le_max_right _ _),
    le_trans (le_max_left 2 x1) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx X hX k M N ξ α β hRoot hkη hJ hM hN hMN hξ hAdmα hβ hβb
  have hxa : max (max 2 x1) (max x2 x3) ≤ x := le_trans (le_max_left _ _) hx
  have hxb : max cX (Real.exp (Real.exp (max W0 0))) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxa
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxa
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxa
  have hxcX : cX ≤ x := le_trans (le_max_left _ _) hxb
  have hxW : Real.exp (Real.exp (max W0 0)) ≤ x := le_trans (le_max_right _ _) hxb
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxW
  have hLW : Real.exp (max W0 0) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxW
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log x := le_trans (Real.one_le_exp (le_max_right _ _)) hLW
  have hLpos : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hlLW : max W0 0 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos _) hLW
    rwa [Real.log_exp] at this
  have hlL0 : 0 ≤ Real.log (Real.log x) := le_trans (le_max_right _ _) hlLW
  obtain ⟨⟨hband, _hspace, hstart, _hJle, hY1, _hBF⟩, _hup, _hlogY, _hcmp, _hηb, _hηz, _hψeq⟩ :=
    id hRoot
  have hVi : ∀ i : Fin X.K, v0 ≤ Vb X i ∧ Vb X i ≤ v1 := by
    intro i
    apply hVb X i (hband i)
    have h1 : Real.log (Real.log x) ≤ Cflat * Real.log (Real.log x) :=
      le_mul_of_one_le_left hlL0 hCf1
    linarith [hstart i, le_max_left W0 0]
  have hv0i : ∀ i : Fin X.K, v0 ≤ Vb X i := fun i => (hVi i).1
  refine ⟨fun i => ⟨(hVi i).1, le_trans (hVi i).2 (le_max_left _ _)⟩, ?_⟩
  obtain ⟨hαs, hαb⟩ := hAdm x κ M α hAdmα
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hMN2 : M * N ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc M * N ≤ cX * x := hMN
      _ ≤ x * x := mul_le_mul_of_nonneg_right hxcX hxpos.le
      _ = x ^ 2 := by ring
  have hP : 0 ≤ k.Y * M * N :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one hY1) hMpos.le) hNpos.le
  have hHB := hH1 x hx1 X hX k M N 1 (Real.log x ^ C) ξ α β hRoot hJ hv0i hM hN hMN2 hξ
    (fun m hm => ⟨(hαs m hm).1.le, (hαs m hm).2⟩) hαb
    (fun s hs => ⟨(hβ s hs).1.le, (hβ s hs).2.1, (hβ s hs).2.2⟩) hβb
  have hMB := hM2 x hx2 X hX k M N ξ α β hRoot hkη hv0i hM hN hMN hξ hAdmα hβ hβb
  have hBr := QBound857.bracket_le (Real.log x) x (BFirst K0 hK0 X hX)
    (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) C E0 A0 F Cflat Ch1 (k.Y * M * N)
    hL1 hxpos rfl hE0def hCf3 (hstart _) (hx3 x hx3') hP
  have hMaj' : ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
      max Ch2 0 * (k.Y * M * N) * Real.log x ^ (-F) :=
    le_trans hMB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
      (Real.rpow_nonneg hLpos.le _))
  calc ‖QXi X k ν M N ξ α β‖
      = ‖(QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β) +
          QMaj X k (Real.log x) A0 ν M N ξ α β‖ := by rw [sub_add_cancel]
    _ ≤ ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ +
          ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ := norm_add_le _ _
    _ ≤ max Ch1 0 * (k.Y * M * N) * (3 * Real.log x ^ (-F)) +
          max Ch2 0 * (k.Y * M * N) * Real.log x ^ (-F) := add_le_add (le_trans hHB hBr) hMaj'
    _ = (3 * max Ch1 0 + max Ch2 0) * (k.Y * M * N) * Real.log x ^ (-F) := by ring

/-- `AssemblyProof866.assembly` generalized to every `K0 ≥ max 1 ⌈(2 * E0 + 2) / κ⌉₊`. -/
theorem engineBodyAt (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (c κ θ C D cX : ℝ) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hgap : 2 * θ + 3 * κ < 1)
    (hC : 0 ≤ C) (hD : 0 < D) (hcX : 0 < cX)
    (K0 : ℕ) (hK0ge : max 1 ⌈(2 * ((2 * D + 2) + 2 * C + 1) + 2) / κ⌉₊ ≤ K0) :
    EngineBodyAt c κ θ C D cX K0 := by
  classical
  let F : ℝ := 2 * D + 2
  let E0 : ℝ := F + 2 * C + 1
  let A0 : ℝ := E0 + 2
  obtain ⟨hK0, hcut⟩ := qBoundAt AuditEA.n45 AuditHeadline.hbody
    (EngAsmCheck.majBodyIn hF hk hf hs) AuditEngineFinal.vin
    c κ θ C D cX hc hκ hθ hgap hC hD hcX K0 hK0ge
  obtain ⟨η0, ψ, ηm, ψm, T0, hcutoff⟩ := AuditEA.n39
  obtain ⟨v0, v1, hv0, hv1, Cflat0, hC0, _hClarge, hafter⟩ := hcut η0 ψ ηm ψm T0 hcutoff
  refine ⟨Cflat0, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨Qch, Qx0, hQch, _hQx0, hbound⟩ := hafter Cflat hCf ν hν
  let B := Real.sqrt (5 * Qch * (v1 ^ 2) ^ K0)
  let Ch := (2 * (K0 : ℝ) + 2) * B * cX
  obtain ⟨xlarge, hlarge⟩ := AssemblyHelpers866.large_threshold ν
  refine ⟨Ch, max Qx0 xlarge, ?_⟩
  intro x hx X hX M N γ ξ α β hb hsp hlo hhi hM hN hMN hγ hξ hα hβ hβnorm
  have hxQ : Qx0 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨hxp, hL, hr⟩ := hlarge x ((le_max_right _ _).trans hx)
  let L := Real.log x
  let X' : Data := { X with J := ⌊L ^ κ⌋₊ }
  have hbands : Bands c Cflat θ x X := ⟨hb, hsp, hlo, hhi⟩
  have hηbd : ∀ t : ℝ, |η0 t| ≤ ηm := fun t => (hcutoff.2.2.2.2.2.2.1 t).2
  have hηsupp : ∀ t : ℝ, t < 1 ∨ 4 < t → η0 t = 0 := hcutoff.2.2.2.2.2.1
  let n : ℕ := ⌈(K0 : ℝ) * L ^ θ / Real.log 2⌉₊ + 1
  let scales : Finset ℕ := (Finset.range n).filter
    (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
  obtain ⟨hav, _hscales, hcard, hroot⟩ := AuditEA.n48 K0 hK0 c κ θ A0 Cflat ηm x η0 ψ X hX
    hc hκ hθ (hC0.trans hCf) hL hηbd hηsupp hbands
  let T : ℕ → ℂ := fun j =>
    ∑ a : Tup X, sig ξ (aval a) * (η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℂ) *
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
          γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
  have hdecomp : EngSum X ν M N γ ξ α β = ∑ j ∈ scales, T j :=
    AuditEA.n49 X ν M N γ ξ α β η0 n hav (hcutoff.2.2.2.2.2.2.2.1 n)
  obtain ⟨hMp, hNp, habslt⟩ := AssemblyHelpers866.mn_large |(ν : ℝ)| M N
    (abs_nonneg _) (hr.trans hM) (hr.trans hN)
  have habs : |(ν : ℝ)| ≤ M * N := habslt.le
  have hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
      ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν := by
    intro m _ kk _ hm hk'
    exact AssemblyHelpers866.support_pos ν m kk M N hMp hNp habs
      ((AuditEA.n45 x κ M α hα).1 m hm).1 (hβ kk hk').1
  have hT : ∀ j ∈ scales, ‖T j‖ ≤ B * M * N * L ^ (-F / 2) := by
    intro j hj
    let k : Kern := ⟨(2 : ℝ) ^ j, 1, η0, ψ, cmpM1 L A0 ((2 : ℝ) ^ j)⟩
    obtain ⟨hV, hQest⟩ := hbound x hxQ X' hX k M N ξ α β (hroot j hj)
      rfl rfl hM hN hMN hξ hα hβ hβnorm
    have hVnz : ∀ i : Fin X'.K, Vb X' i ≠ 0 := fun i => ne_of_gt (hv0.trans_le (hV i).1)
    have hsq := (AuditEA.n50 X' k ν M N γ ξ α β hMp hNp (by dsimp [k]; positivity)
      habs hVnz hηsupp hγ hpos).2.2.2.2.2.2
    change ‖T j‖ ^ 2 ≤ _ at hsq
    have hVP : (∏ i : Fin X'.K, Vb X' i ^ 2) ≤ (v1 ^ 2) ^ K0 := by
      calc _ ≤ ∏ _i : Fin X'.K, v1 ^ 2 := by
            apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
            intro i _
            exact (sq_le_sq₀ (hv0.trans_le (hV i).1).le hv1.le).2 (hV i).2
        _ = _ := by simp [X', hX]
    exact AssemblyHelpers866.block_norm (T j) M N k.Y (∏ i : Fin X'.K, Vb X' i ^ 2)
      Qch ‖QXi X' k ν M N ξ α β‖ L F v1 K0 hMp hNp (by dsimp [k]; positivity)
      (by positivity) hQch (by dsimp [L]; linarith) hVP hsq hQest
  rw [hdecomp]
  exact AssemblyHelpers866.sum_bound_two scales T B M N L θ D F cX x K0
    (Real.sqrt_nonneg _) hcX.le hxp.le (by dsimp [L]; linarith) hθ.le (by linarith)
    rfl hcard hMN hT

/-! ## Step 2: First display at a specified `K0` -/

/-- `NSAsm1191.typeII_of` at a specified `K0` given `EngineBodyAt`. -/
private theorem typeIIAt
    (c κ θ A : ℝ) (fa K0 : ℕ) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1)
    (hA : 0 < A) (hfa : 1 ≤ fa)
    (hEng : EngineBodyAt c κ θ (A + 16) (5 * A + 60) (2 * (fa : ℝ)) K0) :
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ g0 : ℕ → ℂ),
          CofPlan.BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → (∀ n : ℕ, ‖g0 n‖ ≤ 1) →
          ‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c3 x κ g0)‖ ≤ C * x * Real.log x ^ (-A) := by
  have hDT := F991Arith.divisorTail
  have hBT := AuditNS.n49
  have hGF := Grid991.gridFacts
  have hPC := F991Coef.productCoefficient AuditNS.n78
  have hDH := Hyp991.dyadicHypSum Grid991.gridFacts
  have hES := F991Arith.eventualSmooth
  have hCS := F991Arith.coefSupport
  have hCut := AuditNS.n54
  have hRI := AuditNS.n76
  have hAA := Blk991.alphaAdm
  have hBH := Blk991.betaHyp
  have hCF := Blk991.cellFit
  have hCL := NSAsm1191.ceilLedgerNS
  have hθ1 : θ < 1 := by linarith
  have hκ1 : κ < 1 := by linarith
  have hfaR : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
  obtain ⟨Cf0, hEng'⟩ := hEng
  refine ⟨max 1 Cf0, ?_⟩
  intro Cflat hCflat ν hν
  have hCf1 : 1 ≤ Cflat := le_trans (le_max_left _ _) hCflat
  have hCfE : Cf0 ≤ Cflat := le_trans (le_max_right _ _) hCflat
  have hCfpos : 0 < Cflat := by linarith
  obtain ⟨Ch, xh, hEngB⟩ := hEng' Cflat hCfE ν hν
  obtain ⟨Ct, xt, hCt0, hTail⟩ := hBT c θ (A + 16) K0 fa hc hθ hθ1 hfa Cflat hCfpos ν hν
  obtain ⟨Cc, xc, hCutB⟩ := hCut c θ (4 * A + 56) (A + 16) K0 fa hc hθ hθ1 (by linarith)
    (by linarith) hfa Cflat hCfpos ν hν
  obtain ⟨xs, hxs⟩ := hES κ fa hκ1 hfa
  refine ⟨Ct + CofTII.Hfa fa ^ 2 * max Cc 0 + 2 * CofTII.Hfa fa ^ 2 * max Ch 0,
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
  have hH : 0 < Real.log x ^ (A + 16) := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hb1, hb2, hb3, hb4⟩ := id hBand
  have hGs : ∀ S, ‖CofTII.Gs x fa g0 S‖ ≤ 1 := by
    intro S; unfold CofTII.Gs; split_ifs
    · exact hg0 _
    · simp
  have hGam : ∀ h : ℤ, ‖CofTII.Gam γ h‖ ≤ 1 := by
    intro h; unfold CofTII.Gam; split_ifs
    · exact hγ _
    · simp
  have htail : ‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c3 x κ g0) -
      CofPlan.Sfa X ξ γ fa ν x (CofTII.c3H x κ (Real.log x ^ (A + 16)) g0)‖ ≤
      Ct * x * Real.log x ^ (15 - (A + 16)) := by
    refine hTail x hxt X hXK ξ γ _ _ hBand hξ hγ ?_
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.1 hn).1; omega
    exact hDT hRI x κ _ g0 n hH hn1 hg0
  have hfaxν : 0 ≤ (fa : ℝ) * x + (ν : ℝ) := by
    have h1 : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
    have h2 : x ≤ (fa : ℝ) * x := by nlinarith
    linarith
  have hCS' := hCS hRI x κ (Real.log x ^ (A + 16)) fa g0
  have hid : CofPlan.Sfa X ξ γ fa ν x (CofTII.c3H x κ (Real.log x ^ (A + 16)) g0) =
      ∑ ij ∈ CofTII.gR x fa, CofPlan.HypSum X ν (CofTII.gM x ij.1) (CofTII.gM x ij.2) ((fa : ℝ) * x)
        (CofTII.Gam γ) ξ
        (CofTII.dmask (CofTII.gM x ij.1) (CofTII.aZ x κ (CofTII.Gs x fa g0)))
        (CofTII.dmask (CofTII.gM x ij.2) (CofTII.bZ x κ (Real.log x ^ (A + 16)))) := by
    rw [← hDH X ξ γ ν fa x (CofTII.aZ x κ (CofTII.Gs x fa g0))
      (CofTII.bZ x κ (Real.log x ^ (A + 16))) hxe hfa hfaxν hCS'.1 hCS'.2]
    unfold CofPlan.Sfa
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.1 hn).1; omega
    rw [hPC x κ _ fa n g0 hfa hn1 hsm]
    congr 1
  have hGF' := hGF x fa hxe hfa
  have hHf0 : 0 ≤ CofTII.Hfa fa := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlf : 0 ≤ Real.log (2 * (fa : ℝ)) := Real.log_nonneg (by linarith)
    unfold CofTII.Hfa
    have := div_nonneg (add_nonneg hlf (by norm_num : (0 : ℝ) ≤ 3 / 5)) hl2.le
    linarith
  have hCL' := hCL A (Real.log x) Ct (max Cc 0) (max Ch 0) (CofTII.Hfa fa) (CofTII.gR x fa).card
    hA hL1 hCt0 (le_max_right _ _) (le_max_right _ _) hHf0 hGF'.1
  have hJ : 1 ≤ ⌈Real.log x ^ (4 * A + 56)⌉₊ := hCL'.1
  have hx16 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
  have hblock : ∀ ij ∈ CofTII.gR x fa,
      ‖CofPlan.HypSum X ν (CofTII.gM x ij.1) (CofTII.gM x ij.2) ((fa : ℝ) * x) (CofTII.Gam γ) ξ
        (CofTII.dmask (CofTII.gM x ij.1) (CofTII.aZ x κ (CofTII.Gs x fa g0)))
        (CofTII.dmask (CofTII.gM x ij.2) (CofTII.bZ x κ (Real.log x ^ (A + 16))))‖ ≤
      max Cc 0 * x * Real.log x ^ (A + 16 + 8 - (4 * A + 56) / 2) +
        (⌈Real.log x ^ (4 * A + 56)⌉₊ : ℝ) * (max Ch 0 * x * Real.log x ^ (-(5 * A + 60))) := by
    intro ij hij
    obtain ⟨hMi, hMj, hMM⟩ := hGF'.2.1 ij hij
    have hMi1 : 1 ≤ CofTII.gM x ij.1 := le_trans hx16 hMi
    have hMj1 : 1 ≤ CofTII.gM x ij.2 := le_trans hx16 hMj
    have hMi0 : 0 < CofTII.gM x ij.1 := by linarith
    have hMj0 : 0 < CofTII.gM x ij.2 := by linarith
    have hα := hAA x κ (CofTII.gM x ij.1) (CofTII.Gs x fa g0) hx1.le hMi0 hGs
    have hβ := hBH hRI x κ (CofTII.gM x ij.2) (A + 16) hx1 hMj0
    have hαsupp : ∀ m : ℤ, CofTII.dmask (CofTII.gM x ij.1) (CofTII.aZ x κ (CofTII.Gs x fa g0)) m ≠ 0 →
        CofTII.gM x ij.1 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * CofTII.gM x ij.1 := by
      intro m hm
      unfold CofTII.dmask at hm
      split_ifs at hm with h
      · exact h
      · exact absurd rfl hm
    have hcut := hCutB x hxc X hXK (CofTII.gM x ij.1) (CofTII.gM x ij.2) (CofTII.Gam γ) ξ
      (CofTII.dmask (CofTII.gM x ij.1) (CofTII.aZ x κ (CofTII.Gs x fa g0)))
      (CofTII.dmask (CofTII.gM x ij.2) (CofTII.bZ x κ (Real.log x ^ (A + 16))))
      hBand hMi1 hMj1 hGam hξ hαsupp (fun k hk => ⟨(hβ.1 k hk).1, (hβ.1 k hk).2.1⟩) hα.2 hβ.2
    have hcut' := le_trans hcut
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cc 0) hx0)
        (Real.rpow_nonneg hL0.le _))
    have heng : ∀ j ∈ range ⌈Real.log x ^ (4 * A + 56)⌉₊,
        ‖EngSum X ν (CofTII.gM x ij.1) (CofTII.gM x ij.2) (CofTII.Gam γ) ξ
          (CofPlan.cellA (CofTII.gM x ij.1) ⌈Real.log x ^ (4 * A + 56)⌉₊ j
            (CofTII.dmask (CofTII.gM x ij.1) (CofTII.aZ x κ (CofTII.Gs x fa g0))))
          (CofPlan.cellB (CofTII.gM x ij.1) ((fa : ℝ) * x) ⌈Real.log x ^ (4 * A + 56)⌉₊ j
            (CofTII.dmask (CofTII.gM x ij.2) (CofTII.bZ x κ (Real.log x ^ (A + 16)))))‖ ≤
        max Ch 0 * x * Real.log x ^ (-(5 * A + 60)) := by
      intro j hj
      have hcf := hCF x κ (CofTII.gM x ij.1) (CofTII.gM x ij.2) ((fa : ℝ) * x) (A + 16)
        ⌈Real.log x ^ (4 * A + 56)⌉₊ j _ _ hMi0 hJ (Finset.mem_range.1 hj) hα.1
        (fun k hk => ⟨(hβ.1 k hk).1, (hβ.1 k hk).2.1, (hβ.1 k hk).2.2.2⟩) hβ.2
      have he := hEngB x hxh X hXK (CofTII.gM x ij.1) (CofTII.gM x ij.2) (CofTII.Gam γ) ξ _ _
        hb1 hb2 hb3 hb4 hMi hMj hMM hGam hξ hcf.1 hcf.2.1 hcf.2.2
      exact le_trans he
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Ch 0) hx0)
          (Real.rpow_nonneg hL0.le _))
    calc _ = ‖(CofPlan.HypSum X ν (CofTII.gM x ij.1) (CofTII.gM x ij.2) ((fa : ℝ) * x) (CofTII.Gam γ) ξ
            (CofTII.dmask (CofTII.gM x ij.1) (CofTII.aZ x κ (CofTII.Gs x fa g0)))
            (CofTII.dmask (CofTII.gM x ij.2) (CofTII.bZ x κ (Real.log x ^ (A + 16)))) -
          ∑ j ∈ range ⌈Real.log x ^ (4 * A + 56)⌉₊,
            EngSum X ν (CofTII.gM x ij.1) (CofTII.gM x ij.2) (CofTII.Gam γ) ξ
              (CofPlan.cellA (CofTII.gM x ij.1) ⌈Real.log x ^ (4 * A + 56)⌉₊ j
                (CofTII.dmask (CofTII.gM x ij.1) (CofTII.aZ x κ (CofTII.Gs x fa g0))))
              (CofPlan.cellB (CofTII.gM x ij.1) ((fa : ℝ) * x) ⌈Real.log x ^ (4 * A + 56)⌉₊ j
                (CofTII.dmask (CofTII.gM x ij.2) (CofTII.bZ x κ (Real.log x ^ (A + 16)))))) +
          ∑ j ∈ range ⌈Real.log x ^ (4 * A + 56)⌉₊,
            EngSum X ν (CofTII.gM x ij.1) (CofTII.gM x ij.2) (CofTII.Gam γ) ξ
              (CofPlan.cellA (CofTII.gM x ij.1) ⌈Real.log x ^ (4 * A + 56)⌉₊ j
                (CofTII.dmask (CofTII.gM x ij.1) (CofTII.aZ x κ (CofTII.Gs x fa g0))))
              (CofPlan.cellB (CofTII.gM x ij.1) ((fa : ℝ) * x) ⌈Real.log x ^ (4 * A + 56)⌉₊ j
                (CofTII.dmask (CofTII.gM x ij.2) (CofTII.bZ x κ (Real.log x ^ (A + 16)))))‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hcut' (norm_sum_le _ _)
      _ ≤ _ := by
          gcongr
          refine le_trans (Finset.sum_le_sum heng) ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsumB := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hblock)
  rw [Finset.sum_const, nsmul_eq_mul] at hsumB
  have hled := hCL'.2.2
  calc ‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c3 x κ g0)‖
      = ‖(CofPlan.Sfa X ξ γ fa ν x (CofPlan.c3 x κ g0) -
          CofPlan.Sfa X ξ γ fa ν x (CofTII.c3H x κ (Real.log x ^ (A + 16)) g0)) +
          CofPlan.Sfa X ξ γ fa ν x (CofTII.c3H x κ (Real.log x ^ (A + 16)) g0)‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ Ct * x * Real.log x ^ (15 - (A + 16)) +
        ((CofTII.gR x fa).card : ℝ) * (max Cc 0 * x * Real.log x ^ (A + 16 + 8 - (4 * A + 56) / 2) +
          (⌈Real.log x ^ (4 * A + 56)⌉₊ : ℝ) * (max Ch 0 * x * Real.log x ^ (-(5 * A + 60)))) := by
        exact add_le_add htail (by rw [hid]; exact hsumB)
    _ = x * (Ct * Real.log x ^ (15 - (A + 16)) +
          ((CofTII.gR x fa).card : ℝ) * max Cc 0 * Real.log x ^ (A + 16 + 8 - (4 * A + 56) / 2) +
          ((CofTII.gR x fa).card : ℝ) * (⌈Real.log x ^ (4 * A + 56)⌉₊ : ℝ) * max Ch 0 *
            Real.log x ^ (-(5 * A + 60))) := by ring
    _ ≤ x * ((Ct + CofTII.Hfa fa ^ 2 * max Cc 0 + 2 * CofTII.Hfa fa ^ 2 * max Ch 0) *
          Real.log x ^ (-A)) := mul_le_mul_of_nonneg_left hled hx0
    _ = _ := by ring

/-- First display (`Body1` shape) at a specified `K0`. -/
private theorem body1At (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (c κ θ A : ℝ) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hRange : 2 * θ + 3 * κ < 1) (hA : 0 < A)
    (K0 : ℕ) (hK0ge : max 1 ⌈(2 * ((2 * (5 * A + 60) + 2) + 2 * (A + 16) + 1) + 2) / κ⌉₊ ≤ K0) :
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ g g0 : ℕ → ℂ),
          (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
          (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
          (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
          (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Cof.MobType x κ g g0 →
          ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), ‖ThmCof.Sh X (sig ξ) g ν x h‖ ≤
            C * x * Real.log x ^ (-A) := by
  have hK0 : 1 ≤ K0 := le_trans (le_max_left _ _) hK0ge
  have hEng := engineBodyAt hF hk hf hs c κ θ (A + 16) (5 * A + 60) (2 * (1 : ℕ)) hc hκ hθ hRange
    (by linarith) (by linarith) (by norm_num) K0 hK0ge
  obtain ⟨CflatII, hII⟩ := typeIIAt c κ θ A 1 K0 hc hκ hθ hRange hA le_rfl hEng
  obtain ⟨CflatI, hI⟩ := AuditNS.n75 AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody
    (AuditRoughFinal.roughA hk hf) AuditEngineFinal.vin c κ θ A 1 hc hκ hθ hRange hA le_rfl K0 hK0
  refine ⟨max 1 (max CflatI CflatII), ?_⟩
  intro Cflat hCflat ν hν
  have hCflatPos : 0 < Cflat := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hCflat)
  have hCflatI : CflatI ≤ Cflat :=
    (le_max_left CflatI CflatII).trans ((le_max_right 1 _).trans hCflat)
  have hCflatII : CflatII ≤ Cflat :=
    (le_max_right CflatI CflatII).trans ((le_max_right 1 _).trans hCflat)
  obtain ⟨CR, xR, hR⟩ := AuditNS.n72 c κ θ A 1 hc hκ hθ hRange hA le_rfl Cflat hCflatPos ν hν
  obtain ⟨CI, xI, hI'⟩ := hI Cflat hCflatI ν hν
  obtain ⟨CII, xII, hII'⟩ := hII Cflat hCflatII ν hν
  refine ⟨CR + CI + CII, max (max 1 (max xR (max xI xII))) (|(ν : ℝ)| + 1), ?_⟩
  intro x hx X hX ξ g g0 hBand hSep hLo hHi hξ hMob
  have hx0 : max 1 (max xR (max xI xII)) ≤ x := le_of_max_le_left hx
  have hxν : |(ν : ℝ)| + 1 ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := (le_max_left 1 _).trans hx0
  have hxR : xR ≤ x := (le_max_left xR _).trans ((le_max_right 1 _).trans hx0)
  have hxI : xI ≤ x := (le_max_left xI xII).trans
    ((le_max_right xR _).trans ((le_max_right 1 _).trans hx0))
  have hxII : xII ≤ x := (le_max_right xI xII).trans
    ((le_max_right xR _).trans ((le_max_right 1 _).trans hx0))
  have hγ1 := fun h => (AuditTC.n48 X (sig ξ) g ν x h).1
  have hγ2 := fun h => (AuditTC.n48 X (sig ξ) g ν x h).2
  let γ : ℕ → ℂ := fun h =>
    if ThmCof.Sh X (sig ξ) g ν x h = 0 then 0
    else (starRingEnd ℂ) (ThmCof.Sh X (sig ξ) g ν x h) / (‖ThmCof.Sh X (sig ξ) g ν x h‖ : ℂ)
  have hBands : CofPlan.BandHyp c θ Cflat x X := ⟨hBand, hSep, hLo, hHi⟩
  have hError := hR x hxR X ξ γ g g0 hBands hξ hγ1 hMob
  have hFirst := hI' x hxI X hX ξ γ g0 hBands hξ hγ1 hMob.2.1
  have hSecond := hII' x hxII X hX ξ γ g0 hBands hξ hγ1 hMob.2.1
  have hDecomp := NSRoot1191.split_sum AuditNS.n74 X ξ γ g0 1 ν x κ hx1
  have hSplitBound :
      ‖CofPlan.Sfa X ξ γ 1 ν x (CofPlan.c1 x κ g0)‖ ≤
        ‖CofPlan.Sfa X ξ γ 1 ν x (CofPlan.c2 x κ g0)‖ +
          ‖CofPlan.Sfa X ξ γ 1 ν x (CofPlan.c3 x κ g0)‖ := by
    rw [hDecomp]
    simpa only [norm_neg] using
      norm_add_le (-CofPlan.Sfa X ξ γ 1 ν x (CofPlan.c2 x κ g0))
        (CofPlan.Sfa X ξ γ 1 ν x (CofPlan.c3 x κ g0))
  have hTriangle :=
    norm_add_le (CofPlan.Sfa X ξ γ 1 ν x g - CofPlan.Sfa X ξ γ 1 ν x (CofPlan.c1 x κ g0))
      (CofPlan.Sfa X ξ γ 1 ν x (CofPlan.c1 x κ g0))
  rw [sub_add_cancel] at hTriangle
  have key : ‖CofPlan.Sfa X ξ γ 1 ν x g‖ ≤ (CR + CI + CII) * x * Real.log x ^ (-A) := by
    have hTotal := hTriangle.trans
      (add_le_add hError (hSplitBound.trans (add_le_add hFirst hSecond)))
    simpa only [add_mul, add_assoc] using hTotal
  unfold CofPlan.Sfa at key
  have hreg := AuditTC.n45 X (sig ξ) g γ ν x hxν
  rw [hreg, Finset.sum_congr rfl (fun h _ => hγ2 h),
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun h _ => norm_nonneg _))] at key
  exact key

/-! ## Step 3: Second display at a specified `K0` -/

open Cof2T3RectProof in
/-- `Cof2T3RectProof.t3rect` at a specified `K0` given `EngineBodyAt`. -/
private theorem t3rectAt
    (c κ θ D : ℝ) (fa K0 : ℕ) (_hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1)
    (_hD : 0 < D) (hfa : 1 ≤ fa)
    (hE : EngineBodyAt c κ θ 2 D (fa : ℝ) K0) :
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), Cof2Plan.BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ∀ D1 D2 : ℝ, Cof2T3.RectOK x D1 D2 →
            ‖Cof2T3.RectSum X ξ γ fa ν x κ D1 D2‖ ≤ C * x * Real.log x ^ (-D) := by
  have hκ1 : κ < 1 := by linarith
  have hfaR : (0 : ℝ) < (fa : ℝ) := by exact_mod_cast (show 0 < fa by omega)
  obtain ⟨Cflat0, hE2⟩ := hE
  refine ⟨Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨Ch, xe, hE3⟩ := hE2 Cflat hCflat ν hν
  refine ⟨Ch, max (max xe ((2 : ℝ) ^ (30 : ℕ)))
    (max |(ν : ℝ)| (Real.exp (max 1 (Real.log fa) ^ (1 / (1 - κ))))), ?_⟩
  intro x hx X hXK ξ γ hB hξ hγ D1 D2 hR
  have hxe : xe ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx30 : (2 : ℝ) ^ (30 : ℕ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxν : |(ν : ℝ)| ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxs : Real.exp (max 1 (Real.log fa) ^ (1 / (1 - κ))) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  unfold Cof2Plan.BandHyp at hB
  unfold Cof2T3.RectOK at hR
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hR
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx30
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx30
  have hx4 : (4 : ℝ) ≤ x := le_trans (by norm_num) hx30
  have h30 : (2 : ℝ) ≤ x ^ (1 / 30 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hx30 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have h56 : x ^ (1 / 6 : ℝ) ≤ x ^ (1 / 5 : ℝ) / 2 := by
    have hsplit : x ^ (1 / 5 : ℝ) = x ^ (1 / 6 : ℝ) * x ^ (1 / 30 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    rw [hsplit]
    have : 0 ≤ x ^ (1 / 6 : ℝ) := Real.rpow_nonneg hxpos.le _
    nlinarith
  have hU1 : (1 : ℝ) ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hD1pos : 0 < D1 := by linarith
  have hD2pos : 0 < D2 := by linarith
  have h45 : x ^ (1 / 5 : ℝ) * x ^ (4 / 5 : ℝ) = x := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hsm : ∀ p ∈ fa.primeFactors, (p : ℝ) ≤ Rough.Zc x κ := by
    intro p hp
    have hpfa : p ≤ fa := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have hT0pos : (0 : ℝ) < max 1 (Real.log fa) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hlogx : max 1 (Real.log fa) ^ (1 / (1 - κ)) ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hxs
      rwa [Real.log_exp] at h
    have h1 : max 1 (Real.log fa) ≤ Real.log x ^ (1 - κ) := by
      have h2 : (max 1 (Real.log fa) ^ (1 / (1 - κ))) ^ (1 - κ) ≤ Real.log x ^ (1 - κ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hT0pos.le _) hlogx (by linarith)
      rwa [← Real.rpow_mul hT0pos.le, one_div_mul_cancel (sub_pos.mpr hκ1).ne', Real.rpow_one] at h2
    have h3 : Real.log fa ≤ Real.log x ^ (1 - κ) := le_trans (le_max_right _ _) h1
    calc (p : ℝ) ≤ fa := by exact_mod_cast hpfa
      _ = Real.exp (Real.log fa) := (Real.exp_log hfaR).symm
      _ ≤ Real.exp (Real.log x ^ (1 - κ)) := Real.exp_le_exp.mpr h3
      _ = Rough.Zc x κ := rfl
  have hνx : -(ν : ℝ) ≤ x := le_trans (neg_le_abs _) hxν
  rw [rect_eq X ξ γ fa ν x κ D1 D2 hfa hsm hxpos.le hνx hD1pos hR2 hR3]
  have hM : x ^ (1 / 6 : ℝ) ≤ (fa : ℝ) * D1 := by
    have h1 : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
    nlinarith
  have hN : x ^ (1 / 6 : ℝ) ≤ x / D1 := by
    have h1 : x ^ (1 / 5 : ℝ) / 2 ≤ x / D1 := by
      rw [le_div_iff₀ hD1pos]
      have h2 : 0 ≤ x ^ (1 / 5 : ℝ) := Real.rpow_nonneg hxpos.le _
      nlinarith
    linarith
  have hMN : (fa : ℝ) * D1 * (x / D1) ≤ (fa : ℝ) * x := by
    rw [show (fa : ℝ) * D1 * (x / D1) = (fa : ℝ) * x by field_simp]
  have hγ' : ∀ h : ℤ, ‖(fun h : ℤ => γ h.toNat) h‖ ≤ 1 := fun h => hγ _
  have hAdm : Adm x κ ((fa : ℝ) * D1) (alpha x κ fa D1 D2) := by
    refine ⟨0, (fa : ℝ) * D1, (fa : ℝ) * D2, fun s => if s = fa then 1 else 0,
      by rw [abs_zero]; exact hxpos.le, le_rfl, mul_le_mul_of_nonneg_left hR2.le hfaR.le,
      by nlinarith, ?_, fun m => rfl⟩
    intro n
    show ‖(if n = fa then (1 : ℂ) else 0)‖ ≤ 1
    split_ifs <;> simp
  have hβs : ∀ s : ℤ, beta x κ D1 D2 s ≠ 0 → x / D1 < (s : ℝ) ∧ (s : ℝ) ≤ 2 * (x / D1) ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s := by
    intro s hs'
    obtain ⟨h1, h2⟩ := beta_supp hs'
    have hr := beta_rough hs'
    have hspos : (0 : ℤ) < s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (div_nonneg hxpos.le hD1pos.le) h1
      exact_mod_cast this
    refine ⟨h1, ?_, ?_⟩
    · have h3 : 2 * x / D2 ≤ 2 * (x / D1) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) hD1pos hR2.le
      linarith
    · intro p hp hpZ hdvd
      have hdvd' : p ∣ s.toNat := by
        have h4 : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hspos.le
        rw [← h4] at hdvd
        exact Int.natCast_dvd_natCast.mp hdvd
      have hmem : p ∈ s.toNat.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd', by omega⟩
      have h5 : Rough.Zc x κ < (p : ℝ) := hr p hmem
      exact absurd hpZ (not_le.mpr h5)
  have hlogx2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by positivity) hx30
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hβb : ∀ s : ℤ, ‖beta x κ D1 D2 s‖ ≤ Real.log x ^ (2 : ℝ) := by
    intro s
    by_cases hs' : beta x κ D1 D2 s = 0
    · rw [hs', norm_zero]; exact Real.rpow_nonneg (by linarith) _
    obtain ⟨h1, h2⟩ := beta_supp hs'
    have hspos : (0 : ℤ) < s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (div_nonneg hxpos.le hD1pos.le) h1
      exact_mod_cast this
    have hc' : ((s.toNat : ℕ) : ℝ) = (s : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hspos.le]
    have hval : beta x κ D1 D2 s =
        ((Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * ArcsMS.RZ (Rough.Zc x κ) s.toNat : ℝ) : ℂ) := by
      unfold beta; rw [ite_eq_left ⟨h1, h2⟩]
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    have hc0 := cU_nonneg (x ^ (1 / 5 : ℝ)) s.toNat
    have hr0 := RZ_nonneg (Rough.Zc x κ) s.toNat
    have hr1 := RZ_le_one (Rough.Zc x κ) s.toNat
    rw [abs_of_nonneg (mul_nonneg hc0 hr0)]
    have hcl := cU_le_log (x ^ (1 / 5 : ℝ)) s.toNat
    have hks : ((s.toNat : ℕ) : ℝ) ≤ x ^ 2 := by
      rw [hc']
      have h3 : 2 * x / D2 ≤ 4 * x := by
        rw [div_le_iff₀ hD2pos]
        have h7 : (1 : ℝ) / 2 ≤ D2 := by linarith
        have h8 : 4 * x * (1 / 2) ≤ 4 * x * D2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        linarith
      have h9 : 4 * x ≤ x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx4 hxpos.le
      linarith
    have hpos : (0 : ℝ) < ((s.toNat : ℕ) : ℝ) := by rw [hc']; exact_mod_cast hspos
    have hlog : Real.log ((s.toNat : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
      have h4 := Real.log_le_log hpos hks
      rw [Real.log_pow] at h4
      rw [Real.rpow_two]
      push_cast at h4
      have h6 : 2 * Real.log x ≤ Real.log x ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlogx2 (by linarith)
      linarith
    calc Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * ArcsMS.RZ (Rough.Zc x κ) s.toNat
        ≤ Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * 1 := mul_le_mul_of_nonneg_left hr1 hc0
      _ = Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat := mul_one _
      _ ≤ Real.log ((s.toNat : ℕ) : ℝ) := hcl
      _ ≤ Real.log x ^ (2 : ℝ) := hlog
  exact hE3 x hxe X hXK ((fa : ℝ) * D1) (x / D1) (fun h => γ h.toNat) ξ (alpha x κ fa D1 D2)
    (beta x κ D1 D2) hB1 hB2 hB3 hB4 hM hN hMN hγ' hξ hAdm hβs hβb

/-- `Cof2T3Root.t3engine` at a specified `K0`. -/
private theorem t3engineAt
    (c κ θ A Bsep : ℝ) (fa K0 : ℕ) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1)
    (hA : 0 < A) (hfa : 1 ≤ fa) (hK0 : 1 ≤ K0) (hBsep0 : 0 ≤ Bsep)
    (hStrip : ∀ (c κ θ Bsep' : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 →
      1 ≤ fa → 1 ≤ K0 → Bsep ≤ Bsep' → ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), Cof2Plan.BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ‖Cof2T3.Strip X ξ γ fa ν x κ (Cof2T3.Jof x Bsep')‖ ≤ C * x * Real.log x ^ (-A))
    (hE : EngineBodyAt c κ θ 2 (A + Bsep + 1) (fa : ℝ) K0) :
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), Cof2Plan.BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.t3 x κ)‖ ≤ C * x * Real.log x ^ (-A) := by
  have hD : 0 < A + Bsep + 1 := by linarith
  obtain ⟨Cflat0, hRect⟩ := t3rectAt c κ θ (A + Bsep + 1) fa K0 hc hκ hθ hθκ hD hfa hE
  refine ⟨max Cflat0 1, fun Cflat hCflat ν hν => ?_⟩
  have hC0 : Cflat0 ≤ Cflat := le_trans (le_max_left _ _) hCflat
  have hC1 : 0 < Cflat := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hCflat)
  obtain ⟨Ch, x1, hR1⟩ := hRect Cflat hC0 ν hν
  obtain ⟨c1, x2, hc1, hC2⟩ := Cof2T3CountProof.t3count κ Bsep fa ν hκ hBsep0 hfa hν
  obtain ⟨Cs, x3, hS3⟩ := hStrip c κ θ Bsep fa K0 hc hκ hθ hθκ hfa hK0 le_rfl Cflat hC1 ν hν
  refine ⟨c1 * |Ch| + Cs, max (max x1 x2) (max x3 3), fun x hx X hXK ξ γ hB hξ hγ => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hxnn : 0 ≤ x := by linarith
  set B0 : ℝ := |Ch| * x * Real.log x ^ (-(A + Bsep + 1)) with hB0
  have hB0nn : 0 ≤ B0 := by
    have : 0 ≤ Real.log x ^ (-(A + Bsep + 1)) := Real.rpow_nonneg hL.le _
    positivity
  have hrect : ∀ D1 D2 : ℝ, Cof2T3.RectOK x D1 D2 → ‖Cof2T3.RectSum X ξ γ fa ν x κ D1 D2‖ ≤ B0 := by
    intro D1 D2 h
    have h1 := hR1 x hx1 X hXK ξ γ hB hξ hγ D1 D2 h
    have hp : 0 ≤ x * Real.log x ^ (-(A + Bsep + 1)) := mul_nonneg hxnn (Real.rpow_nonneg hL.le _)
    have h2 : Ch * x * Real.log x ^ (-(A + Bsep + 1)) ≤ B0 := by
      rw [hB0, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self Ch) hp
    exact le_trans h1 h2
  have hcells := hC2 x hx2 X ξ γ B0 hB0nn hrect
  have hstrip := hS3 x hx3 X hXK ξ γ hB hξ hγ
  have key : c1 * Real.log x ^ (Bsep + 1) * B0 = c1 * |Ch| * x * Real.log x ^ (-A) := by
    have hpow : Real.log x ^ (Bsep + 1) * Real.log x ^ (-(A + Bsep + 1)) = Real.log x ^ (-A) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
    calc c1 * Real.log x ^ (Bsep + 1) * B0
        = c1 * |Ch| * x * (Real.log x ^ (Bsep + 1) * Real.log x ^ (-(A + Bsep + 1))) := by
          rw [hB0]; ring
      _ = c1 * |Ch| * x * Real.log x ^ (-A) := by rw [hpow]
  rw [Cof2T3SplitProof.t3split X ξ γ fa ν x κ (Cof2T3.Jof x Bsep)]
  calc ‖Cof2T3.Cells X ξ γ fa ν x κ (Cof2T3.Jof x Bsep) +
          Cof2T3.Strip X ξ γ fa ν x κ (Cof2T3.Jof x Bsep)‖
      ≤ ‖Cof2T3.Cells X ξ γ fa ν x κ (Cof2T3.Jof x Bsep)‖ +
          ‖Cof2T3.Strip X ξ γ fa ν x κ (Cof2T3.Jof x Bsep)‖ := norm_add_le _ _
    _ ≤ c1 * |Ch| * x * Real.log x ^ (-A) + Cs * x * Real.log x ^ (-A) := by
        rw [← key]; exact add_le_add hcells hstrip
    _ = (c1 * |Ch| + Cs) * x * Real.log x ^ (-A) := by ring

/-- Second display (`Body2` shape) at a specified `K0`, with `B` depending on `A` only. -/
private theorem body2At (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, ∀ (c κ θ : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 →
      ∃ Kmin : ℕ, 1 ≤ Kmin ∧ ∀ K0 : ℕ, Kmin ≤ K0 →
        ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
          ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (_ : X.K = K0) (ξ : ℕ → ℂ) (w : ℝ),
              (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
              (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
              (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
              (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
              (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
              Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
              ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                  ‖ThmCof.Sh X (sig ξ)
                    (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h‖ ≤
                C * x * Real.log x ^ (-A) := by
  obtain ⟨C3, hC3⟩ := AuditC2.n49 AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody AuditEngineFinal.vin
  obtain ⟨c0, hc0⟩ := AuditC2.n52 (AuditRoughFinal.roughA hk hf) AuditEngineFinal.vin
  obtain ⟨Bsep, hBsep0, hStrip⟩ := AuditC2.n104 A hA
  refine ⟨2 * (3 * A + 3 * |C3| + |c0| + 3), ?_⟩
  intro c κ θ hc hκ hθ hθκ
  let Kmin : ℕ := max 1 ⌈(2 * ((2 * (A + Bsep + 1) + 2) + 2 * (2 : ℝ) + 1) + 2) / κ⌉₊
  refine ⟨Kmin, le_max_left _ _, ?_⟩
  intro K0 hK0ge
  have hK0 : 1 ≤ K0 := le_trans (le_max_left _ _) hK0ge
  have hEng := engineBodyAt hF hk hf hs c κ θ 2 (A + Bsep + 1) (1 : ℕ) hc hκ hθ hθκ
    (by norm_num) (by linarith) (by norm_num) K0 hK0ge
  obtain ⟨Cf3, hCf3⟩ := t3engineAt c κ θ A Bsep 1 K0 hc hκ hθ hθκ hA le_rfl hK0 hBsep0 hStrip hEng
  refine ⟨max Cf3 (10 * (3 * A + 3 * |C3| + |c0| + 3) + 1), ?_⟩
  intro Cflat hCflat ν hν
  set B1 : ℝ := 3 * A + 3 * |C3| + |c0| + 3 with hB1def
  have hB1 : 0 ≤ B1 := by positivity
  have hB3 : 3 ≤ B1 := by
    rw [hB1def]; have := abs_nonneg C3; have := abs_nonneg c0; linarith
  have hCf : 10 * B1 + 1 ≤ Cflat := le_trans (le_max_right _ _) hCflat
  have hCf0 : 0 < Cflat := by linarith
  have hAc : A + c0 ≤ B1 := by
    have := le_abs_self c0; have := abs_nonneg C3; linarith
  have hAC : 3 * A + 3 * C3 ≤ B1 := by
    have := le_abs_self C3; have := abs_nonneg c0; linarith
  obtain ⟨C1, x1, h1⟩ := AuditC2.n58 c κ θ A 1 K0 hc hκ hθ hθκ hA le_rfl Cflat hCf0 ν hν
  obtain ⟨C2, x2, h2⟩ := hCf3 Cflat (le_trans (le_max_left _ _) hCflat) ν hν
  obtain ⟨C4, x4, h4⟩ := AuditC2.n60 c κ θ A 1 K0 hc hκ hθ hθκ hA le_rfl Cflat hCf0 ν hν
  obtain ⟨C5, x5, h5⟩ := AuditC2.n62.2.2 c κ θ A 1 K0 hc hκ hθ hθκ hA le_rfl Cflat hCf0 ν hν
  obtain ⟨C6, x6, h6⟩ := hC3 c κ θ 1 K0 B1 hc hκ hθ hθκ le_rfl hK0 hB1 Cflat hCf0 (by linarith) ν hν
  obtain ⟨C7, x7, h7⟩ := hc0 c κ θ A 1 K0 B1 hc hκ hθ hθκ hA le_rfl hK0 hAc Cflat hCf0 ν hν
  refine ⟨|C1| + |C2| + |C4| + |C5| + 4 * |C6| + 3 * |C7|,
    max (max (max (max x1 x2) (max x4 x5)) (max (max x6 x7) (Real.exp 1))) (|(ν : ℝ)| + 1), ?_⟩
  intro x hx X hXK ξ w hb hsp hfl hth hξ hw1 hw2
  have hx0 : max (max (max x1 x2) (max x4 x5)) (max (max x6 x7) (Real.exp 1)) ≤ x :=
    le_of_max_le_left hx
  have hxν : |(ν : ℝ)| + 1 ≤ x := le_of_max_le_right hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx0)
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx0)
  have hx4 : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx0)
  have hx5 : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx0)
  have hx6 : x6 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hx0)
  have hx7 : x7 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hx0)
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx0)
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hxone : 1 ≤ x := le_trans (by have := Real.add_one_le_exp 1; linarith) hxe
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hL0 : 0 < Real.log x := lt_of_lt_of_le one_pos hL
  have hLw : Real.log x ≤ w := by
    have : Real.log x ^ (1 : ℝ) ≤ Real.log x ^ (2 * B1) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    rw [Real.rpow_one] at this; linarith
  have hbh : Cof2Plan.BandHyp c θ Cflat x X := ⟨hb, hsp, hfl, hth⟩
  have hs0 : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hxpos.le (Real.rpow_nonneg hL0.le _)
  let G : ℕ → ℂ := fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)
  have hγ1 := fun h => (AuditTC.n48 X (sig ξ) G ν x h).1
  have hγ2 := fun h => (AuditTC.n48 X (sig ξ) G ν x h).2
  set γ : ℕ → ℂ := fun h =>
    if ThmCof.Sh X (sig ξ) G ν x h = 0 then 0
    else starRingEnd ℂ (ThmCof.Sh X (sig ξ) G ν x h) / ((‖ThmCof.Sh X (sig ξ) G ν x h‖ : ℝ) : ℂ)
  have e1 := AuditNoShiu.absorb (le_of_le_of_eq (h1 x hx1 X hXK ξ γ hbh hξ hγ1) (by ring)) hs0 le_rfl
  have e2 := AuditNoShiu.absorb (le_of_le_of_eq (h2 x hx2 X hXK ξ γ hbh hξ hγ1) (by ring)) hs0 le_rfl
  have e4 := AuditNoShiu.absorb (le_of_le_of_eq (h4 x hx4 X hXK ξ γ hbh hξ hγ1) (by ring)) hs0 le_rfl
  have e5 := AuditNoShiu.absorb (le_of_le_of_eq (h5 x hx5 X hXK ξ γ w hbh hξ hγ1 hLw hw2) (by ring)) hs0 le_rfl
  obtain ⟨f1, f2, f3, f4⟩ := h6 x hx6 X hXK ξ γ w hbh hξ hγ1 hLw hw2
  obtain ⟨g1, g2, g3⟩ := h7 x hx7 X hXK ξ γ w hbh hξ hγ1 hw1 hw2
  have hst : x * (Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) ≤ x * Real.log x ^ (-A) :=
    mul_le_mul_of_nonneg_left (AuditNoShiu.expo hL hAC) hxpos.le
  have hs6 : 0 ≤ x * (Real.log x ^ C3 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) :=
    mul_nonneg hxpos.le (mul_nonneg (Real.rpow_nonneg hL0.le _)
      (Real.rpow_nonneg (Real.rpow_nonneg hL0.le _) _))
  have k1 := AuditNoShiu.absorb (le_of_le_of_eq f1 (by ring)) hs6 hst
  have k2 := AuditNoShiu.absorb (le_of_le_of_eq f2 (by ring)) hs6 hst
  have k3 := AuditNoShiu.absorb (le_of_le_of_eq f3 (by ring)) hs6 hst
  have k4 := AuditNoShiu.absorb (le_of_le_of_eq f4 (by ring)) hs6 hst
  have m1 := AuditNoShiu.absorb (le_of_le_of_eq g1 (by ring)) hs0 le_rfl
  have m2 := AuditNoShiu.absorb (le_of_le_of_eq g2 (by ring)) hs0 le_rfl
  have m3 := AuditNoShiu.absorb (le_of_le_of_eq g3 (by ring)) hs0 le_rfl
  have hVa := AuditC2.n37 x κ (fun n => TypeI.Fb X (sig ξ) γ (((1 : ℕ) * (n : ℤ) + ν).toNat)) hxone
  have hsplit : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        G n * TypeI.Fb X (sig ξ) γ (((1 : ℕ) * (n : ℤ) + ν).toNat)) =
      Cof2Plan.Sn X ξ γ 1 ν x (Cof2Plan.pp x κ) + Cof2Plan.Sn X ξ γ 1 ν x (Cof2Plan.t3 x κ)
      + (Cof2Plan.Sn X ξ γ 1 ν x (Cof2Plan.t1 x κ) - Cof2Plan.Sn X ξ γ 1 ν x (Cof2Plan.t2 x κ) -
          (Cof2Plan.TI X ξ γ 1 ν x (fun n => Real.log (n : ℝ)) (Cof2Plan.W1a x κ 1 ν) +
            Cof2Plan.TI X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.W1 x κ 1 ν) -
            Cof2Plan.TI X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.W2 x κ 1 ν)))
      + (Cof2Plan.TI X ξ γ 1 ν x (fun n => Real.log (n : ℝ)) (Cof2Plan.W1a x κ 1 ν) -
          Cof2Plan.MT X ξ γ 1 ν x (fun n => Real.log (n : ℝ)) (Cof2Plan.W1a x κ 1 ν) (Real.log x ^ B1))
      + (Cof2Plan.TI X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.W1 x κ 1 ν) -
          Cof2Plan.MT X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.W1 x κ 1 ν) (Real.log x ^ B1))
      - (Cof2Plan.TI X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.W2 x κ 1 ν) -
          Cof2Plan.MT X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.W2 x κ 1 ν) (Real.log x ^ B1))
      - (Cof2Plan.TI X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.Wmod x 1 ν w) -
          Cof2Plan.MT X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.Wmod x 1 ν w) (Real.log x ^ B1))
      - (Cof2Plan.Sn X ξ γ 1 ν x (Cof2.Lw w) -
          Cof2Plan.TI X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.Wmod x 1 ν w))
      + Cof2Plan.MT X ξ γ 1 ν x (fun n => Real.log (n : ℝ)) (Cof2Plan.W1a x κ 1 ν) (Real.log x ^ B1)
      - Cof2Plan.MT X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.W2 x κ 1 ν) (Real.log x ^ B1)
      + (Cof2Plan.MT X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.W1 x κ 1 ν) (Real.log x ^ B1) -
          Cof2Plan.MT X ξ γ 1 ν x (fun _ => 1) (Cof2Plan.Wmod x 1 ν w) (Real.log x ^ B1)) := by
    have hdiff : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          G n * TypeI.Fb X (sig ξ) γ (((1 : ℕ) * (n : ℤ) + ν).toNat)) =
        (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((1 : ℕ) * (n : ℤ) + ν).toNat)) -
          Cof2Plan.Sn X ξ γ 1 ν x (Cof2.Lw w) := by
      unfold Cof2Plan.Sn
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      dsimp [G]; push_cast; ring
    rw [hdiff, hVa]
    unfold Cof2Plan.Sn
    ring
  have key : ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        G n * TypeI.Fb X (sig ξ) γ (((1 : ℕ) * (n : ℤ) + ν).toNat)‖ ≤
      (|C1| + |C2| + |C4| + |C5| + 4 * |C6| + 3 * |C7|) * x * Real.log x ^ (-A) := by
    rw [hsplit]
    have ht : (|C1| + |C2| + |C4| + |C5| + 4 * |C6| + 3 * |C7|) * x * Real.log x ^ (-A) =
        |C1| * (x * Real.log x ^ (-A)) + |C2| * (x * Real.log x ^ (-A)) + |C4| * (x * Real.log x ^ (-A)) +
        |C5| * (x * Real.log x ^ (-A)) + 4 * (|C6| * (x * Real.log x ^ (-A))) +
        3 * (|C7| * (x * Real.log x ^ (-A))) := by ring
    rw [ht]
    refine (AuditNoShiu.tri _ _ _ _ _ _ _ _ _ _ _).trans ?_
    linarith [e1, e2, e4, e5, k1, k2, k3, k4, m1, m2, m3]
  have hreg := AuditTC.n45 X (sig ξ) G γ ν x hxν
  rw [hreg, Finset.sum_congr rfl (fun h _ => hγ2 h),
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun h _ => norm_nonneg _))] at key
  exact key

/-! ## Step 4: Main single-`K0` theorems (Theorems 36 and 12) -/

/-- Theorem thm:low (Theorem 36) with ONE `K0`, ONE `B` (depending on `A` only), and ONE `Cflat0`
for both displays simultaneously, from the four engine literature inputs only. -/
theorem low (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) : JointLowBody := by
  intro A hA
  obtain ⟨B, hB2⟩ := body2At hF hk hf hs A hA
  refine ⟨B, ?_⟩
  intro c κ θ hc hθ hθ2 hκ hκθ hκ3
  have h23 : 2 * θ + 3 * κ < 1 := by linarith
  obtain ⟨K2, hK2, hBody2⟩ := hB2 c κ θ hc hκ hθ h23
  let K1 : ℕ := max 1 ⌈(2 * ((2 * (5 * A + 60) + 2) + 2 * (A + 16) + 1) + 2) / κ⌉₊
  let K0 : ℕ := max K1 K2
  have hK0 : 1 ≤ K0 := le_trans hK2 (le_max_right K1 K2)
  obtain ⟨Cf1, hCf1⟩ := body1At hF hk hf hs c κ θ A hc hκ hθ h23 hA K0 (le_max_left K1 K2)
  obtain ⟨Cf2, hCf2⟩ := hBody2 K0 (le_max_right K1 K2)
  refine ⟨K0, hK0, max 0 (max Cf1 Cf2), ?_⟩
  intro Cflat hCflat ν hν
  have hCf0 : 0 ≤ Cflat := le_trans (le_max_left _ _) hCflat
  obtain ⟨C1, x1, hx1⟩ := hCf1 Cflat (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hCflat)) ν hν
  obtain ⟨C2, x2, hx2⟩ := hCf2 Cflat (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hCflat)) ν hν
  refine ⟨max C1 C2, max (max x1 x2) (Real.exp 1), ?_⟩
  intro x hx w1 X hXK ξ hw1 _hw1u hSB hξ
  have hx1' : x1 ≤ x := le_trans (le_max_left _ _) (le_of_max_le_left hx)
  have hx2' : x2 ≤ x := le_trans (le_max_right _ _) (le_of_max_le_left hx)
  have hxe : Real.exp 1 ≤ x := le_of_max_le_right hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe; rw [Real.log_exp] at this; linarith
  have hw10 : 0 ≤ w1 := le_trans (mul_nonneg hCf0 (CofLowRoot1162.loglog_nonneg hxe)) hw1
  obtain ⟨hB1, hB2', hB3, hB4⟩ := AuditTC.n51 X c θ x w1 Cflat (by linarith) hw10 hw1 hSB
  have hfac : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hxpos.le (Real.rpow_nonneg hLpos.le _)
  constructor
  · intro g hg hgp
    have h := hx1 x hx1' X hXK ξ g g hB1 hB2' hB3 hB4 hξ (AuditTC.n53 x κ g hg hgp)
    exact le_trans h (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hfac)
  · intro w hwB hwZ
    have h := hx2 x hx2' X hXK ξ w hB1 hB2' hB3 hB4 hξ hwB hwZ
    exact le_trans h (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hfac)

/-- Theorem thm:cofactor (Theorem 12) with ONE `K0` and ONE `B` (depending on `A` only)
for both displays simultaneously, from the four engine literature inputs only. -/
theorem std (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) : JointStdBody := by
  intro A hA
  obtain ⟨B, hLow⟩ := low hF hk hf hs A hA
  refine ⟨B, ?_⟩
  intro c κ θ hc hθ hθ2 hκ hκθ hκ3
  obtain ⟨K0, hK0, Cflat0, hCf⟩ := hLow c κ θ hc hθ hθ2 hκ hκθ hκ3
  refine ⟨K0, hK0, ?_⟩
  intro ν hν
  obtain ⟨C, x0, hx0⟩ := hCf Cflat0 le_rfl ν hν
  obtain ⟨x1, hx1⟩ := AuditTC.n55 κ Cflat0 hκ
  refine ⟨C, max x0 x1, ?_⟩
  intro x hx X hXK ξ hSB hξ
  exact hx0 x (le_of_max_le_left hx) (Real.log x ^ κ) X hXK ξ
    (hx1 x (le_of_max_le_right hx)) le_rfl hSB hξ

/-- Compatibility check: `JointLowBody` directly implies the previously frozen `Low1Body ∧ Low2Body`. -/
theorem low_implies_old (h : JointLowBody) : ThmCof.Low1Body ∧ ThmCof.Low2Body := by
  constructor
  · intro c κ θ A hc hθ hθ2 hκ hκθ hκ3 hA
    obtain ⟨_B, hB⟩ := h A hA
    obtain ⟨K0, hK0, Cflat0, hCf⟩ := hB c κ θ hc hθ hθ2 hκ hκθ hκ3
    refine ⟨K0, hK0, Cflat0, fun Cflat hCflat ν hν => ?_⟩
    obtain ⟨C, x0, hx⟩ := hCf Cflat hCflat ν hν
    exact ⟨C, x0, fun x hx0 w1 X hXK ξ g hw1 hw1u hSB hξ hg hgp =>
      (hx x hx0 w1 X hXK ξ hw1 hw1u hSB hξ).1 g hg hgp⟩
  · intro A hA
    obtain ⟨B, hB⟩ := h A hA
    refine ⟨B, fun c κ θ hc hθ hθ2 hκ hκθ hκ3 => ?_⟩
    obtain ⟨K0, hK0, Cflat0, hCf⟩ := hB c κ θ hc hθ hθ2 hκ hκθ hκ3
    refine ⟨K0, hK0, Cflat0, fun Cflat hCflat ν hν => ?_⟩
    obtain ⟨C, x0, hx⟩ := hCf Cflat hCflat ν hν
    exact ⟨C, x0, fun x hx0 w1 X hXK ξ w hw1 hw1u hSB hξ hwB hwZ =>
      (hx x hx0 w1 X hXK ξ hw1 hw1u hSB hξ).2 w hwB hwZ⟩

/-- Compatibility check: `JointStdBody` directly implies the previously frozen `Std1Body ∧ Std2Body`. -/
theorem std_implies_old (h : JointStdBody) : ThmCof.Std1Body ∧ ThmCof.Std2Body := by
  constructor
  · intro c κ θ A hc hθ hθ2 hκ hκθ hκ3 hA
    obtain ⟨_B, hB⟩ := h A hA
    obtain ⟨K0, hK0, hν⟩ := hB c κ θ hc hθ hθ2 hκ hκθ hκ3
    refine ⟨K0, hK0, fun ν hν0 => ?_⟩
    obtain ⟨C, x0, hx⟩ := hν ν hν0
    exact ⟨C, x0, fun x hx0 X hXK ξ g hSB hξ hg hgp =>
      (hx x hx0 X hXK ξ hSB hξ).1 g hg hgp⟩
  · intro A hA
    obtain ⟨B, hB⟩ := h A hA
    refine ⟨B, fun c κ θ hc hθ hθ2 hκ hκθ hκ3 => ?_⟩
    obtain ⟨K0, hK0, hν⟩ := hB c κ θ hc hθ hθ2 hκ hκθ hκ3
    refine ⟨K0, hK0, fun ν hν0 => ?_⟩
    obtain ⟨C, x0, hx⟩ := hν ν hν0
    exact ⟨C, x0, fun x hx0 X hXK ξ w hSB hξ hwB hwZ =>
      (hx x hx0 X hXK ξ hSB hξ).2 w hwB hwZ⟩

end JointThmCof
