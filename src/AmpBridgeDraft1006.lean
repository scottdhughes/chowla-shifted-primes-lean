import MobDefs
import AmpStmt

open scoped BigOperators
namespace AmpBridgeDraft1006

/-- Relabel in increasing order; all auxiliary Dirty.Data fields are preserved. -/
noncomputable def restrictData (X : Dirty.Data) (T : Finset (Fin X.K)) : Dirty.Data where
  K := T.card
  J := X.J
  band := fun i => X.band (T.orderEmbOfFin rfl i)
  w := fun i => X.w (T.orderEmbOfFin rfl i)
  ρ := X.ρ
  Zz := X.Zz
  W := X.W

/-- Retain the FULL family, including unselected indices in Amp.before T. -/
noncomputable def gamma {N : ℕ} (bands : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (f : ℕ → ℂ) (h : ℕ) : ℂ :=
  f h * (Amp.rho bands T h : ℂ)

/-- No multiplicativity or primality is needed for the coefficient bound. -/
def GammaBound : Prop :=
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (f : ℕ → ℂ),
    (∀ h, ‖f h‖ ≤ 1) → ∀ h, ‖gamma bands T f h‖ ≤ 1

/-- Reindexing is valid for every scalar weight, even with K=0 or empty bands. -/
def Reindex : Prop :=
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    Amp.PrimeBands bands → Amp.DisjointBands bands →
    ∀ (T : Finset (Fin N)) (X : Dirty.Data) (e : Fin X.K ≃ T),
      (∀ i, Dirty.P X i = bands (e i).val) →
      Function.Injective (TypeI.av (X := X)) ∧
      ∀ w : ℕ → ℂ, (∑ a : EngineEnd.Tup X, w (TypeI.av a)) =
        ∑ a ∈ Amp.A bands T, w a

/-- Scalar bridge conditional only on the filed amplifier PartII. -/
def Exact : Prop := Amp.PartII →
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    Amp.PrimeBands bands → Amp.DisjointBands bands →
    ∀ (T : Finset (Fin N)), 1 ≤ T.card →
    ∀ (X : Dirty.Data) (e : Fin X.K ≃ T),
      (∀ i, Dirty.P X i = bands (e i).val) →
      ∀ f : ℕ → ℂ, Mob.MultD f → ∀ n : ℕ, Amp.NoSelectedSquare bands T n →
        f n * (Amp.F bands T n : ℂ) =
          TypeI.Fb X (EngineEnd.sig f) (gamma bands T f) n

/-- Uses PartIII, the elementary |F|<=1, |sig f|<=1, and Reindex. -/
def Error : Prop := Amp.PartIII →
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    Amp.PrimeBands bands → Amp.DisjointBands bands →
    ∀ (T : Finset (Fin N)), 1 ≤ T.card →
    ∀ (X : Dirty.Data) (e : Fin X.K ≃ T),
      (∀ i, Dirty.P X i = bands (e i).val) →
      ∀ f : ℕ → ℂ, (∀ h, ‖f h‖ ≤ 1) → ∀ n : ℕ,
        ‖f n * (Amp.F bands T n : ℂ) -
          TypeI.Fb X (EngineEnd.sig f) (gamma bands T f) n‖ ≤ 2

/-- Amplifier partition with the rational-to-complex cast explicit. -/
def Partition : Prop := Amp.PartI →
  ∀ (N : ℕ) (bands : Fin N → Finset ℕ),
    Amp.PrimeBands bands → Amp.DisjointBands bands →
    ∀ K : ℕ, 1 ≤ K → ∀ (f : ℕ → ℂ) (n : ℕ),
      f n * (if K ≤ Amp.varpi bands n then (1 : ℂ) else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard K,
          f n * (Amp.F bands T n : ℂ)

/-- The band equality is literally the equality occurring in Cof.CofBody. -/
def CofBands (X : Dirty.Data) (c : ℝ) : Prop :=
  ∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))

/-- No positivity or analytic scale hypotheses are needed for primality/disjointness. -/
def CofBandBridge : Prop :=
  ∀ (X : Dirty.Data) (c : ℝ), 2 ≤ c → CofBands X c →
    (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
    Amp.PrimeBands X.band ∧ Amp.DisjointBands X.band

/-- Canonical X_T: this is the form intended for the downstream module. -/
def Restricted : Prop := Amp.PartII → Amp.PartIII →
  ∀ (X : Dirty.Data), Amp.PrimeBands X.band → Amp.DisjointBands X.band →
    ∀ T : Finset (Fin X.K), 1 ≤ T.card → ∀ f : ℕ → ℂ, Mob.MultD f →
      (restrictData X T).K = T.card ∧
      (∀ h, ‖gamma X.band T f h‖ ≤ 1) ∧
      (∀ n, Amp.NoSelectedSquare X.band T n →
        f n * (Amp.F X.band T n : ℂ) =
          TypeI.Fb (restrictData X T) (EngineEnd.sig f) (gamma X.band T f) n) ∧
      (∀ n, ‖f n * (Amp.F X.band T n : ℂ) -
        TypeI.Fb (restrictData X T) (EngineEnd.sig f) (gamma X.band T f) n‖ ≤ 2)

/-- Proposed pins for the new definitions; keep these visible if this draft is frozen. -/
def DefsPins : Prop :=
  gamma Amp.tiny {0, 2} (fun _ => 1) 6 = (1 / 3 : ℂ) ∧
  gamma Amp.tiny {0, 2} (fun _ => 1) 30 = 0 ∧
  gamma Amp.tiny {0} (fun _ => Complex.I) 0 = Complex.I / 3 ∧
  ∀ (X : Dirty.Data) (T : Finset (Fin X.K)),
    (restrictData X T).K = T.card ∧
    (restrictData X T).J = X.J ∧
    (∀ i, (restrictData X T).band i = X.band (T.orderEmbOfFin rfl i)) ∧
    (∀ i, (restrictData X T).w i = X.w (T.orderEmbOfFin rfl i))

end AmpBridgeDraft1006
