import OmModelPlan
import SqMarkedMask1434
import SqMarkedParts1434
import SqMarkedGr1434
import SqMarkedEnvelope1434
import SqMarkedLengths1434

/-! Local Lean prework: the exact (algebraic) half of a proof of the DRAFT statement
`OmPlan.OmMarkedTwist`, step (C4) of node n27 (plan file OmModelPlan.lean, sha256 12bf376c...).
NOT a gate submission: the statement is not frozen.

Adapted from SqMarked*1434 (pack sqmodel, proof of `SqPlan.MarkedTwist`, one band, `b` the indicator of the
sums of two squares). The general lemmas of that pack are imported unchanged (`inner_reindex`, `guard_iff`,
`rho_part`, `u_bound`, `kap_bounds`, `U_one_le`, ...). What is new here:
* `K0` bands: the band coefficient is summed over the tuples `a = (a_1, …, a_K)`, one prime from each band of `X`,
 through (C4a) `OmPlan.SigBand` (`sig z^Ω (a_1 ⋯ a_K) = z^K`), in place of `fb_one` / `expand` (`K = 1`);
* `k_split_gen`, `normalized_identity_gen`, `normalized_interval_gen`: the splitting of `k_r(a h)` for a composite
 `a` all of whose prime factors lie in `BB` (the old `k_split` had `a` prime);
* `gO`: the summand of (C3) `OmPlan.OmTwistTransfer` (`z^Ω ψ` in place of `b ψ`); no parity element: `ν = 2` is
 even, so `d 2 = 1` and `D 2 = 4` and the parity of `n` is carried by `D = 4` on `h'`;
* `mass_tuples`: `∑_a 1/a = ∏_i ∑_{p ∈ P_i} 1/p ≤ (∑_{p ∈ BB} 1/p)^K`. -/

namespace OmMarked1608

open Finset Classical
set_option maxHeartbeats 800000

/-- The summand of (C3) `OmPlan.OmTwistTransfer`, verbatim. -/
noncomputable def gO (BB : Finset ℕ) (D : ℕ) (w : ℝ) (r : ℕ) (ψ : DirichletCharacter ℂ r) (z : ℂ)
    (u1 : ℕ → ℂ) (h : ℕ) : ℂ :=
  if ∀ p ∈ h.primeFactors, p ∉ BB → ¬ p ∣ D then
    OmModel.zOm z h * ψ h *
      u1 (∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∈ BB), p ^ h.factorization p) *
      (((∏ p ∈ h.primeFactors.filter
          (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) : ℝ)) : ℂ)
  else 0

lemma M0_eq : Cof2Plan.M0 1 2 = 2 * (2 : ℤ).natAbs := rfl
lemma M0_four : Cof2Plan.M0 1 2 = 4 := rfl
lemma d_two : SqMarked1434.d 2 = 1 := by simp [SqMarked1434.d]
lemma D_two : SqMarked1434.D 2 = 4 := by simp [SqMarked1434.D]

/-- `k_r(a h) = κ_a(h_BB) k(h')` for every `a ≠ 0` whose prime factors lie in `BB`. -/
lemma k_split_gen (BB : Finset ℕ) (w : ℝ) (r a h : ℕ)
    (ha : a ≠ 0) (haBB : ∀ p ∈ a.primeFactors, p ∈ BB) (hh : h ≠ 0) :
    SqMarked1434.k 2 w r (a*h) =
      SqMarked1434.kap BB 2 w r a (SqMarked1434.part BB h) * SqMarked1434.ko BB 2 w r h := by
  have hin : ((a*h).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r)).filter
        (fun p => p ∈ BB) =
      (a*SqMarked1434.part BB h).primeFactors.filter
        (fun p : ℕ => p ∈ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r) := by
    rw [Nat.primeFactors_mul ha hh, Nat.primeFactors_mul ha (SqMarked1434.part_pos BB h).ne',
      SqMarked1434.part_primeFactors BB hh]
    ext p
    simp only [mem_filter, mem_union]
    tauto
  have hout : ((a*h).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r)).filter
        (fun p => p ∉ BB) =
      h.primeFactors.filter (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r) := by
    rw [Nat.primeFactors_mul ha hh]
    ext p
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨⟨hpa | hpf, hw⟩, hnot⟩
      · exact (hnot (haBB p hpa)).elim
      · exact ⟨hpf, hnot, hw⟩
    · rintro ⟨hpf, hnot, hw⟩
      exact ⟨⟨Or.inr hpf, hw⟩, hnot⟩
  unfold SqMarked1434.k SqMarked1434.kap SqMarked1434.ko
  rw [← prod_filter_mul_prod_filter_not _ (fun p => p ∈ BB), hin, hout]

lemma normalized_identity_gen {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (BB : Finset ℕ) (w : ℝ) (r a h : ℕ)
    (hbands : ∀ i p, p ∈ bands i → p.Prime ∧ p ∈ BB)
    (hBB : ∀ p ∈ BB, (3 : ℝ) ≤ p) (ha : a ≠ 0) (haBB : ∀ p ∈ a.primeFactors, p ∈ BB) (hh : h ≠ 0) :
    ((SqMarked1434.R bands T h : ℝ) : ℂ) * ((SqMarked1434.k 2 w r (a*h) : ℝ) : ℂ) =
      ((SqMarked1434.U BB : ℝ) : ℂ) * SqMarked1434.u bands T BB 2 w r a (SqMarked1434.part BB h) *
        ((SqMarked1434.ko BB 2 w r h : ℝ) : ℂ) := by
  have hU : SqMarked1434.U BB ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (SqMarked1434.U_one_le BB hBB))
  rw [k_split_gen BB w r a h ha haBB hh]
  simp only [SqMarked1434.u, SqMarked1434.rho_part bands T BB hbands hh, ← Complex.ofReal_mul,
    ← Complex.ofReal_div]
  congr 1
  field_simp [hU]

lemma normalized_interval_gen {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (BB : Finset ℕ) (w : ℝ) (D r a lo hi : ℕ) (ψ : DirichletCharacter ℂ r) (z : ℂ)
    (hbands : ∀ i p, p ∈ bands i → p.Prime ∧ p ∈ BB)
    (hBB : ∀ p ∈ BB, (3 : ℝ) ≤ p)
    (hnoD : ∀ p ∈ BB, p.Prime → ¬ p ∣ D) (ha : a ≠ 0) (haBB : ∀ p ∈ a.primeFactors, p ∈ BB) :
    (∑ h ∈ (Ioc lo hi).filter (fun h => Nat.Coprime h D),
      OmModel.zOm z h * ψ h * ((SqMarked1434.R bands T h : ℝ) : ℂ) *
        ((SqMarked1434.k 2 w r (a*h) : ℝ) : ℂ)) =
      ((SqMarked1434.U BB : ℝ) : ℂ) *
        ∑ h ∈ Ioc lo hi, gO BB D w r ψ z (SqMarked1434.u bands T BB 2 w r a) h := by
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro h hh
  have hh0 : h ≠ 0 := by have := (mem_Ioc.mp hh).1; omega
  have hguard := SqMarked1434.guard_iff BB D hnoD hh0
  by_cases hco : Nat.Coprime h D
  · rw [if_pos hco]
    unfold gO
    rw [if_pos (hguard.mp hco)]
    have hid := normalized_identity_gen bands T BB w r a h hbands hBB ha haBB hh0
    have hpart : (∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∈ BB), p ^ h.factorization p) =
        SqMarked1434.part BB h := rfl
    have hko : (∏ p ∈ h.primeFactors.filter
          (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 2 * r),
          (((p : ℝ) - 1) / ((p : ℝ) - 2))) = SqMarked1434.ko BB 2 w r h := rfl
    rw [hpart, hko]
    calc _ = (OmModel.zOm z h * ψ h) *
          (((SqMarked1434.R bands T h : ℝ) : ℂ) * ((SqMarked1434.k 2 w r (a*h) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hid]; ring
  · rw [if_neg hco]
    unfold gO
    rw [if_neg (fun h => hco (hguard.mpr h)), mul_zero]

/-- The expansion of `𝔉_T` over the `K`-tuples of band primes, through (C4a). -/
lemma expand_tuples (hSig : OmPlan.SigBand) (X : Dirty.Data)
    (hdisj : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) (z : ℂ)
    (I : Finset ℕ) (pred : ℕ → Prop) [DecidablePred pred] (N : ℕ → ℕ) (γ f : ℕ → ℂ) :
    (∑ n ∈ I.filter pred, TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) γ (N n) * f (N n)) =
      z ^ X.K * ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i},
        ∑ n ∈ I.filter (fun (n : ℕ) => pred n ∧ TypeI.av a ∣ N n), γ (N n / TypeI.av a) * f (N n) := by
  simp only [hSig X hdisj z γ, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : pred n <;> by_cases hd : TypeI.av a ∣ N n <;> simp [hp, hd]
  ring

/-- A tuple product is nonzero, coprime to `4`, and its prime factors lie in `S`. -/
lemma av_facts (X : Dirty.Data) (S : Finset ℕ)
    (hP : ∀ (i : Fin X.K), ∀ p ∈ Dirty.P X i, p.Prime ∧ p ∈ S ∧ Nat.Coprime p 4)
    (a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) :
    TypeI.av a ≠ 0 ∧ Nat.Coprime (TypeI.av a) 4 ∧ ∀ p ∈ (TypeI.av a).primeFactors, p ∈ S := by
  refine ⟨?_, ?_, ?_⟩
  · unfold TypeI.av
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hP i _ (a i).2).1.ne_zero)
  · unfold TypeI.av
    exact Nat.Coprime.prod_left (fun i _ => (hP i _ (a i).2).2.2)
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    unfold TypeI.av at hd
    obtain ⟨i, _, hi⟩ := (hp'.prime.dvd_finsetProd_iff (fun i => (a i).1)).mp hd
    have heq : p = (a i).1 := (Nat.prime_dvd_prime_iff_eq hp' (hP i _ (a i).2).1).mp hi
    rw [heq]
    exact (hP i _ (a i).2).2.1

/-- `a = a_1 ⋯ a_K ≤ E^K` when every band prime is at most `E`. -/
lemma av_le (X : Dirty.Data) (E : ℝ) (hP : ∀ i : Fin X.K, ∀ p ∈ Dirty.P X i, (p : ℝ) ≤ E)
    (a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) : (TypeI.av a : ℝ) ≤ E ^ X.K := by
  unfold TypeI.av
  rw [Nat.cast_prod]
  calc ∏ i, ((a i).1 : ℝ) ≤ ∏ _i : Fin X.K, E :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hP i _ (a i).2)
    _ = E ^ X.K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `∑_a 1/a = ∏_i ∑_{p ∈ P_i} 1/p ≤ M^K` when every band lies in `S` and `∑_{p ∈ S} 1/p ≤ M`. -/
lemma mass_tuples (X : Dirty.Data) (S : Finset ℕ) (M : ℝ)
    (hsub : ∀ i : Fin X.K, ∀ p ∈ Dirty.P X i, p ∈ S)
    (hM : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ M) :
    ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}, (1 : ℝ) / (TypeI.av a : ℝ) ≤ M ^ X.K := by
  have h1 : ∀ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i},
      (1 : ℝ) / (TypeI.av a : ℝ) = ∏ i, (1 : ℝ) / ((a i).1 : ℝ) := by
    intro a
    unfold TypeI.av
    rw [Nat.cast_prod]
    simp only [one_div, Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]
  rw [← Fintype.prod_sum (fun i (p : {p : ℕ // p ∈ Dirty.P X i}) => (1 : ℝ) / (p.1 : ℝ))]
  have h2 : ∀ i : Fin X.K, ∑ p : {p : ℕ // p ∈ Dirty.P X i}, (1 : ℝ) / (p.1 : ℝ) =
      ∑ p ∈ Dirty.P X i, (1 : ℝ) / (p : ℝ) :=
    fun i => Finset.sum_coe_sort (Dirty.P X i) (fun p => (1 : ℝ) / (p : ℝ))
  simp only [h2]
  calc ∏ i, ∑ p ∈ Dirty.P X i, (1 : ℝ) / (p : ℝ) ≤ ∏ _i : Fin X.K, M := by
        apply Finset.prod_le_prod₀
        · intro i _; exact sum_nonneg (fun p _ => by positivity)
        · intro i _
          exact (sum_le_sum_of_subset_of_nonneg (fun p hp => hsub i p hp)
            (fun p _ _ => by positivity)).trans hM
    _ = M ^ X.K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The reindexing of the left side of (C4) (without the factor `G_r(1)`): the sum over the odd `n ∈ (A, B]`
of `𝔉_T(N) ψ(N) k_r(N)`, `N = n + 2`, is `z^K ∑_a ψ(a) U ∑_{h ∈ (lo/a, hi/a]} g_a(h)`, `g_a` the summand of
(C3) at `D = 4` and `u1 = u_a`. -/
lemma weighted_reindex (hSig : OmPlan.SigBand) (x κ θ c : ℝ) (T : Finset (Fin (MobPlan.Nstar x κ θ c)))
    (X : Dirty.Data) (hdisj : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (A B : ℕ) (hAB : A ≤ B) (S : Finset ℕ) (w : ℝ) (r : ℕ)
    (ψ : DirichletCharacter ℂ r) (z : ℂ)
    (hbands : ∀ i p, p ∈ MobPlan.bands x κ θ c i → p.Prime ∧ p ∈ S)
    (hS3 : ∀ p ∈ S, (3 : ℝ) ≤ p)
    (hnoD : ∀ p ∈ S, p.Prime → ¬ p ∣ 4)
    (hP : ∀ (i : Fin X.K), ∀ p ∈ Dirty.P X i, p.Prime ∧ p ∈ S ∧ Nat.Coprime p 4) :
    (∑ n ∈ (Ioc A B).filter (fun (n : ℕ) => Nat.Coprime n (Cof2Plan.M0 1 2)),
      TypeI.Fb X (EngineEnd.sig (OmModel.zOm z)) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
        (((n : ℤ)+2).toNat) * ψ (((n : ℤ)+2).toNat) *
          ((SqMarked1434.k 2 w r (((n : ℤ)+2).toNat) : ℝ) : ℂ)) =
    z ^ X.K * ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}, ψ (TypeI.av a) *
      (((SqMarked1434.U S : ℝ) : ℂ) *
        ∑ h ∈ Ioc ((((A : ℤ)+2).toNat) / TypeI.av a) ((((B : ℤ)+2).toNat) / TypeI.av a),
          gO S 4 w r ψ z (SqMarked1434.u (MobPlan.bands x κ θ c) T S 2 w r (TypeI.av a)) h) := by
  have hA : 0 ≤ (A : ℤ) + 2 := by positivity
  have hgam : ∀ m, MobPlan.gamT x κ θ c T (OmModel.zOm z) m =
      OmModel.zOm z m * ((SqMarked1434.R (MobPlan.bands x κ θ c) T m : ℝ) : ℂ) := by
    intro m
    simp [MobPlan.gamT, SqMarked1434.R]
  rw [M0_eq]
  simp only [mul_assoc]
  rw [expand_tuples hSig X hdisj z (Ioc A B) (fun (n : ℕ) => Nat.Coprime n (2 * (2 : ℤ).natAbs))
    (fun (n : ℕ) => ((n : ℤ)+2).toNat) (MobPlan.gamT x κ θ c T (OmModel.zOm z))
    (fun N => ψ N * ((SqMarked1434.k 2 w r N : ℝ) : ℂ))]
  congr 1
  apply sum_congr rfl
  intro a _
  obtain ⟨hav0, hcop, hpf⟩ := av_facts X S hP a
  have hcop' : Nat.Coprime (TypeI.av a) (2 * (2 : ℤ).natAbs) := hcop
  rw [SqMarked1434.inner_reindex A B (TypeI.av a) 2 (Nat.pos_of_ne_zero hav0) hAB hA hcop'
    (MobPlan.gamT x κ θ c T (OmModel.zOm z)) (fun N : ℕ => ψ N * ((SqMarked1434.k 2 w r N : ℝ) : ℂ))]
  simp only [d_two, D_two, mul_one, one_mul]
  rw [← normalized_interval_gen (MobPlan.bands x κ θ c) T S w 4 r (TypeI.av a) _ _ ψ z hbands hS3 hnoD
    hav0 hpf, mul_sum]
  apply sum_congr rfl
  intro m _
  rw [hgam, Nat.cast_mul, map_mul]
  ring

end OmMarked1608
