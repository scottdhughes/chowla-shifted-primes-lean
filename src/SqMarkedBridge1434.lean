import SqMarkedMask1434
import SqMarkedExpand1434
import SqMarkedTransfer1434

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 1000000

lemma rho_d_mul {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (hbands : ∀ i p, p ∈ bands i → p.Prime ∧ p ≠ 2) (ν : ℤ) (m : ℕ) :
    R bands T (d ν*m) = R bands T m := by
  unfold d
  split_ifs
  · simp
  · exact rho_two_mul bands T hbands m

lemma k_ad_mul (ν : ℤ) (w : ℝ) (r a m : ℕ) : k ν w r (a*d ν*m) = k ν w r (a*m) := by
  rw [show a*d ν*m = d ν*(a*m) by ring]
  unfold d
  split_ifs
  · simp
  · exact k_two_mul ν w r (a*m)

lemma weighted_reindex (x κ θ c : ℝ) (T : Finset (Fin (MobPlan.Nstar x κ θ c)))
    (X : Dirty.Data) (hK : X.K = 1) (j0 : Fin X.K) (A B : ℕ) (ν : ℤ)
    (hAB : A ≤ B) (hA : 0 ≤ (A : ℤ)+ν) (S : Finset ℕ) (w : ℝ) (r : ℕ) (ψ : DirichletCharacter ℂ r)
    (hbands : ∀ i p, p ∈ MobPlan.bands x κ θ c i → p.Prime ∧ p ∈ S)
    (hS3 : ∀ p ∈ S, (3 : ℝ) ≤ p)
    (hnoD : ∀ p ∈ S, p.Prime → ¬ p ∣ D ν)
    (hP : ∀ a ∈ Dirty.P X j0, a.Prime ∧ a ∈ S ∧ Nat.Coprime a (2*ν.natAbs)) :
    (∑ n ∈ (Ioc A B).filter (fun (n : ℕ) => Nat.Coprime n (2*ν.natAbs)),
      TypeI.Fb X (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
        (((n : ℤ)+ν).toNat) * ψ (((n : ℤ)+ν).toNat) * ((k ν w r (((n : ℤ)+ν).toNat) : ℝ) : ℂ)) =
    ψ (d ν) * ∑ a ∈ Dirty.P X j0, SqModel.bC a * ψ a *
      (((U S : ℝ) : ℂ) * ∑ h ∈ Ioc (((A : ℤ)+ν).toNat/(a*d ν)) (((B : ℤ)+ν).toNat/(a*d ν)),
        g S (D ν) ν w r ψ (u (MobPlan.bands x κ θ c) T S ν w r a) h) := by
  have hodd : ∀ i p, p ∈ MobPlan.bands x κ θ c i → p.Prime ∧ p ≠ 2 := by
    intro i p hp
    refine ⟨(hbands i p hp).1,?_⟩
    have h3 := hS3 p (hbands i p hp).2
    intro heq; subst p; norm_num at h3
  have hgam : ∀ m, MobPlan.gamT x κ θ c T SqModel.bC (d ν*m) =
      ((Sq.b m : ℝ) : ℂ) * ((R (MobPlan.bands x κ θ c) T m : ℝ) : ℂ) := by
    intro m
    have hρ : Amp.rho (MobPlan.bands x κ θ c) T (d ν*m) = Amp.rho (MobPlan.bands x κ θ c) T m := by
      have hh := rho_d_mul (MobPlan.bands x κ θ c) T hodd ν m
      dsimp only [R] at hh
      exact_mod_cast hh
    simp [MobPlan.gamT,SqModel.bC,b_d_mul,hρ,R]
  have hexp := expand X hK j0 (Ioc A B) (fun (n : ℕ) => Nat.Coprime n (2*ν.natAbs))
    (fun (n : ℕ) => ((n : ℤ)+ν).toNat) (EngineEnd.sig SqModel.bC)
    (MobPlan.gamT x κ θ c T SqModel.bC) (fun N => ψ N * ((k ν w r N : ℝ) : ℂ))
  simp only [mul_assoc]
  rw [hexp,mul_sum]
  apply sum_congr rfl
  intro a ha
  have hPa := hP a ha
  rw [sig_prime SqModel.bC hPa.1]
  rw [inner_reindex A B a ν hPa.1.pos hAB hA hPa.2.2
    (MobPlan.gamT x κ θ c T SqModel.bC) (fun N : ℕ => ψ N * ((k ν w r N : ℝ) : ℂ))]
  have heq : (∑ m ∈ (Ioc (((A : ℤ)+ν).toNat/(a*d ν)) (((B : ℤ)+ν).toNat/(a*d ν))).filter
      (fun m => Nat.Coprime m (D ν)),
      MobPlan.gamT x κ θ c T SqModel.bC (d ν*m) *
        (ψ ((a*d ν*m : ℕ)) * ((k ν w r (a*d ν*m) : ℝ) : ℂ))) =
      (ψ a * ψ (d ν)) * ∑ m ∈ (Ioc (((A : ℤ)+ν).toNat/(a*d ν)) (((B : ℤ)+ν).toNat/(a*d ν))).filter
        (fun m => Nat.Coprime m (D ν)),
        ((Sq.b m : ℝ) : ℂ) * ψ m * ((R (MobPlan.bands x κ θ c) T m : ℝ) : ℂ) * ((k ν w r (a*m) : ℝ) : ℂ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [hgam,k_ad_mul]
    simp only [Nat.cast_mul,map_mul]
    ring
  rw [heq,normalized_interval (MobPlan.bands x κ θ c) T S ν w (D ν) r a _ _ ψ hbands hS3 hnoD hPa.1 hPa.2.1]
  ring

end SqMarked1434
