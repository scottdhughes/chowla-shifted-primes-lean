import SqMarkedBridge1434
import SqMarkedEnvelope1434
import SqMarkedLedger1434
import SqMarkedLengths1434
import SqMarkedGr1434

namespace SqMarked1434
open Finset Classical Filter
open scoped Topology
set_option maxHeartbeats 1600000

 theorem main (h84 : SqPlan.BTwistTransfer) (h75 : SqPlan.VrClosed) : SqPlan.MarkedTwist := by
  intro hPB hBT c κ θ A ν hc hκ hκθ hθκ hA hν
  have hθ0 : 0 < θ := hκ.trans hκθ
  have hθ1 : θ < 1 := by linarith
  obtain ⟨Ct,Xt,hCt,hT⟩ := transfer_interval h84 hBT (A+5/2) θ 1 (by linarith) hθ0 hθ1 (by norm_num) ν hν
  obtain ⟨XM,hM⟩ := eventually_atTop.mp (BB_mass hPB κ θ hθ0 hθ1)
  obtain ⟨XL,hL⟩ := eventually_atTop.mp (large_lengths κ θ ν hκ hθ1)
  refine ⟨4*Ct,max Xt (max XM XL),?_⟩
  intro x hx y hy hyx T X hTcard hX w r ψ hr hPfr hψ
  have hxT : Xt ≤ x := (le_max_left _ _).trans hx
  have hxM : XM ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxL : XL ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hx1,hL1,hmass⟩ := hM x hxM
  obtain ⟨_,_,hlog,hroot,hsiz,hprime⟩ := hL x hxL
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hy0 : 0 < y := by
    have hh : 0 < x^(1/2 : ℝ)/2 := by positivity
    exact hh.trans_le hy
  have hK : X.K = 1 := tdata_one x κ θ c T X hTcard hX
  let j0 : Fin X.K := ⟨0,by omega⟩
  let S := BB x κ θ
  let P := Dirty.P X j0
  let lo := (((⌊y⌋₊ : ℕ) : ℤ)+ν).toNat
  let hi := (((⌊2*y⌋₊ : ℕ) : ℤ)+ν).toNat
  have hSp : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x^θ) := by
    intro p hp
    have hh := (BB_mem x κ θ p).mp hp
    exact ⟨hh.1,hh.2.2⟩
  have hS4 : ∀ p ∈ S, (4 : ℝ) ≤ p := by
    intro p hp
    have hh := (BB_mem x κ θ p).mp hp
    have : (4 : ℝ) < Real.exp (Real.log x^κ) := (le_max_right _ _).trans_lt hprime
    linarith
  have hS3 : ∀ p ∈ S, (3 : ℝ) ≤ p := fun p hp => by have := hS4 p hp; linarith
  have hSnoM : ∀ p ∈ S, p.Prime → ¬ p ∣ Cof2Plan.M0 1 ν := by
    intro p hp hpp hd
    have hMpos : 0 < Cof2Plan.M0 1 ν := by
      simp only [Cof2Plan.M0,mul_one]
      exact Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hν)
    have hpM : p ≤ Cof2Plan.M0 1 ν := Nat.le_of_dvd hMpos hd
    have hpM' : (p : ℝ) ≤ 2*(ν.natAbs : ℝ) := by exact_mod_cast hpM
    have hpLow := ((BB_mem x κ θ p).mp hp).2.1
    have hhigh := (le_max_left _ _).trans_lt hprime
    linarith
  have hnoD : ∀ p ∈ S, p.Prime → ¬ p ∣ D ν := by
    intro p hp hpp hd
    exact hSnoM p hp hpp (dvd_trans hd (D_dvd ν))
  have hbands := all_bands_BB x κ θ c hx1 hc
  have hP : ∀ a ∈ P, a.Prime ∧ a ∈ S ∧ Nat.Coprime a (2*ν.natAbs) := by
    intro a ha
    obtain ⟨i,hiT,hiP⟩ := selected_band x κ θ c T X hX j0
    have hba : a ∈ MobPlan.bands x κ θ c i := by rw [← hiP]; exact ha
    have h := hbands i a hba
    refine ⟨h.1,h.2,?_⟩
    exact h.1.coprime_iff_not_dvd.mpr (by simpa [Cof2Plan.M0] using hSnoM a h.2 h.1)
  have hmassP : ∑ a ∈ P, (1 : ℝ)/(a : ℝ) ≤ Real.log (Real.log x) := by
    apply le_trans _ hmass
    exact sum_le_sum_of_subset_of_nonneg (fun a ha => (hP a ha).2.1) (fun a _ _ => by positivity)
  have hU1 : 1 ≤ U S := U_one_le S hS3
  have hU0 : 0 ≤ U S := zero_le_one.trans hU1
  have hUbound : U S ≤ Real.log x^(2 : ℝ) := U_bound S (Real.log x) hL0 hS4 hmass
  have hOneSize : (1 : ℝ) ≤ Real.exp (Real.log x^θ) :=
    Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hEnds := endpoint_lengths x y θ ν 1 hx0 (by norm_num) hy hroot hsiz (by simpa only [Nat.cast_one] using hOneSize)
  have hbase : 0 ≤ (⌊y⌋₊ : ℤ)+ν := hEnds.1
  have hab : ⌊y⌋₊ ≤ ⌊2*y⌋₊ := Nat.floor_mono (by linarith)
  have hlohi : lo ≤ hi := Int.toNat_le_toNat (by omega)
  have hN : ∀ n ∈ (Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun (n : ℕ) => Nat.Coprime n (2*ν.natAbs)),
      1 ≤ ((n : ℤ)+ν).toNat := by
    intro n hn
    have := (mem_Ioc.mp (mem_filter.mp hn).1).1
    omega
  have hGr := gr_reduction h75 ν w r ((Ioc ⌊y⌋₊ ⌊2*y⌋₊).filter (fun (n : ℕ) => Nat.Coprime n (2*ν.natAbs)))
    (fun (n : ℕ) => ((n : ℤ)+ν).toNat)
    (fun (n : ℕ) => TypeI.Fb X (EngineEnd.sig SqModel.bC) (MobPlan.gamT x κ θ c T SqModel.bC)
      (((n : ℤ)+ν).toNat) * ψ (((n : ℤ)+ν).toNat)) hN
  apply hGr.trans
  rw [weighted_reindex x κ θ c T X hK j0 ⌊y⌋₊ ⌊2*y⌋₊ ν hab hbase S w r ψ hbands hS3 hnoD hP]
  have hψd : ‖ψ (d ν)‖ ≤ 1 := ψ.norm_le_one _
  rw [norm_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hψd)
  apply ledger P (Real.log x) A Ct (r : ℝ) y (U S)
    (fun a => SqModel.bC a * ψ a * (((U S : ℝ) : ℂ) *
      ∑ h ∈ Ioc (lo/(a*d ν)) (hi/(a*d ν)),
        g S (D ν) ν w r ψ (u (MobPlan.bands x κ θ c) T S ν w r a) h))
    hL0 hCt (Nat.cast_nonneg _) hy0.le hU0 hmassP hUbound hlog
  intro a ha
  have hPa := hP a ha
  have ha0 : (0 : ℝ) < a := by exact_mod_cast hPa.1.pos
  have hden : (0 : ℝ) < (a*d ν : ℕ) := by exact_mod_cast Nat.mul_pos hPa.1.pos (d_pos ν)
  have haSize := (hSp a hPa.2.1).2
  have hLen := endpoint_lengths x y θ ν a hx0 hPa.1.pos hy hroot hsiz haSize
  have hYle : (lo : ℝ)/(a*d ν : ℕ) ≤ (hi : ℝ)/(a*d ν : ℕ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlohi) hden.le
  have hZ := hT x hxT S hSp (by simpa only [one_mul] using hmass) (D ν) (D_dvd ν) r ψ
    (by omega) (admissible hr hPfr ψ hψ) (u (MobPlan.bands x κ θ c) T S ν w r a)
    (u_bound (MobPlan.bands x κ θ c) T S ν w r a hS3) w
    ((lo : ℝ)/(a*d ν : ℕ)) ((hi : ℝ)/(a*d ν : ℕ)) hLen.2.1 hYle
  simp only [Nat.floor_div_eq_div] at hZ
  have hYsum : (lo : ℝ)/(a*d ν : ℕ) + (hi : ℝ)/(a*d ν : ℕ) ≤ 4*y/(a : ℝ) := by
    rw [← add_div]
    calc _ ≤ (4*y)/(a*d ν : ℕ) := div_le_div_of_nonneg_right hLen.2.2 hden.le
      _ ≤ (4*y)/(a : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) ha0
        have hd1 : (1 : ℝ) ≤ d ν := by exact_mod_cast d_pos ν
        push_cast
        nlinarith
  have hb : ‖SqModel.bC a‖ ≤ 1 := by
    simp only [SqModel.bC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (OwnerSqPins.b_nonneg a)]
    exact OwnerSqPins.lePin a
  have hcoef : ‖SqModel.bC a * ψ a‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hb (norm_nonneg _) (ψ.norm_le_one _)
  have hscale0 : 0 ≤ Ct*(r : ℝ)*Real.log x^(-(A+5/2)) := by positivity
  calc
    _ ≤ (U S * ‖∑ h ∈ Ioc (lo/(a*d ν)) (hi/(a*d ν)),
      g S (D ν) ν w r ψ (u (MobPlan.bands x κ θ c) T S ν w r a) h‖) := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU0]
      have hc : ‖SqModel.bC a‖ * ‖ψ a‖ ≤ 1 := by simpa only [norm_mul] using hcoef
      exact mul_le_of_le_one_left (by positivity) hc
    _ ≤ U S * (Ct*(r : ℝ)*((lo : ℝ)/(a*d ν : ℕ)+(hi : ℝ)/(a*d ν : ℕ))*Real.log x^(-(A+5/2))) :=
      mul_le_mul_of_nonneg_left hZ hU0
    _ ≤ U S * (Ct*(r : ℝ)*(4*y/(a : ℝ))*Real.log x^(-(A+5/2))) := by
      apply mul_le_mul_of_nonneg_left _ hU0
      have := mul_le_mul_of_nonneg_left hYsum hscale0
      nlinarith only [this]
    _ = (4*Ct*(r : ℝ)*y*Real.log x^(-(A+5/2))*U S)/(a : ℝ) := by ring

end SqMarked1434
