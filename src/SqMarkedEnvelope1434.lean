import SqMarkedArith1434
import MobPinsBase1034

namespace SqMarked1434
open Finset Classical Filter
open scoped Topology
set_option maxHeartbeats 800000

noncomputable def BB (x κ θ : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Real.exp (Real.log x ^ θ)⌋₊).filter
    (fun p : ℕ => p.Prime ∧ Real.exp (Real.log x ^ κ) < (p : ℝ))

lemma BB_mem (x κ θ : ℝ) (p : ℕ) : p ∈ BB x κ θ ↔
    p.Prime ∧ Real.exp (Real.log x ^ κ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ) := by
  simp only [BB,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨h1,hfloor⟩,hp,hlow⟩
    exact ⟨hp,hlow,(Nat.le_floor_iff' hp.ne_zero).mp hfloor⟩
  · rintro ⟨hp,hlow,hup⟩
    exact ⟨⟨hp.one_le,Nat.le_floor hup⟩,hp,hlow⟩

lemma all_bands_BB (x κ θ c : ℝ) (hx : 1 < x) (hc : 2 ≤ c) :
    ∀ i p, p ∈ MobPlan.bands x κ θ c i → p.Prime ∧ p ∈ BB x κ θ := by
  intro i p hp
  have hb := (MobPins1034.band_mem x κ c i p).mp hp
  have hidx := (MobPins1034.nstar_iff x κ θ c hx (by linarith) i).mp i.isLt
  have hw : Real.log x ^ κ ≤ MobPlan.bw x κ c i := by
    unfold MobPlan.bw
    exact le_mul_of_one_le_right (Real.rpow_nonneg (Real.log_nonneg hx.le) _) (one_le_pow₀ (by linarith))
  exact ⟨hb.1,(BB_mem x κ θ p).mpr ⟨hb.1,(Real.exp_le_exp.mpr hw).trans_lt hb.2.1,
    hb.2.2.trans (Real.exp_le_exp.mpr hidx)⟩⟩

lemma U_bound (S : Finset ℕ) (L : ℝ) (hL : 0 < L)
    (hp4 : ∀ p ∈ S, (4 : ℝ) ≤ p) (hmass : ∑ p ∈ S, (1 : ℝ)/(p : ℝ) ≤ Real.log L) :
    U S ≤ L^(2 : ℝ) := by
  have hloc : ∀ p ∈ S, ((p : ℝ)-1)/((p : ℝ)-2) ≤ Real.exp (2/(p : ℝ)) := by
    intro p hp
    have h4 := hp4 p hp
    have hden : (0 : ℝ) < (p : ℝ)-2 := by linarith
    have hid : ((p : ℝ)-1)/((p : ℝ)-2) = 1+1/((p : ℝ)-2) := by field_simp [hden.ne']; ring
    have hrec : 1/((p : ℝ)-2) ≤ 2/(p : ℝ) := by
      rw [div_le_div_iff₀ hden (by linarith)]
      linarith
    calc _ = 1+1/((p : ℝ)-2) := hid
      _ ≤ 1+2/(p : ℝ) := by linarith
      _ ≤ Real.exp (2/(p : ℝ)) := by have := Real.add_one_le_exp (2/(p : ℝ)); linarith
  calc
    U S ≤ (∏ p ∈ S, Real.exp (2/(p : ℝ))) := by
      apply prod_le_prod₀
      · intro p hp; exact zero_le_one.trans (ratio_one_le (by have := hp4 p hp; linarith))
      · exact hloc
    _ = Real.exp (∑ p ∈ S, 2/(p : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2*Real.log L) := by
      apply Real.exp_le_exp.mpr
      have hid : (∑ p ∈ S, 2/(p : ℝ)) = 2 * ∑ p ∈ S, (1 : ℝ)/(p : ℝ) := by rw [mul_sum]; apply sum_congr rfl; intro p hp; ring
      rw [hid]; linarith
    _ = L^(2 : ℝ) := by rw [Real.rpow_def_of_pos hL]; congr 1; ring

lemma BB_mass (hPB : Cof2Plan.PrimeBounds) (κ θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ 1 ≤ Real.log x ∧
      (∑ p ∈ BB x κ θ, (1 : ℝ)/(p : ℝ)) ≤ Real.log (Real.log x) := by
  obtain ⟨C,hC⟩ := hPB.1
  have hbig := (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hθ).comp Real.tendsto_log_atTop)).eventually
    (eventually_ge_atTop (3 : ℝ))
  have hmass := ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
    (by linarith : (0 : ℝ) < 1-θ)).eventually (eventually_ge_atTop C)
  have hL := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hbig,hmass,hL,eventually_gt_atTop (1 : ℝ)] with x hbig hmass hL hx
  have hLpos : 0 < Real.log x := by linarith
  have hsub : BB x κ θ ⊆ (Icc 1 ⌊Real.exp (Real.log x ^ θ)⌋₊).filter Nat.Prime := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have hs := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity : ∀ p ∈ (Icc 1 ⌊Real.exp (Real.log x ^ θ)⌋₊).filter Nat.Prime, p ∉ BB x κ θ → (0 : ℝ) ≤ 1/(p : ℝ))
  have h := hC (Real.exp (Real.log x ^ θ)) hbig
  rw [Real.log_exp,Real.log_rpow hLpos] at h
  refine ⟨hx,hL,?_⟩
  change C ≤ (1-θ)*Real.log (Real.log x) at hmass
  nlinarith

end SqMarked1434
