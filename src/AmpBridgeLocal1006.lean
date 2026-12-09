import AmpBridgeDraft1006
import AmpProducts243

open scoped BigOperators
open Finset
namespace AmpBridgeLocal1006
open AmpBridgeDraft1006

lemma rho_bounds {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (h : ℕ) :
    0 ≤ Amp.rho bands T h ∧ Amp.rho bands T h ≤ 1 := by
  unfold Amp.rho
  have hb0 : 0 ≤ ∏ j ∈ Amp.before T, if Amp.omega bands j h = 0 then (1 : ℚ) else 0 := by
    apply prod_nonneg; intro j hj; split_ifs <;> norm_num
  have hb1 : (∏ j ∈ Amp.before T, if Amp.omega bands j h = 0 then (1 : ℚ) else 0) ≤ 1 := by
    apply prod_le_one₀ <;> intro j hj <;> split_ifs <;> norm_num
  have ha0 : 0 ≤ ∏ i ∈ T, (1 + (Amp.omega bands i h : ℚ))⁻¹ := by
    apply prod_nonneg; intro i hi; positivity
  have ha1 : (∏ i ∈ T, (1 + (Amp.omega bands i h : ℚ))⁻¹) ≤ 1 := by
    apply prod_le_one₀
    · intro i hi; positivity
    · intro i hi; apply inv_le_one_of_one_le₀; have : (0 : ℚ) ≤ Amp.omega bands i h := Nat.cast_nonneg _; linarith
  exact ⟨mul_nonneg ha0 hb0, mul_le_one₀ ha1 hb0 hb1⟩

lemma F_bounds {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (n : ℕ) :
    0 ≤ Amp.F bands T n ∧ Amp.F bands T n ≤ 1 := by
  unfold Amp.F
  have ha0 : 0 ≤ ∏ i ∈ T, if 1 ≤ Amp.omega bands i n then (1 : ℚ) else 0 := by
    apply prod_nonneg; intro i hi; split_ifs <;> norm_num
  have ha1 : (∏ i ∈ T, if 1 ≤ Amp.omega bands i n then (1 : ℚ) else 0) ≤ 1 := by
    apply prod_le_one₀ <;> intro i hi <;> split_ifs <;> norm_num
  have hb0 : 0 ≤ ∏ j ∈ Amp.before T, if Amp.omega bands j n = 0 then (1 : ℚ) else 0 := by
    apply prod_nonneg; intro i hi; split_ifs <;> norm_num
  have hb1 : (∏ j ∈ Amp.before T, if Amp.omega bands j n = 0 then (1 : ℚ) else 0) ≤ 1 := by
    apply prod_le_one₀ <;> intro i hi <;> split_ifs <;> norm_num
  exact ⟨mul_nonneg ha0 hb0, mul_le_one₀ ha1 hb0 hb1⟩

lemma rat_norm_le_one {q : ℚ} (hq : 0 ≤ q ∧ q ≤ 1) : ‖(q : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_ratCast, abs_of_nonneg (by exact_mod_cast hq.1)]
  exact_mod_cast hq.2

 theorem gammaBound : GammaBound := by
  intro N bands T f hf h
  rw [gamma, norm_mul]
  exact mul_le_one₀ (hf h) (norm_nonneg _) (rat_norm_le_one (rho_bounds bands T h))

lemma sig_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (a : ℕ) :
    ‖EngineEnd.sig f a‖ ≤ 1 := by
  unfold EngineEnd.sig
  rw [norm_prod]
  exact prod_le_one₀ (fun p hp => norm_nonneg _) (fun p hp => hf p)

 theorem partition : Partition := by
  intro hI N bands hp hd K hK f n
  have hh := congrArg (fun q : ℚ => (q : ℂ)) (hI N bands hp hd K hK n)
  push_cast at hh
  have hh' : (if K ≤ Amp.varpi bands n then (1 : ℂ) else 0) =
      ∑ T ∈ (univ : Finset (Fin N)).powersetCard K, (Amp.F bands T n : ℂ) := by
    split_ifs at hh ⊢ <;> simpa using hh
  rw [hh', mul_sum]

section Reindex
variable {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}
variable {X : Dirty.Data} (e : Fin X.K ≃ T)
variable (he : ∀ i, Dirty.P X i = bands (e i).val)

noncomputable def choice (a : EngineEnd.Tup X) : ∀ i ∈ T, ℕ :=
  fun i hi => (a (e.symm ⟨i, hi⟩)).val

include he in
lemma choice_mem (a : EngineEnd.Tup X) : choice e a ∈ T.pi bands := by
  apply mem_pi.mpr
  intro i hi
  have h := (a (e.symm ⟨i, hi⟩)).property
  have h' : choice e a i hi ∈ Dirty.P X (e.symm ⟨i, hi⟩) := h
  rw [he] at h'
  simpa using h'

lemma choice_prod (a : EngineEnd.Tup X) :
    (∏ i ∈ T.attach, choice e a i.val i.property) = TypeI.av a := by
  rw [attach_eq_univ]
  exact (e.symm.prod_comp (fun i => (a i).val))

include he in
lemma tuple_of_choice (u : ∀ i ∈ T, ℕ) (hu : u ∈ T.pi bands) :
    ∃ a : EngineEnd.Tup X, choice e a = u := by
  let a : EngineEnd.Tup X := fun i => ⟨u (e i).val (e i).property, by
    rw [he]; exact mem_pi.mp hu _ _⟩
  refine ⟨a, ?_⟩
  funext i hi
  simp [choice, a]

include e he in
lemma av_inj (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands) :
    Function.Injective (TypeI.av (X := X)) := by
  intro a b hab
  have hc : choice e a = choice e b := Amp.choice_product_injective hp hd
    (choice_mem e he a) (choice_mem e he b) (by simpa [choice_prod] using hab)
  funext i
  apply Subtype.ext
  have h := congrFun (congrFun hc (e i).val) (e i).property
  change (a (e.symm (e i))).val = (b (e.symm (e i))).val at h
  have ha : (a (e.symm (e i))).val = (a i).val :=
    congrArg (fun j => (a j).val) (e.symm_apply_apply i)
  have hb : (b (e.symm (e i))).val = (b i).val :=
    congrArg (fun j => (b j).val) (e.symm_apply_apply i)
  exact ha.symm.trans (h.trans hb)

include e he in
lemma av_mem (a : EngineEnd.Tup X) : TypeI.av a ∈ Amp.A bands T := by
  exact mem_image.mpr ⟨choice e a, choice_mem e he a, choice_prod e a⟩

include e he in
lemma av_surj (a : ℕ) (ha : a ∈ Amp.A bands T) :
    ∃ u : EngineEnd.Tup X, TypeI.av u = a := by
  obtain ⟨v, hv, hval⟩ := mem_image.mp ha
  obtain ⟨u, hu⟩ := tuple_of_choice e he v hv
  refine ⟨u, ?_⟩
  rw [← choice_prod e u, hu]
  exact hval

include e he in
lemma sum_reindex {M : Type*} [AddCommMonoid M]
    (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands) (w : ℕ → M) :
    (∑ a : EngineEnd.Tup X, w (TypeI.av a)) = ∑ a ∈ Amp.A bands T, w a := by
  classical
  apply sum_bij (fun a _ => TypeI.av a)
  · intro a ha; exact av_mem e he a
  · intro a ha b hb hab; exact av_inj e he hp hd hab
  · intro a ha
    obtain ⟨u, hu⟩ := av_surj e he a ha
    exact ⟨u, mem_univ _, hu⟩
  · intro a ha; rfl
end Reindex

 theorem reindex : Reindex := by
  intro N bands hp hd T X e he
  exact ⟨av_inj e he hp hd, fun w => sum_reindex e he hp hd w⟩
end AmpBridgeLocal1006
