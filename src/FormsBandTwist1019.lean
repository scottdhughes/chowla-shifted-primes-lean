import FormsCharacters1019

open scoped BigOperators
open Finset
namespace MobProbe1019

abbrev BandTuple (X : Dirty.Data) := (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}

lemma tuple_prime {X : Dirty.Data} (a : BandTuple X) (i : Fin X.K) :
    Nat.Prime (a i).val := (mem_filter.mp (a i).property).2

lemma tuple_product_pos {X : Dirty.Data} (a : BandTuple X) : 0 < TypeI.av a := by
  exact prod_pos fun i _ => (tuple_prime a i).pos

lemma tuple_injective {X : Dirty.Data}
    (hd : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (a : BandTuple X) : Function.Injective (fun i => (a i).val) := by
  intro i j hij
  change (a i).val = (a j).val at hij
  by_contra hne
  exact disjoint_left.mp (hd i j hne) (a i).property (hij.symm ▸ (a j).property)

lemma tuple_primeFactors {X : Dirty.Data} (a : BandTuple X) :
    (TypeI.av a).primeFactors = univ.image (fun i => (a i).val) := by
  classical
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (tuple_product_pos a).ne', mem_image]
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨i, hi, hpi⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun i => (a i).val) |>.mp hd
    exact ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq hp (tuple_prime a i)).mp hpi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨tuple_prime a i, dvd_prod_of_mem _ hi⟩

lemma sig_tuple {X : Dirty.Data}
    (hd : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (a : BandTuple X) (ξ : ℕ → ℂ) :
    EngineEnd.sig ξ (TypeI.av a) = ∏ i, ξ (a i).val := by
  classical
  unfold EngineEnd.sig
  rw [tuple_primeFactors, prod_image]
  exact fun i _ j _ hij => tuple_injective hd a hij

lemma band_product_coprime {X : Dirty.Data} (q : ℕ)
    (hq : ∀ i : Fin X.K, ∀ p ∈ Dirty.P X i, ¬ p ∣ q)
    (a : BandTuple X) : Nat.Coprime (TypeI.av a) q := by
  apply Nat.Coprime.prod_left
  intro i _
  exact (tuple_prime a i).coprime_iff_not_dvd.mpr (hq i _ (a i).property)

lemma sig_twist_on_band {X : Dirty.Data} {q : ℕ}
    (hd : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (ξ : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (a : BandTuple X) :
    EngineEnd.sig (MobPlan.xiPsi ξ ψ) (TypeI.av a) =
      EngineEnd.sig ξ (TypeI.av a) * ψ (TypeI.av a : ZMod q) := by
  rw [sig_tuple hd, sig_tuple hd]
  simp only [MobPlan.xiPsi, prod_mul_distrib]
  congr 1
  simp only [TypeI.av, Nat.cast_prod, map_prod]


end MobProbe1019
