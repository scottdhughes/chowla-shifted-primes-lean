import AmpBridgeLocal1006

open scoped BigOperators
open Finset
namespace AmpBridgeArithmetic1006
open AmpBridgeDraft1006 AmpBridgeLocal1006

lemma mult_prod {α : Type*} [DecidableEq α] (f : ℕ → ℂ) (hf : Mob.MultD f)
    (s : Finset α) (v : α → ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (v i) (v j)) :
    f (∏ i ∈ s, v i) = ∏ i ∈ s, f (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [hf.1]
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    rw [hf.2.1]
    · rw [ih]
      intro i hi j hj hij
      exact hc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    · apply Nat.Coprime.prod_right
      intro j hj
      exact hc a (mem_insert_self _ _) j (mem_insert_of_mem hj) (by
        intro haj; subst j; exact ha hj)

section Choice
variable {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}
variable (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands)
variable {u : ∀ i ∈ T, ℕ} (hu : u ∈ T.pi bands)

include hp hu in
lemma primeFactors_choice :
    (∏ i ∈ T.attach, u i.val i.property).primeFactors =
      T.attach.image (fun i => u i.val i.property) := by
  classical
  have hn : (∏ i ∈ T.attach, u i.val i.property) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact (hp i.val _ (mem_pi.mp hu _ _)).ne_zero
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hn, mem_image]
  constructor
  · rintro ⟨hpp, hpd⟩
    obtain ⟨i, hi, hpi⟩ := (Amp.prime_dvd_choice hp hu hpp).mp hpd
    exact ⟨⟨i, hi⟩, mem_attach _ _, hpi.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hp i.val _ (mem_pi.mp hu _ _), dvd_prod_of_mem _ hi⟩

include hp hd hu in
lemma choice_coprime (i j : T) (hij : i ≠ j) :
    Nat.Coprime (u i.val i.property) (u j.val j.property) := by
  apply (Nat.coprime_primes (hp i.val _ (mem_pi.mp hu _ _))
    (hp j.val _ (mem_pi.mp hu _ _))).mpr
  exact Amp.choice_ne hd hu hu i.property j.property (by
    intro heq; exact hij (Subtype.ext heq))

include hp hd hu in
lemma sig_choice (f : ℕ → ℂ) (hf : Mob.MultD f) :
    EngineEnd.sig f (∏ i ∈ T.attach, u i.val i.property) =
      f (∏ i ∈ T.attach, u i.val i.property) := by
  classical
  unfold EngineEnd.sig
  rw [primeFactors_choice hp hu]
  rw [prod_image]
  · symm
    apply mult_prod f hf
    intro i hi j hj hij
    exact choice_coprime hp hd hu i j hij
  · intro i hi j hj hij
    apply Subtype.ext
    by_contra hne
    exact Amp.choice_ne hd hu hu i.property j.property hne hij

include hp hu in
lemma choice_coprime_cofactor {n : ℕ}
    (ha : (∏ i ∈ T.attach, u i.val i.property) ∣ n)
    (hs : Amp.NoSelectedSquare bands T n) :
    Nat.Coprime (∏ i ∈ T.attach, u i.val i.property)
      (n / (∏ i ∈ T.attach, u i.val i.property)) := by
  apply Nat.Coprime.prod_left
  intro i hi
  apply (hp i.val _ (mem_pi.mp hu _ _)).coprime_iff_not_dvd.mpr
  intro hdiv
  apply hs i.val i.property _ (mem_pi.mp hu _ _)
  have hh := Nat.mul_dvd_mul (dvd_prod_of_mem (fun j : T => u j.val j.property) hi) hdiv
  simpa only [← pow_two, Nat.mul_div_cancel' ha] using hh

end Choice

lemma sig_mul_cofactor {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}
    (hp : Amp.PrimeBands bands) (hd : Amp.DisjointBands bands)
    (f : ℕ → ℂ) (hf : Mob.MultD f) {n a : ℕ} (ha : a ∈ Amp.A bands T)
    (had : a ∣ n) (hs : Amp.NoSelectedSquare bands T n) :
    EngineEnd.sig f a * f (n / a) = f n := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
  rw [sig_choice hp hd hu f hf, ← hf.2.1 _ _ (choice_coprime_cofactor hp hu had hs)]
  rw [Nat.mul_div_cancel' had]

 theorem exactBridge : Exact := by
  intro hII N bands hp hd T hT X e he f hf n hs
  have hF := hII N bands hp hd T.card hT T rfl n hs
  unfold TypeI.Fb
  rw [sum_reindex e he hp hd (fun a => if a ∣ n then
    EngineEnd.sig f a * gamma bands T f (n / a) else 0)]
  rw [hF]
  unfold Amp.divisorSum Amp.selectedDivisors
  push_cast
  rw [mul_sum, sum_filter]
  apply sum_congr rfl
  intro a ha
  by_cases hdiv : a ∣ n
  · simp only [hdiv, if_true, gamma]
    rw [← mul_assoc, sig_mul_cofactor hp hd f hf ha hdiv hs]
  · simp [hdiv]

end AmpBridgeArithmetic1006
