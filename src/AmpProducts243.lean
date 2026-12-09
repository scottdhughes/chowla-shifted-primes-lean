import AmpStmt

open scoped BigOperators

namespace Amp

private theorem prime_dvd_product {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ℕ) {p : ℕ} (hp : Nat.Prime p) :
    p ∣ ∏ x ∈ s, g x ↔ ∃ x ∈ s, p ∣ g x := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih => simp [Finset.prod_insert ha, hp.dvd_mul, ih]

private theorem coprime_product_dvd {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ℕ) {n : ℕ}
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (g x) (g y))
    (hd : ∀ x ∈ s, g x ∣ n) : (∏ x ∈ s, g x) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro x hx
      exact hc a (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
        (by intro h; subst x; exact ha hx)
    · exact hd a (Finset.mem_insert_self _ _)
    · apply ih
      · intro x hx y hy hxy
        exact hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      · intro x hx
        exact hd x (Finset.mem_insert_of_mem hx)

variable {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}

lemma choice_ne (hb : DisjointBands bands)
    {f : ∀ i ∈ T, ℕ} (hf : f ∈ T.pi bands)
    {g : ∀ i ∈ T, ℕ} (hg : g ∈ T.pi bands)
    {i j : Fin N} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) :
    f i hi ≠ g j hj := by
  intro h
  have hfi := Finset.mem_pi.mp hf i hi
  have hgj := Finset.mem_pi.mp hg j hj
  exact Finset.disjoint_left.mp (hb i j hij) hfi (h ▸ hgj)

lemma prime_dvd_choice (hp : PrimeBands bands)
    {f : ∀ i ∈ T, ℕ} (hf : f ∈ T.pi bands) {p : ℕ} (hpp : Nat.Prime p) :
    p ∣ (∏ i ∈ T.attach, f i.val i.property) ↔ ∃ i, ∃ hi : i ∈ T, p = f i hi := by
  rw [prime_dvd_product _ _ hpp]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i.val, i.property, (Nat.prime_dvd_prime_iff_eq hpp
      (hp i.val _ (Finset.mem_pi.mp hf i.val i.property))).mp h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, Finset.mem_attach _ _, h ▸ dvd_rfl⟩

lemma choice_product_injective (hp : PrimeBands bands) (hb : DisjointBands bands) :
    Set.InjOn (fun f : ∀ i ∈ T, ℕ => ∏ i ∈ T.attach, f i.val i.property) (T.pi bands) := by
  intro f hf g hg heq
  change (∏ i ∈ T.attach, f i.val i.property) = (∏ i ∈ T.attach, g i.val i.property) at heq
  funext i hi
  have hprime := hp i _ (Finset.mem_pi.mp hf i hi)
  have hd : f i hi ∣ ∏ j ∈ T.attach, g j.val j.property := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun j : T => f j.val j.property)
      (Finset.mem_attach T ⟨i, hi⟩)
  obtain ⟨j, hj, he⟩ := (prime_dvd_choice hp hg hprime).mp hd
  have hij : i = j := by
    by_contra h
    exact choice_ne hb hf hg hi hj h he
  subst j
  exact he

lemma choice_product_dvd_iff (hp : PrimeBands bands) (hb : DisjointBands bands)
    {f : ∀ i ∈ T, ℕ} (hf : f ∈ T.pi bands) {n : ℕ} :
    (∏ i ∈ T.attach, f i.val i.property) ∣ n ↔ ∀ i (hi : i ∈ T), f i hi ∣ n := by
  constructor
  · intro h i hi
    exact dvd_trans (Finset.dvd_prod_of_mem (fun j : T => f j.val j.property)
      (Finset.mem_attach T ⟨i, hi⟩)) h
  · intro h
    apply coprime_product_dvd
    · intro i _ j _ hij
      apply (Nat.coprime_primes (hp i.val _ (Finset.mem_pi.mp hf i.val i.property))
        (hp j.val _ (Finset.mem_pi.mp hf j.val j.property))).mpr
      exact choice_ne hb hf hf i.property j.property
        (by intro he; apply hij; exact Subtype.ext he)
    · intro i _
      exact h i.val i.property

lemma selectedDivisors_image (hp : PrimeBands bands) (hb : DisjointBands bands) (n : ℕ) :
    selectedDivisors bands T n =
      (T.pi (fun i => (bands i).filter (fun p => p ∣ n))).image
        (fun f => ∏ i ∈ T.attach, f i.val i.property) := by
  classical
  ext a
  simp only [selectedDivisors, Finset.mem_filter, A, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hd⟩
    refine ⟨f, Finset.mem_pi.mpr ?_, rfl⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_pi.mp hf i hi,
      (choice_product_dvd_iff hp hb hf).mp hd i hi⟩
  · rintro ⟨f, hf, rfl⟩
    have hf' : f ∈ T.pi bands := Finset.mem_pi.mpr
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_pi.mp hf i hi)).1)
    exact ⟨⟨f, hf', rfl⟩, (choice_product_dvd_iff hp hb hf').mpr
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_pi.mp hf i hi)).2)⟩

lemma card_selectedDivisors (hp : PrimeBands bands) (hb : DisjointBands bands) (n : ℕ) :
    (selectedDivisors bands T n).card = ∏ i ∈ T, omega bands i n := by
  classical
  rw [selectedDivisors_image hp hb, Finset.card_image_of_injOn]
  · exact Finset.card_pi _ _
  · intro f hf g hg he
    apply choice_product_injective hp hb ?_ ?_ he
    · exact Finset.mem_pi.mpr fun i hi =>
        (Finset.mem_filter.mp (Finset.mem_pi.mp hf i hi)).1
    · exact Finset.mem_pi.mpr fun i hi =>
        (Finset.mem_filter.mp (Finset.mem_pi.mp hg i hi)).1

end Amp
