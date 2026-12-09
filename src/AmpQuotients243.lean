import AmpStmt
import AmpProducts243

open scoped BigOperators

namespace Amp

variable {N : ℕ} {bands : Fin N → Finset ℕ} {T : Finset (Fin N)}

lemma band_dvd_choice_iff (hp : PrimeBands bands) (hb : DisjointBands bands)
    {f : ∀ i ∈ T, ℕ} (hf : f ∈ T.pi bands) {i : Fin N} {p : ℕ}
    (hpi : p ∈ bands i) :
    p ∣ (∏ j ∈ T.attach, f j.val j.property) ↔ ∃ hi : i ∈ T, p = f i hi := by
  rw [prime_dvd_choice hp hf (hp i p hpi)]
  constructor
  · rintro ⟨j, hj, he⟩
    have hij : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (hb i j hij) hpi
        (he ▸ Finset.mem_pi.mp hf j hj)
    subst j
    exact ⟨hj, he⟩
  · rintro ⟨hi, he⟩
    exact ⟨i, hi, he⟩

lemma prime_dvd_quotient_iff {p a n : ℕ} (hp : Nat.Prime p) (ha : a ∣ n)
    (hpa : ¬ p ∣ a) : p ∣ n / a ↔ p ∣ n := by
  have hmul := Nat.mul_div_cancel' ha
  constructor
  · intro h
    rw [← hmul]
    exact dvd_mul_of_dvd_right h a
  · intro h
    rw [← hmul, hp.dvd_mul] at h
    exact h.resolve_left hpa

lemma quotient_filter_insert (hp : PrimeBands bands) (hb : DisjointBands bands)
    {f : ∀ j ∈ T, ℕ} (hf : f ∈ T.pi bands) {n : ℕ}
    (hd : (∏ j ∈ T.attach, f j.val j.property) ∣ n) {i : Fin N} (hi : i ∈ T) :
    (bands i).filter (fun p => p ∣ n) =
      insert (f i hi) ((bands i).filter (fun p => p ∣ n / (∏ j ∈ T.attach, f j.val j.property))) := by
  classical
  ext p
  constructor
  · intro h
    obtain ⟨hpi, hpn⟩ := Finset.mem_filter.mp h
    by_cases he : p = f i hi
    · exact Finset.mem_insert.mpr (Or.inl he)
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨hpi, (prime_dvd_quotient_iff (hp i p hpi) hd ?_).mpr hpn⟩
      intro hpa
      obtain ⟨hi', he'⟩ := (band_dvd_choice_iff hp hb hf hpi).mp hpa
      exact he he'
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · subst p
      exact Finset.mem_filter.mpr ⟨Finset.mem_pi.mp hf i hi,
        (choice_product_dvd_iff hp hb hf).mp hd i hi⟩
    · obtain ⟨hpi, hpd⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨hpi, ?_⟩
      rw [← Nat.mul_div_cancel' hd]
      exact dvd_mul_of_dvd_right hpd _

lemma omega_quotient_lower (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) {i : Fin N} (hi : i ∈ T) :
    omega bands i n ≤ 1 + omega bands i (n / a) := by
  obtain ⟨haa, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haa
  unfold omega
  rw [quotient_filter_insert hp hb hf hd hi]
  exact (Finset.card_insert_le _ _).trans (by omega)

lemma omega_quotient_exact (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n)
    (hs : NoSelectedSquare bands T n) {i : Fin N} (hi : i ∈ T) :
    omega bands i n = 1 + omega bands i (n / a) := by
  obtain ⟨haa, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haa
  unfold omega
  rw [quotient_filter_insert hp hb hf hd hi, Finset.card_insert_of_notMem]
  · omega
  · intro hm
    have hpd := (Finset.mem_filter.mp hm).2
    have hpa : f i hi ∣ ∏ j ∈ T.attach, f j.val j.property :=
      Finset.dvd_prod_of_mem (fun j : T => f j.val j.property)
        (Finset.mem_attach T ⟨i, hi⟩)
    apply hs i hi (f i hi) (Finset.mem_pi.mp hf i hi)
    have hmul := (Nat.dvd_div_iff_mul_dvd hd).mp hpd
    apply dvd_trans _ hmul
    simpa [pow_two] using Nat.mul_dvd_mul_right hpa (f i hi)

lemma omega_quotient_outside (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) {i : Fin N} (hi : i ∉ T) :
    omega bands i (n / a) = omega bands i n := by
  obtain ⟨haa, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haa
  unfold omega
  congr 1
  ext p
  by_cases hpi : p ∈ bands i
  · have hnot : ¬ p ∣ ∏ j ∈ T.attach, f j.val j.property := by
      intro h
      obtain ⟨hi', _⟩ := (band_dvd_choice_iff hp hb hf hpi).mp h
      exact hi hi'
    simp only [Finset.mem_filter, hpi, true_and]
    exact prime_dvd_quotient_iff (hp i p hpi) hd hnot
  · simp [hpi]

lemma omega_positive_of_selected (hp : PrimeBands bands) (hb : DisjointBands bands)
    {a n : ℕ} (ha : a ∈ selectedDivisors bands T n) {i : Fin N} (hi : i ∈ T) :
    1 ≤ omega bands i n := by
  obtain ⟨haa, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp haa
  apply Finset.one_le_card.mpr
  exact ⟨f i hi, Finset.mem_filter.mpr ⟨Finset.mem_pi.mp hf i hi,
    (choice_product_dvd_iff hp hb hf).mp hd i hi⟩⟩

end Amp
