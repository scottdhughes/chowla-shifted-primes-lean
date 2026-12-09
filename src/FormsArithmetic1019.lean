import FormsCharacters1019

open scoped BigOperators
open Finset
namespace MobProbe1019

lemma dil_pos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 < MobPlan.dil a b := by
  unfold MobPlan.dil
  exact Nat.div_pos (Nat.gcd_le_left b (by omega)) (Nat.gcd_pos_of_pos_left b (by omega))

lemma dil_relation (a b : ℕ) (ha : 1 ≤ a) : MobPlan.dil a b * b = MobPlan.dil b a * a := by
  unfold MobPlan.dil
  rw [Nat.gcd_comm b a]
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b (by omega : 0 < a))
  · rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
      ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
    exact mul_comm a b

lemma forms_relation (a1 a2 : ℕ) (ha1 : 1 ≤ a1) (b1 b2 : ℤ) (n : ℤ) :
    (MobPlan.dil a2 a1 : ℤ) * ((a1 : ℤ) * n + b1) - MobPlan.Delta a1 a2 b1 b2 =
      (MobPlan.dil a1 a2 : ℤ) * ((a2 : ℤ) * n + b2) := by
  have h : (MobPlan.dil a1 a2 : ℤ) * (a2 : ℤ) =
      (MobPlan.dil a2 a1 : ℤ) * (a1 : ℤ) := by exact_mod_cast dil_relation a1 a2 ha1
  unfold MobPlan.Delta
  calc
    _ = ((MobPlan.dil a2 a1 : ℤ) * a1) * n + MobPlan.dil a1 a2 * b2 := by ring
    _ = _ := by rw [← h]; ring

lemma positive_transformed (a1 q d e : ℕ) (b1 b2 : ℤ) (Y1 Y2 : ℕ)
    (hd : 0 < d) (he : 0 < e) (hrel : d * q = e * a1)
    (hlow : 0 ≤ (q : ℤ) * (Y1 : ℤ) + b2)
    (t : ℤ) (ht : t ∈ Ioc ((a1 : ℤ) * Y1 + b1) ((a1 : ℤ) * Y2 + b1)) :
    0 < (e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2) := by
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hez : (0 : ℤ) < e := by exact_mod_cast he
  have hr : (d : ℤ) * q = (e : ℤ) * a1 := by exact_mod_cast hrel
  have hid : (e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2) =
      (d : ℤ) * ((q : ℤ) * Y1 + b2) +
        (e : ℤ) * (t - ((a1 : ℤ) * Y1 + b1)) := by
    linear_combination -(Y1 : ℤ) * hr
  rw [hid]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hdz.le hlow)
    (mul_pos hez (sub_pos.mpr (mem_Ioc.mp ht).1))

lemma eligible_preimage (a1 q d e : ℕ) (b1 b2 : ℤ) (Y1 Y2 : ℕ)
    (ha : 0 < a1) (hd : 0 < d) (he : 0 < e) (hrel : d * q = e * a1)
    (hlow : 0 ≤ (q : ℤ) * (Y1 : ℤ) + b2)
    (t : ℤ) (ht : t ∈ Ioc ((a1 : ℤ) * Y1 + b1) ((a1 : ℤ) * Y2 + b1))
    (hel : d ∣ ((e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat ∧
      ((((e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat / d : ℕ) : ℤ) ≡ b2 [ZMOD (q : ℤ)]) :
    ∃ n ∈ Ioc Y1 Y2, (a1 : ℤ) * (n : ℤ) + b1 = t ∧
      ((e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat / d =
        ((q : ℤ) * (n : ℤ) + b2).toNat := by
  let M := (e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2)
  let u := M.toNat / d
  have hM : 0 < M := positive_transformed a1 q d e b1 b2 Y1 Y2 hd he hrel hlow t ht
  have hcast : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM.le
  have hdu : (d : ℤ) * (u : ℤ) = M := by
    calc
      _ = ((d * (M.toNat / d) : ℕ) : ℤ) := by simp only [Nat.cast_mul]; rfl
      _ = (M.toNat : ℤ) := by rw [Nat.mul_div_cancel' hel.1]
      _ = M := hcast
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hel.2.symm
  change (u : ℤ) = b2 + (q : ℤ) * k at hk
  have hr : (d : ℤ) * q = (e : ℤ) * a1 := by exact_mod_cast hrel
  have het : (e : ℤ) * t = (e : ℤ) * ((a1 : ℤ) * k + b1) := by
    calc
      _ = M + (e : ℤ) * b1 - (d : ℤ) * b2 := by dsimp [M]; ring
      _ = (d : ℤ) * (b2 + (q : ℤ) * k) + (e : ℤ) * b1 - (d : ℤ) * b2 := by rw [← hdu, hk]
      _ = ((d : ℤ) * q) * k + (e : ℤ) * b1 := by ring
      _ = _ := by rw [hr]; ring
  have hteq : t = (a1 : ℤ) * k + b1 :=
    mul_left_cancel₀ (by exact_mod_cast he.ne' : (e : ℤ) ≠ 0) het
  have haz : (0 : ℤ) < a1 := by exact_mod_cast ha
  have hk1 : (Y1 : ℤ) < k := by
    have := (mem_Ioc.mp ht).1
    rw [hteq] at this
    exact (mul_lt_mul_iff_of_pos_left haz).mp (by linarith)
  have hk2 : k ≤ (Y2 : ℤ) := by
    have := (mem_Ioc.mp ht).2
    rw [hteq] at this
    exact (mul_le_mul_iff_of_pos_left haz).mp (by linarith)
  have hkn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  refine ⟨k.toNat, mem_Ioc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast (show (Y1 : ℤ) < (k.toNat : ℤ) by rw [hkn]; exact hk1)
  · exact_mod_cast (show (k.toNat : ℤ) ≤ (Y2 : ℤ) by rw [hkn]; exact hk2)
  · rw [hkn, ← hteq]
  · change u = _
    rw [hkn]
    have heq : (q : ℤ) * k + b2 = (u : ℤ) := by linarith [hk]
    rw [heq, Int.toNat_natCast]

lemma affine_image_eligible (a1 q d e : ℕ) (b1 b2 : ℤ) (Y1 Y2 : ℕ)
    (ha : 0 < a1) (hd : 0 < d) (hq : 0 < q) (hrel : d * q = e * a1)
    (hlow : 0 ≤ (q : ℤ) * (Y1 : ℤ) + b2) (n : ℕ) (hn : n ∈ Ioc Y1 Y2) :
    ((a1 : ℤ) * (n : ℤ) + b1) ∈ Ioc ((a1 : ℤ) * Y1 + b1) ((a1 : ℤ) * Y2 + b1) ∧
      (d ∣ ((e : ℤ) * ((a1 : ℤ) * (n : ℤ) + b1) - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat ∧
        ((((e : ℤ) * ((a1 : ℤ) * (n : ℤ) + b1) - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat / d : ℕ) : ℤ) ≡ b2 [ZMOD (q : ℤ)]) ∧
      ((e : ℤ) * ((a1 : ℤ) * (n : ℤ) + b1) - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat / d =
        ((q : ℤ) * (n : ℤ) + b2).toNat := by
  have haz : (0 : ℤ) < a1 := by exact_mod_cast ha
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hn1 : (Y1 : ℤ) < (n : ℤ) := by exact_mod_cast (mem_Ioc.mp hn).1
  have hn2 : (n : ℤ) ≤ (Y2 : ℤ) := by exact_mod_cast (mem_Ioc.mp hn).2
  have hpos : 0 < (q : ℤ) * (n : ℤ) + b2 := by nlinarith
  have hrelz : (d : ℤ) * q = (e : ℤ) * a1 := by exact_mod_cast hrel
  have hid : (e : ℤ) * ((a1 : ℤ) * (n : ℤ) + b1) - ((e : ℤ) * b1 - (d : ℤ) * b2) =
      (d : ℤ) * ((q : ℤ) * (n : ℤ) + b2) := by
    linear_combination -(n : ℤ) * hrelz
  have hnat : ((e : ℤ) * ((a1 : ℤ) * (n : ℤ) + b1) - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat =
      d * ((q : ℤ) * (n : ℤ) + b2).toNat := by rw [hid, Int.toNat_mul (by positivity) hpos.le, Int.toNat_natCast]
  have hquot : ((e : ℤ) * ((a1 : ℤ) * (n : ℤ) + b1) - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat / d =
      ((q : ℤ) * (n : ℤ) + b2).toNat := by rw [hnat, Nat.mul_div_cancel_left _ hd]
  refine ⟨mem_Ioc.mpr ⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩, hquot⟩
  · rw [hnat]
    exact dvd_mul_right d _
  · rw [hquot, Int.toNat_of_nonneg hpos.le]
    simpa only [add_comm] using (Int.modEq_add_fac_self (a := b2) (t := (n : ℤ)) (n := (q : ℤ)))

lemma affine_reindex (a1 q d e : ℕ) (b1 b2 : ℤ) (Y1 Y2 : ℕ)
    (ha : 0 < a1) (hd : 0 < d) (he : 0 < e) (hq : 0 < q) (hrel : d * q = e * a1)
    (hlow : 0 ≤ (q : ℤ) * (Y1 : ℤ) + b2) (G : ℤ → ℂ) (H : ℕ → ℂ) :
    (∑ n ∈ Ioc Y1 Y2, G ((a1 : ℤ) * (n : ℤ) + b1) * H (((q : ℤ) * (n : ℤ) + b2).toNat)) =
      ∑ t ∈ Ioc ((a1 : ℤ) * Y1 + b1) ((a1 : ℤ) * Y2 + b1), G t *
        (if d ∣ ((e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat ∧
          ((((e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat / d : ℕ) : ℤ) ≡ b2 [ZMOD (q : ℤ)]
        then H (((e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2)).toNat / d) else 0) := by
  classical
  let M := fun t : ℤ => (e : ℤ) * t - ((e : ℤ) * b1 - (d : ℤ) * b2)
  let P := fun t : ℤ => d ∣ (M t).toNat ∧ (((M t).toNat / d : ℕ) : ℤ) ≡ b2 [ZMOD (q : ℤ)]
  change _ = ∑ t ∈ Ioc _ _, G t * (if P t then H ((M t).toNat / d) else 0)
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  apply sum_bij (fun (n : ℕ) _ => (a1 : ℤ) * (n : ℤ) + b1)
  · intro n hn
    obtain ⟨ht, hel, _⟩ := affine_image_eligible a1 q d e b1 b2 Y1 Y2 ha hd hq hrel hlow n hn
    exact mem_filter.mpr ⟨ht, hel⟩
  · intro n hn m hm heq
    have haz : (a1 : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have : (n : ℤ) = (m : ℤ) := mul_left_cancel₀ haz (by linarith)
    exact_mod_cast this
  · intro t ht
    obtain ⟨hr, hp⟩ := mem_filter.mp ht
    obtain ⟨n, hn, heq, _⟩ := eligible_preimage a1 q d e b1 b2 Y1 Y2 ha hd he hrel hlow t hr hp
    exact ⟨n, hn, heq⟩
  · intro n hn
    obtain ⟨_, _, hquot⟩ := affine_image_eligible a1 q d e b1 b2 Y1 Y2 ha hd hq hrel hlow n hn
    rw [show (M ((a1 : ℤ) * (n : ℤ) + b1)).toNat / d = ((q : ℤ) * (n : ℤ) + b2).toNat from hquot]


end MobProbe1019
