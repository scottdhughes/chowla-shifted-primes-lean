import TitchPlan

/-! unit, helpers for node n17 (`TitchPlan.SomePoly` from Hyperbola, LogSum, PartialSum):
polynomial functions of bounded degree (`IsPolyN`), the recursion `d_{r+1} = d_r * 1`, and nonnegativity. -/

namespace T1326Poly

open Finset Titch

/-- `g` is a polynomial function of degree `≤ d` (complex coefficients, real variable). -/
def IsPolyN (d : ℕ) (g : ℝ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ L : ℝ, g L = p.eval (L : ℂ)

lemma IsPolyN.mono {d d' : ℕ} {g : ℝ → ℂ} (h : IsPolyN d g) (hd : d ≤ d') : IsPolyN d' g := by
  obtain ⟨p, hp, hg⟩ := h
  exact ⟨p, hp.trans hd, hg⟩

lemma isPolyN_const (d : ℕ) (a : ℂ) : IsPolyN d (fun _ => a) :=
  ⟨Polynomial.C a, by simp, fun L => by simp⟩

lemma isPolyN_X_pow (j : ℕ) : IsPolyN j (fun L => (L : ℂ) ^ j) :=
  ⟨Polynomial.X ^ j, Polynomial.natDegree_X_pow_le j, fun L => by simp⟩

lemma IsPolyN.add {d : ℕ} {g h : ℝ → ℂ} (hg : IsPolyN d g) (hh : IsPolyN d h) :
    IsPolyN d (fun L => g L + h L) := by
  obtain ⟨p, hp, hpg⟩ := hg
  obtain ⟨q, hq, hqh⟩ := hh
  exact ⟨p + q, (Polynomial.natDegree_add_le p q).trans (max_le hp hq), fun L => by simp [hpg, hqh]⟩

lemma IsPolyN.sub {d : ℕ} {g h : ℝ → ℂ} (hg : IsPolyN d g) (hh : IsPolyN d h) :
    IsPolyN d (fun L => g L - h L) := by
  obtain ⟨p, hp, hpg⟩ := hg
  obtain ⟨q, hq, hqh⟩ := hh
  exact ⟨p - q, (Polynomial.natDegree_sub_le p q).trans (max_le hp hq), fun L => by simp [hpg, hqh]⟩

lemma IsPolyN.mul {d e : ℕ} {g h : ℝ → ℂ} (hg : IsPolyN d g) (hh : IsPolyN e h) :
    IsPolyN (d + e) (fun L => g L * h L) := by
  obtain ⟨p, hp, hpg⟩ := hg
  obtain ⟨q, hq, hqh⟩ := hh
  exact ⟨p * q, Polynomial.natDegree_mul_le.trans (add_le_add hp hq), fun L => by simp [hpg, hqh]⟩

lemma IsPolyN.const_mul {d : ℕ} {g : ℝ → ℂ} (a : ℂ) (hg : IsPolyN d g) :
    IsPolyN d (fun L => a * g L) := by
  have := (isPolyN_const 0 a).mul hg
  simpa using this

lemma isPolyN_sum {ι : Type*} (s : Finset ι) (d : ℕ) (g : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, IsPolyN d (g i)) : IsPolyN d (fun L => ∑ i ∈ s, g i L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyN_const d 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma IsPolyN.coeffs {d : ℕ} {g : ℝ → ℂ} (h : IsPolyN d g) :
    ∃ c : ℕ → ℂ, ∀ L : ℝ, g L = ∑ j ∈ range (d + 1), c j * (L : ℂ) ^ j := by
  obtain ⟨p, hp, hg⟩ := h
  exact ⟨p.coeff, fun L => by rw [hg L, Polynomial.eval_eq_sum_range' (by omega : p.natDegree < d + 1)]⟩

/-- `L ↦ ∑_{j<n+1} a_j (t L)^j` has degree `≤ n`. -/
lemma isPolyN_scaled (n : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    IsPolyN n (fun L => ∑ j ∈ range (n + 1), a j * (((t * L : ℝ) : ℂ)) ^ j) := by
  apply isPolyN_sum
  intro j hj
  have hjn : j ≤ n := by simp at hj; omega
  have := ((isPolyN_X_pow j).const_mul (a j * (t : ℂ) ^ j)).mono hjn
  refine (show (fun L : ℝ => a j * (((t * L : ℝ) : ℂ)) ^ j) =
      (fun L : ℝ => a j * (t : ℂ) ^ j * (L : ℂ) ^ j) from ?_) ▸ this
  funext L; push_cast; ring

/-! ## `d_k` -/

lemma dk_succ (r N : ℕ) : dk (r + 1) N = ∑ d ∈ N.divisors, dk r d := by
  unfold dk
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
  push_cast
  rfl

lemma dk_one (N : ℕ) (hN : N ≠ 0) : dk 1 N = 1 := by
  unfold dk
  simp [ArithmeticFunction.zeta_apply, hN]

lemma dk_eq_natCast (r N : ℕ) :
    dk r N = (((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ) N : ℕ) : ℂ) := rfl

/-- `∑_{a ∈ s} ‖d_r(a)‖ = ‖∑_{a ∈ s} d_r(a)‖`: all terms are nonnegative reals. -/
lemma sum_norm_dk (r : ℕ) (s : Finset ℕ) : ∑ a ∈ s, ‖dk r a‖ = ‖∑ a ∈ s, dk r a‖ := by
  simp only [dk_eq_natCast]
  rw [← Nat.cast_sum, Complex.norm_natCast, Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.norm_natCast]

end T1326Poly
