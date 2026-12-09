import Par2PlanRoot
import Par2RoughWrap1573
import VBoundsWrap1575
import Par2NonSqWrap1565
import Par2IdentGate1572
import Par2PrimeLower1572
import OwnerPar2Pins
import OwnerPar2Final

/-! Audit term for Parity2: the root applied to its five intermediates, composed with the
proved hypotheses to yield Corollary 10 (rough shifted primes). -/

namespace AuditPar2

open Finset

/-- The stage's target, with no hypothesis left over from the plan. -/
theorem main : Par2.Main :=
  Par2PlanRoot.main Par2RoughWrap1573.roughCount VBoundsWrap1575.vBounds Par2NonSqWrap1565.nonSq
    Par2IdentGate1572.ident Par2PrimeLower1572.primeLower

/-- The sentence from the uniform parity bound alone (the five sieve-side hypotheses are theorems). -/
theorem of_muRoughIn : Par2.MuRoughIn → Par2.Body := OwnerPar2Final.of_muRoughIn main

/-- The sentence from the chain's four literature inputs. -/
theorem body (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Par2.Body := OwnerPar2Final.final main hF hk hf hs

open Classical in
/-- The second sentence of cor:parity written out by the top-level audit, with the counts as explicit sets of primes. -/
theorem text (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 → Even ν → ∃ c C x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∀ Z : ℝ, 2 ≤ Z →
      Real.log Z ≤ Real.log x ^ ((1 / 2 : ℝ) - 2 * η) →
      let S : ℤ → Finset ℕ := fun ε => (Icc 1 ⌊x⌋₊).filter fun p : ℕ =>
        p.Prime ∧ 0 < (p : ℤ) + ν ∧ (∀ q ∈ ((p : ℤ) + ν).toNat.primeFactors, Z < (q : ℝ)) ∧
          ArithmeticFunction.moebius ((p : ℤ) + ν).toNat = ε
      let T : Finset ℕ := (Icc 1 ⌊x⌋₊).filter fun p : ℕ =>
        p.Prime ∧ 0 < (p : ℤ) + ν ∧ (∀ q ∈ ((p : ℤ) + ν).toNat.primeFactors, Z < (q : ℝ)) ∧
          ArithmeticFunction.moebius ((p : ℤ) + ν).toNat ≠ 0
      c * (Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log Z ≤ (T.card : ℝ) ∧
      (T.card : ℝ) ≤ C * (Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log Z ∧
      ((S 1).card : ℝ) ≤ (1 + C * Real.log x ^ (-η)) * ((S (-1)).card : ℝ) ∧
      ((S (-1)).card : ℝ) ≤ (1 + C * Real.log x ^ (-η)) * ((S 1).card : ℝ) := by
  intro η ν hη hν he
  obtain ⟨c, C, x0, hc, h⟩ := body hF hk hf hs η ν hη hν he
  refine ⟨c, C, x0, hc, ?_⟩
  intro x hx Z hZ hZL
  dsimp only
  have h' := h x hx Z hZ hZL
  unfold Par2.cnt Par2.cntSq Par2.Rough at h'
  -- the two texts differ only in the (classical vs. derived) decidability instance of the filters
  convert h' using 6 <;>
    first
      | (ext p; simp only [Finset.mem_filter])
      | (congr 1; ext p; simp only [Finset.mem_filter])

/-- The pins, from the recorded proof file. -/
theorem pins : Par2.RoughPin ∧ Par2.CntPin ∧ Par2.SumPin :=
  ⟨OwnerPar2Pins.roughPin, OwnerPar2Pins.cntPin, OwnerPar2Pins.sumPin⟩

end AuditPar2
