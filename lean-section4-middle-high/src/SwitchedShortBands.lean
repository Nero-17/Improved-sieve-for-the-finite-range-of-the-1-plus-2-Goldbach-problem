import SwitchedTripleReindex
import SwitchedPhysicalAmplitude

namespace UnifiedSievePilot

open Finset Real

noncomputable section

private theorem switchedLongGate_of_nonzero {length : ℝ} {p : ℕ}
    (positive : 0 < length) (pPositive : 0 < p) (nonzero : revisedUpperLongWeight length p ≠ 0) :
    (31 / 96 : ℝ) * length < log (p : ℝ) := by
  by_contra! before
  apply nonzero
  apply revisedUpperLongWeight_eq_zero positive pPositive
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr pPositive)).mp before

/-- The genuine nonzero ordered weights from the ambient sum are supported on
the two short logarithmic bands and their exact long-window cutoffs. -/
theorem switchedPhysical_product_support {N q r s : ℕ}
    (positive : 0 < log (N : ℝ)) (member : (q, r, s) ∈ switchedAmbientTriples N)
    (firstNonzero : revisedUpperLongWeight (log (N : ℝ)) r ≠ 0)
    (secondNonzero : revisedUpperLongWeight (log (N : ℝ)) s ≠ 0) :
    let length := log (N : ℝ)
    (3 / 32 : ℝ) * length < log (q : ℝ) ∧
    log (q : ℝ) < (17 / 48 : ℝ) * length ∧
    (31 / 96 : ℝ) * length < log (r : ℝ) ∧
    (31 / 96 : ℝ) * length < log (s : ℝ) ∧
    (∀ shortLower : ℝ, shortLower * length ≤ log (q : ℝ) →
      log (r : ℝ) < (1 - shortLower - (31 / 96 : ℝ)) * length ∧
        log (s : ℝ) < (1 - shortLower - (31 / 96 : ℝ)) * length) := by
  intro length
  obtain ⟨allPrime, productBelow, shortAbove, firstAbove, secondAbove⟩ := mem_filter.mp member
  obtain ⟨qMember, rsMember⟩ := mem_product.mp allPrime
  obtain ⟨rMember, sMember⟩ := mem_product.mp rsMember
  have qPrime := (mem_filter.mp qMember).2
  have rPrime := (mem_filter.mp rMember).2
  have sPrime := (mem_filter.mp sMember).2
  have qPositive : (0 : ℝ) < q := Nat.cast_pos.mpr qPrime.pos
  have rPositive : (0 : ℝ) < r := Nat.cast_pos.mpr rPrime.pos
  have sPositive : (0 : ℝ) < s := Nat.cast_pos.mpr sPrime.pos
  have qGate := (lt_log_iff_exp_lt qPositive).mpr shortAbove
  have rGate := switchedLongGate_of_nonzero positive rPrime.pos firstNonzero
  have sGate := switchedLongGate_of_nonzero positive sPrime.pos secondNonzero
  have productLog : log (q : ℝ) + log (r : ℝ) + log (s : ℝ) < length := by
    have asReal : (q : ℝ) * r * s < N := by exact_mod_cast productBelow
    have comp := log_lt_log (mul_pos (mul_pos qPositive rPositive) sPositive) asReal
    rw [Real.log_mul (mul_ne_zero qPositive.ne' rPositive.ne') sPositive.ne',
      Real.log_mul qPositive.ne' rPositive.ne'] at comp
    exact comp
  refine ⟨qGate, by linarith only [productLog, rGate, sGate], rGate, sGate, ?_⟩
  intro shortLower shortBound
  constructor <;> linarith only [productLog, rGate, sGate, shortBound]

/-- The first short band has no long-ramp deduction at its marked factor. -/
theorem switchedFirstBand_nodeduction {length : ℝ} {q : ℕ}
    (positive : 0 < length) (prime : q.Prime)
    (below : log (q : ℝ) ≤ (77 / 288 : ℝ) * length) :
    1 - revisedUpperLongWeight length q / 3 = 1 := by
  have logBound : log (q : ℝ) ≤ (31 / 96 : ℝ) * length := by linarith
  have longBound := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr prime.pos)).mp logBound
  rw [revisedUpperLongWeight_eq_zero positive prime.pos longBound]
  ring

#print axioms switchedPhysical_product_support
#print axioms switchedFirstBand_nodeduction

end

end UnifiedSievePilot
