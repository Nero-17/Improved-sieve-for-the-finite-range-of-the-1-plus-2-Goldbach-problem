import ChenSections.MiddleRevisedCentralFrequencyLargeSieve
import ChenSections.MiddleRevisedCentralFrequencyAbel

namespace ChenSections.MiddleRevised

open Real LowerSwitchedProofMellin
open scoped BigOperators

noncomputable section

private theorem commonFrequency_critical_coefficient_energy {p : ℕ} (pPos : 0 < p) (weight frequency : ℝ) :
    ‖(weight : ℂ) * (p : ℂ) ^ (-critical frequency)‖ ^ 2 = weight ^ 2 / (p : ℝ) := by
  have pRealPos : (0 : ℝ) < p := Nat.cast_pos.mpr pPos
  have phaseNorm : ‖(p : ℂ) ^ (-critical frequency)‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos pRealPos, Complex.neg_re, critical_re]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, phaseNorm,
    Real.rpow_neg pRealPos.le, ← sqrt_eq_rpow, inv_pow, sq_sqrt pRealPos.le, div_eq_mul_inv]

/-- The actual high-conductor `H − K` norm charged to the Selberg coefficient,
including the complete average modulo `m` and the square harmonic mass. -/
theorem commonFrequency_high_long_weighted_mean_square {N m : ℕ} [NeZero m]
    (lengthLower : 90 ≤ log (N : ℝ)) (twoCoprime : Nat.Coprime 2 m)
    (modulusBound : (m : ℝ) ≤ 105 * exp (19 / 80 * log (N : ℝ) - 4))
    (denominators : Finset ℕ) {U K : ℝ} (ordered : commonFrequencyCut (log (N : ℝ)) / sqrt (m : ℝ) ≤ U)
    (K_nonneg : 0 ≤ K) (support : ∀ q ∈ denominators,
      commonFrequencyCut (log (N : ℝ)) / sqrt (m : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ U ∧ Nat.Coprime (2 * m) q)
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (primitive : ∀ q ∈ denominators, ∀ χ ∈ family q, χ.IsPrimitive)
    (coefficient : ℕ → ℝ) (coefficientBound : ∀ q ∈ denominators, coefficient q ≤ K / (q.totient : ℝ))
    (frequency : ℝ) :
    let primes := commonFrequencyLongDifferencePrimes N
    let weight (p : ℕ) := (commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
      (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ))
    let a (p : ℕ) : ℂ := (weight p : ℂ) * (p : ℂ) ^ (-critical frequency)
    let energy (q : ℕ) := ∑ χ ∈ family q,
      (∑ ξ : DirichletCharacter ℂ m, ‖∑ p ∈ primes, a p * χ (p : ZMod q) * ξ (p : ZMod m)‖ ^ 2) /
        (m.totient : ℝ)
    (∑ q ∈ denominators, coefficient q * energy q) ≤
      2 * K * U * (∑ p ∈ primes, (weight p) ^ 2 / (p : ℝ)) := by
  intro primes weight a energy
  have cutPos : 0 < commonFrequencyCut (log (N : ℝ)) := by unfold commonFrequencyCut; positivity
  have mRealPos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have gatePos := div_pos cutPos (sqrt_pos.mpr mRealPos)
  have energyEq : (∑ p ∈ primes, ‖a p‖ ^ 2) = ∑ p ∈ primes, (weight p) ^ 2 / (p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p member
    have pPrime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2
    exact commonFrequency_critical_coefficient_energy pPrime.pos (weight p) frequency
  rw [← energyEq]
  refine commonFrequency_high_weighted_prefix_le denominators cutPos mRealPos ordered K_nonneg
    (fun q member => ⟨(support q member).1, (support q member).2.1⟩) energy coefficient
    (fun q _ => by dsimp [energy]; positivity) coefficientBound ?_
  intro t member
  have tPos := gatePos.trans_le member.1
  have sieveBound := commonFrequency_high_long_mean_square lengthLower twoCoprime modulusBound
    (denominators.filter (fun q : ℕ => (q : ℝ) ≤ t)) tPos
    (fun q present => by
      obtain ⟨inDenominators, below⟩ := Finset.mem_filter.mp present
      exact ⟨Nat.cast_pos.mp (gatePos.trans (support q inDenominators).1), below,
        (support q inDenominators).2.2⟩)
    family (fun q present => primitive q (Finset.mem_filter.mp present).1) frequency
  rw [add_comm (t ^ 2)]
  exact sieveBound

#print axioms commonFrequency_high_long_weighted_mean_square

end

end ChenSections.MiddleRevised
