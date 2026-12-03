import SwitchedLongAtomPayment

namespace UnifiedSievePilot

open Real Finset Set

noncomputable section

/-- The actual two long-column rounding fee and the short prime collision
refund, summed using the true prime indices and the true collision factors. -/
theorem switchedPilot_longPaymentTotal_le {length normalizer : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (normalizerNonneg : 0 ≤ normalizer) (normalizerBound : normalizer ≤ 0.883)
    (finiteTheta : SwitchedLongFiniteTheta) (analyticTheta : SwitchedLongHighTheta)
    (finiteTail : ∀ x : ℝ, 4617 ≤ x → x < 15100000 →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
        (switchedRadialFiniteTailHeight x : ℝ) / switchedRadialTick)
    (shorts : Finset ℕ)
    (subset : shorts ⊆ switchedRadialShortIndices.filter
      (fun q : ℕ => log (q : ℝ) ∈ Icc switchedRadialShortStart switchedRadialShortEnd))
    (isPrime : ∀ q ∈ shorts, q.Prime)
    (above : ∀ q ∈ shorts, exp ((3 / 32 : ℝ) * length) < (q : ℝ)) :
    normalizer * (∑ q ∈ shorts,
      (switchedCollisionFactor ⌊switchedRadius length⌋₊ q * switchedPilotLongAtom length (log (q : ℝ)) -
        switchedRadialFrozenKernel length (log (q : ℝ))) / (q : ℝ)) ≤ 0.001242 + 0.000599 := by
  let windows := switchedPilot_directLongWindowBounds finiteTheta analyticTheta
  let mean : ℝ := 0.0001256
  let cost : ℝ := 10.372 * (2 * mean * 0.53956 + mean ^ 2 * 1.345)
  let peak : ℝ := 0.326553 + 10.372 * (2 * mean * 0.5922 + mean ^ 2)
  let atom (q : ℕ) := switchedPilotLongAtom length (log (q : ℝ))
  let radial (q : ℕ) := switchedRadialFrozenKernel length (log (q : ℝ))
  let factor (q : ℕ) := switchedCollisionFactor ⌊switchedRadius length⌋₊ q
  let companion (q : ℕ) := switchedLongCompanion (log (q : ℝ))
  have shortLower (q : ℕ) (member : q ∈ shorts) : (3 / 32 : ℝ) * 46.43 ≤ log (q : ℝ) :=
    ((Finset.mem_filter.mp (subset member)).2).1
  have rawLong (q : ℕ) (member : q ∈ shorts) :
      atom q ≤ radial q + 10.372 * (2 * mean * companion q + mean ^ 2) := by
    convert switchedPilotLongAtom_le windows lengthLower lengthUpper (shortLower q member) using 1 <;>
      norm_num [windows, mean, atom, radial, companion]
  have rawPeak (q : ℕ) (member : q ∈ shorts) : atom q ≤ peak := by
    convert switchedPilotLongAtom_cap windows lengthLower lengthUpper (shortLower q member) using 1 <;>
      norm_num [windows, mean, atom, peak]
  have sumCompanion : (∑ q ∈ shorts, (1 : ℝ) / q * companion q) ≤ 0.53956 :=
    (Finset.sum_le_sum_of_subset_of_nonneg subset
      (fun q _ _ => mul_nonneg (by positivity) (switchedLongCompanion_nonnegative (log (q : ℝ))))).trans
      (switchedPilot_longShortCompanion_le finiteTail)
  have sumWeights : (∑ q ∈ shorts, (1 : ℝ) / q) ≤ 1.345 :=
    (Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)).trans
      (switchedPilot_longShortMass_le finiteTail)
  have estimateLong : (∑ q ∈ shorts, (atom q - radial q) / (q : ℝ)) ≤ cost := by
    calc
      _ ≤ ∑ q ∈ shorts, 10.372 * ((2 * mean) * ((1 : ℝ) / q * companion q) + mean ^ 2 * ((1 : ℝ) / q)) := by
        apply Finset.sum_le_sum
        intro q member
        have h : atom q - radial q ≤ 10.372 * (2 * mean * companion q + mean ^ 2) := by
          linarith only [rawLong q member]
        convert div_le_div_of_nonneg_right h (Nat.cast_nonneg q) using 1 <;> ring
      _ = 10.372 * (2 * mean * (∑ q ∈ shorts, (1 : ℝ) / q * companion q) +
          mean ^ 2 * (∑ q ∈ shorts, (1 : ℝ) / q)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ cost := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left sumCompanion (by dsimp [mean]; norm_num))
          (mul_le_mul_of_nonneg_left sumWeights (sq_nonneg _))) (by norm_num)
  have estimateCollision : (∑ q ∈ shorts, (factor q - 1) * atom q / (q : ℝ)) ≤ peak * 0.002066885 := by
    calc
      _ ≤ ∑ q ∈ shorts, peak * ((factor q - 1) / (q : ℝ)) := by
        apply Finset.sum_le_sum
        intro q member
        have factorOrder : 1 ≤ factor q := switchedPilotCollisionFactor_one_le lengthLower lengthUpper (above q member)
        convert div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (rawPeak q member) (sub_nonneg.mpr factorOrder))
          (Nat.cast_nonneg q) using 1 <;> ring
      _ = peak * (∑ q ∈ shorts, (factor q - 1) / (q : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (switchedPilot_collisionMass_le lengthLower lengthUpper shorts isPrime above) (by norm_num [peak, mean])
  have identity : (∑ q ∈ shorts, (factor q * atom q - radial q) / (q : ℝ)) =
      (∑ q ∈ shorts, (atom q - radial q) / (q : ℝ)) +
      (∑ q ∈ shorts, (factor q - 1) * atom q / (q : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change normalizer * (∑ q ∈ shorts, (factor q * atom q - radial q) / (q : ℝ)) ≤ _
  rw [identity]
  have capArithmetic : (0.883 : ℝ) * (cost + peak * 0.002066885) ≤ 0.001242 + 0.000599 := by
    dsimp [cost, peak, mean]
    norm_num
  exact (mul_le_mul_of_nonneg_left (add_le_add estimateLong estimateCollision) normalizerNonneg).trans
    ((mul_le_mul_of_nonneg_right normalizerBound (by norm_num [cost, peak, mean])).trans capArithmetic)

#print axioms switchedPilot_longPaymentTotal_le

end

end UnifiedSievePilot
