import SprintTailDistributionActualBlockSum
import SprintOrdinaryAPNormalized

namespace UnifiedSievePilot

open Finset MeasureTheory Real
open scoped Classical

noncomputable section

/-- Pointwise signed root-minus-half-mark AP remainder with the canonical
terminal-block expansion at every physical mark. -/
def tailSignedRosserAPPoint (N : ℕ) (bases : Finset ℕ)
    (sample : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) : ℝ :=
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let price := fun mark word => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases
  tailRosserTerminalValue .lower length (ordinaryUnmarkedLevel length) (sieveSample coordinates sample) (price 1) -
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
      tailRosserTerminalValue .upper length (ordinaryMarkedLevel length mark) (sieveSample coordinates sample)
        (price mark)) / 2

theorem tail_signedRosserAPError_eq_integral {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (bases : Finset ℕ) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    ordinaryRosserAPError N 1 bases coordinates .lower (ordinaryUnmarkedLevel length) -
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        ordinaryRosserAPError N mark bases coordinates .upper (ordinaryMarkedLevel length mark)) / 2 =
      ∫ sample, tailSignedRosserAPPoint N bases sample ∂uniformLabelDraws coordinates := by
  dsimp only
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let price := fun mark word => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases
  let root := fun sample => tailRosserTerminalValue .lower length (ordinaryUnmarkedLevel length)
    (sieveSample coordinates sample) (price 1)
  let marked := fun mark sample => tailRosserTerminalValue .upper length (ordinaryMarkedLevel length mark)
    (sieveSample coordinates sample) (price mark)
  let μ := uniformLabelDraws coordinates
  have rootIntegrable : Integrable root μ := tailRosserTerminalValue_integrable _ lengthPositive _ _
  have markedIntegrable (mark : ℕ) : Integrable (marked mark) μ :=
    tailRosserTerminalValue_integrable _ lengthPositive _ _
  have markSum : Integrable (fun sample => ∑ mark ∈ ordinaryPrunedLowMarkIndices N, marked mark sample) μ :=
    integrable_finsetSum _ (fun mark _ => markedIntegrable mark)
  have rootEq := ordinaryRosserAPError_eq_integral_terminalBlocks (mark := 1) lengthPositive bases coordinates
    .lower (ordinaryUnmarkedLevel length)
  have markEq (mark : ℕ) := ordinaryRosserAPError_eq_integral_terminalBlocks (mark := mark) lengthPositive
    bases coordinates .upper (ordinaryMarkedLevel length mark)
  change ordinaryRosserAPError N 1 bases coordinates .lower (ordinaryUnmarkedLevel length) -
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
      ordinaryRosserAPError N mark bases coordinates .upper (ordinaryMarkedLevel length mark)) / 2 = _
  simp_rw [rootEq, markEq]
  change (∫ sample, root sample ∂μ) -
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N, ∫ sample, marked mark sample ∂μ) / 2 =
    ∫ sample, root sample - (∑ mark ∈ ordinaryPrunedLowMarkIndices N, marked mark sample) / 2 ∂μ
  rw [integral_sub rootIntegrable (markSum.div_const (2 : ℝ)), integral_div,
    integral_finsetSum _ (fun mark _ => markedIntegrable mark)]

#print axioms tail_signedRosserAPError_eq_integral

end
end UnifiedSievePilot
