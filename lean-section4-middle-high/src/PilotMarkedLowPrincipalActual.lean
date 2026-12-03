import PilotMarkedMainCertificate73
import PilotMarkedMainCertificate79

namespace UnifiedSievePilot

open MeasureTheory
open scoped BigOperators Classical

noncomputable section

def pilotLowPrincipalCharge (number : ℕ) (marks coordinates : Finset ℕ) : ℝ :=
  let length := Real.log (number : ℝ)
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let cap := ordinaryPilotRootCap cutoff
  let primes := ordinaryPrimePrefix ⌊cutoff⌋₊
  ((rootPrimeProduct (rootPrimes cap) : ℝ) / (2 * (rootVolumeNumerator (rootPrimes cap) : ℝ))) *
    ∑ mark ∈ marks, (1 / ((mark : ℝ) - 1)) *
      ∫ sample, (rosserMass rootPrimeDensity
        (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample))
          (ordinaryMarkedLevel length mark)) (primes.sort (· ≥ ·)) []).1 ∂uniformLabelDraws coordinates

/-- The sample's complete low-mark principal in the actual ordinary sieve. -/
theorem pilotActualLowPrincipal_upper {number : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ))
    (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (marks : Finset ℕ)
    (markSupport : ∀ mark ∈ marks, mark.Prime ∧
      Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)) < (mark : ℝ) ∧
      (mark : ℝ) ≤ Real.exp ((21 / 80 : ℝ) * Real.log (number : ℝ)))
    (coordinates : Finset ℕ) (fallback : ↥coordinates)
    (included : (rootPrimes (ordinaryPilotRootCap
      (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))))).toFinset ⊆ coordinates) :
    pilotLowPrincipalCharge number marks coordinates ≤
      if ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))) = 73
      then (541936178375 : ℝ) / 1000000000000
      else (536243594535 : ℝ) / 1000000000000 := by
  have regime : ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))) = 73 ∨
      ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))) = 79 := by
    unfold ordinaryPilotRootCap
    split <;> simp
  rcases regime with first | second
  · rw [first]
    have data : pilotMarkedBandCertificate (length := Real.log (number : ℝ))
        (markedBandPhysicalEdge (4643 / 100) (4667 / 100) 96)
        (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)))) pilotMarkedBandAt73 := by
      rw [first]
      exact pilotMarkedBandCertificate73 left right
    have bound := pilotMarkedLowPrincipal_upper numberPositive left right (by decide : 0 < (96 : ℕ))
      marks markSupport coordinates fallback included pilotMarkedBandAt73 data
    change pilotLowPrincipalCharge number marks coordinates ≤
      ∑ index : Fin 96,
        (markedBandPrimaryNumerator
          (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)))) (pilotMarkedBandAt73 index) : ℝ) /
          markedPrimaryDenominator (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)))) at bound
    rw [first, pilotMarkedBandSumEq73] at bound
    exact bound.trans (pilotMarkedPrimaryPrice73)
  · rw [second]
    have data : pilotMarkedBandCertificate (length := Real.log (number : ℝ))
        (markedBandPhysicalEdge (4643 / 100) (4667 / 100) 96)
        (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)))) pilotMarkedBandAt79 := by
      rw [second]
      exact pilotMarkedBandCertificate79 left right
    have bound := pilotMarkedLowPrincipal_upper numberPositive left right (by decide : 0 < (96 : ℕ))
      marks markSupport coordinates fallback included pilotMarkedBandAt79 data
    change pilotLowPrincipalCharge number marks coordinates ≤
      ∑ index : Fin 96,
        (markedBandPrimaryNumerator
          (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)))) (pilotMarkedBandAt79 index) : ℝ) /
          markedPrimaryDenominator (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)))) at bound
    rw [second, pilotMarkedBandSumEq79] at bound
    exact bound.trans (pilotMarkedPrimaryPrice79)

#print axioms pilotActualLowPrincipal_upper

end

end UnifiedSievePilot
