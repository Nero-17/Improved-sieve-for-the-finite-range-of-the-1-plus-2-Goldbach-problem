import PilotMarkedSpectralCertificate73
import PilotMarkedSpectralCertificate79

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators Classical

noncomputable section

theorem pilotActualLowSpectrum_upper {number : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (marks : Finset ℕ)
    (markSupport : ∀ mark ∈ marks, mark.Prime ∧ exp ((3 / 32 : ℝ) * log (number : ℝ)) < (mark : ℝ) ∧
      (mark : ℝ) ≤ exp ((21 / 80 : ℝ) * log (number : ℝ))) :
    pilotLowSpectrumCharge number marks ≤
      if ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ))) = 73 then
        (13540851240 : ℝ) / 1000000000000
      else (15696006792 : ℝ) / 1000000000000 := by
  let length := log (number : ℝ)
  let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * length))
  have exactLeft : ((4643 / 100 : ℚ) : ℝ) ≤ length := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, length] using left
  have regimes : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
  change _ ≤ if cap = 73 then _ else _
  rcases regimes with first | second
  · have checked : pilotMarkedBandCertificate (length := length)
      (markedBandPhysicalEdge (4643 / 100) (4667 / 100) 96) cap pilotMarkedBandAt73 := by
      rw [first]
      exact pilotMarkedBandCertificate73 left right
    have data : pilotMarkedBandSpectralCertificate cap pilotMarkedBandAt73 pilotMarkedSpectrumAt73 := by
      rw [first]
      exact pilotMarkedSpectralCertificate73
    have bound := pilotLowSpectrumCharge_upper numberPositive left right (by decide) marks markSupport
      pilotMarkedBandAt73 pilotMarkedSpectrumAt73 checked data
    change _ ≤ (75 / 193 : ℝ) / (rootVolumeNumerator (rootPrimes cap) : ℝ) *
      exp (-(length / 2)) * ∑ index, markedSpectrumWindowValue (pilotMarkedSpectrumAt73 index) at bound
    rw [first, pilotMarkedSpectralWindowSum73] at bound
    have volume : rootVolumeNumerator (rootPrimes 73) = 57095685720150902467768125 := by
      rw [pilotRootPrimes73]; decide +kernel
    rw [volume] at bound
    rw [first]
    exact bound.trans (pilotMarkedSpectrumPrice73 exactLeft)
  · have checked : pilotMarkedBandCertificate (length := length)
      (markedBandPhysicalEdge (4643 / 100) (4667 / 100) 96) cap pilotMarkedBandAt79 := by
      rw [second]
      exact pilotMarkedBandCertificate79 left right
    have data : pilotMarkedBandSpectralCertificate cap pilotMarkedBandAt79 pilotMarkedSpectrumAt79 := by
      rw [second]
      exact pilotMarkedSpectralCertificate79
    have bound := pilotLowSpectrumCharge_upper numberPositive left right (by decide) marks markSupport
      pilotMarkedBandAt79 pilotMarkedSpectrumAt79 checked data
    change _ ≤ (75 / 193 : ℝ) / (rootVolumeNumerator (rootPrimes cap) : ℝ) *
      exp (-(length / 2)) * ∑ index, markedSpectrumWindowValue (pilotMarkedSpectrumAt79 index) at bound
    rw [second, pilotMarkedSpectralWindowSum79] at bound
    have volume : rootVolumeNumerator (rootPrimes 79) = 4396367800451619490018145625 := by
      rw [pilotRootPrimes79]; decide +kernel
    rw [volume] at bound
    rw [second]
    exact bound.trans (pilotMarkedSpectrumPrice79 exactLeft)

#print axioms pilotActualLowSpectrum_upper

end
end UnifiedSievePilot
