import SprintRosserContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def continuousRosserMarkedPayment (cutoff mark : ℝ) : ℝ :=
  (1 + (continuousFirstRejectionMass true ((19 / 40 - mark) / (3 / 32)) cutoff 1).toReal) /
    (2 * mark)

/-- The ordinary principal expression after replacing the actual prime
coordinates by all decreasing labels above the cutoff. -/
def continuousRosserNetPrincipal (cutoff : ℝ) : ℝ :=
  1 - (continuousFirstRejectionMass false ((19 / 40) / (3 / 32)) cutoff 1).toReal -
    ∫ mark in Icc (3 / 32 : ℝ) (21 / 80), continuousRosserMarkedPayment cutoff mark

/-- Increasing the cutoff raises the net principal expression. Both kinds
of nonnegative rejection costs are reduced, with a fixed positive Abel weight. -/
theorem continuousRosserNetPrincipal_cutoff_monotone {wider narrower : ℝ} (ordered : wider ≤ narrower)
    (lowerFinite : continuousFirstRejectionMass false ((19 / 40) / (3 / 32)) wider 1 ≠ ⊤)
    (upperFinite : ∀ mark ∈ Icc (3 / 32 : ℝ) (21 / 80),
      continuousFirstRejectionMass true ((19 / 40 - mark) / (3 / 32)) wider 1 ≠ ⊤)
    (widerIntegrable : IntegrableOn (continuousRosserMarkedPayment wider) (Icc (3 / 32 : ℝ) (21 / 80)))
    (narrowerIntegrable : IntegrableOn (continuousRosserMarkedPayment narrower) (Icc (3 / 32 : ℝ) (21 / 80))) :
    continuousRosserNetPrincipal wider ≤ continuousRosserNetPrincipal narrower := by
  have lower := continuousFirstRejectionMass_toReal_mono false ((19 / 40) / (3 / 32))
    ordered (by rfl : (1 : ℝ) ≤ 1) lowerFinite
  have markBound : (∫ mark in Icc (3 / 32 : ℝ) (21 / 80), continuousRosserMarkedPayment narrower mark) ≤
      (∫ mark in Icc (3 / 32 : ℝ) (21 / 80), continuousRosserMarkedPayment wider mark) := by
    apply setIntegral_mono_on narrowerIntegrable widerIntegrable measurableSet_Icc
    intro mark markRange
    have upper := continuousFirstRejectionMass_toReal_mono true ((19 / 40 - mark) / (3 / 32))
      ordered (by rfl : (1 : ℝ) ≤ 1) (upperFinite mark markRange)
    unfold continuousRosserMarkedPayment
    exact div_le_div_of_nonneg_right (by linarith only [upper]) (by linarith only [markRange.1])
  unfold continuousRosserNetPrincipal
  linarith only [lower, markBound]

#print axioms continuousRosserNetPrincipal_cutoff_monotone

end

end UnifiedSievePilot
