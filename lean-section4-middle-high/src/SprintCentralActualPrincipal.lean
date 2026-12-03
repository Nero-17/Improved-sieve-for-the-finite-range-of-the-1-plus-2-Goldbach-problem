import SprintRosserActualPrincipal
import SprintCentralIntegralBridge
import SprintCentralMarkedAbelWeight

namespace UnifiedSievePilot

open MeasureTheory Real Set SprintCentralIntegral
open scoped ENNReal

noncomputable section

private theorem centralRosserMass_ne_top (phase : Bool) (capacity cutoff : ℝ)
    (cutoffPositive : 0 < cutoff) (cutoffAtMostOne : cutoff ≤ 1) :
    continuousFirstRejectionMass phase capacity cutoff 1 ≠ ⊤ := by
  rw [continuousFirstRejectionMass_scale phase capacity cutoff 1 cutoffPositive,
    div_self cutoffPositive.ne']
  have topAtLeastOne : 1 ≤ 1 / cutoff :=
    (le_div_iff₀ cutoffPositive).mpr (by simpa using cutoffAtMostOne)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (continuousFirstRejectionMass_finite phase (capacity / cutoff) topAtLeastOne).ne

private theorem centralRosserMarkedPayment_integrable {cutoff : ℝ}
    (cutoffPositive : 0 < cutoff) (cutoffAtMostOne : cutoff ≤ 1) :
    IntegrableOn (continuousRosserMarkedPayment cutoff) (Icc (3 / 32 : ℝ) (21 / 80)) := by
  have ordered : (3 / 32 : ℝ) ≤ 21 / 80 := by norm_num
  have formula (mark : ℝ) : continuousRosserMarkedPayment cutoff mark =
      (1 + actualContinuousRosserMass.tested (markedCapacity cutoff mark) (1 / cutoff) / cutoff) /
        (2 * mark) := by
    have capacity : ((19 / 40 - mark) / (3 / 32)) / cutoff = markedCapacity cutoff mark := by
      unfold markedCapacity
      rw [div_div]
    unfold continuousRosserMarkedPayment
    rw [continuousFirstRejectionMass_toReal_eq_scaled true _ cutoffPositive, capacity] <;> rfl
  rw [funext formula]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ordered).mp
    (markedAbelWeight_div_intervalIntegrable actualContinuousRosserMass
      cutoffPositive cutoffAtMostOne (by norm_num) ordered)

/-- The physical principal is monotone on exactly the central cutoff range. -/
theorem centralRosserNetPrincipal_monotone :
    MonotoneOn continuousRosserNetPrincipal (Icc (25.2 / 285 : ℝ) (25.2 / 90)) := by
  intro wider widerMem narrower narrowerMem ordered
  have widerPositive : 0 < wider := (by norm_num : (0 : ℝ) < 25.2 / 285).trans_le widerMem.1
  have narrowerPositive : 0 < narrower := widerPositive.trans_le ordered
  have narrowerAtMostOne : narrower ≤ 1 := narrowerMem.2.trans (by norm_num)
  have widerAtMostOne : wider ≤ 1 := ordered.trans narrowerAtMostOne
  exact continuousRosserNetPrincipal_cutoff_monotone ordered
    (centralRosserMass_ne_top false _ wider widerPositive widerAtMostOne)
    (fun mark _ => centralRosserMass_ne_top true _ wider widerPositive widerAtMostOne)
    (centralRosserMarkedPayment_integrable widerPositive widerAtMostOne)
    (centralRosserMarkedPayment_integrable narrowerPositive narrowerAtMostOne)

/-- Transfer the six certified endpoint bounds to the physical principal itself. -/
theorem centralRosserNetPrincipal_endpoints
    (bounds : CentralPrincipalEndpoints
      (continuousPrincipal actualContinuousRosserMass.untested actualContinuousRosserMass.tested)) :
    CentralPrincipalEndpoints continuousRosserNetPrincipal := by
  have transfer {cutoff lower : ℝ} (positive : 0 < cutoff)
      (claim : lower ≤ continuousPrincipal actualContinuousRosserMass.untested
        actualContinuousRosserMass.tested cutoff) :
      lower ≤ continuousRosserNetPrincipal cutoff :=
    actualContinuousRosserMass_principal cutoff positive ▸ claim
  exact ⟨transfer (by norm_num) bounds.at105, transfer (by norm_num) bounds.at120,
    transfer (by norm_num) bounds.at140, transfer (by norm_num) bounds.at165,
    transfer (by norm_num) bounds.at200, transfer (by norm_num) bounds.at285⟩

#print axioms centralRosserNetPrincipal_monotone
#print axioms centralRosserNetPrincipal_endpoints

end

end UnifiedSievePilot
