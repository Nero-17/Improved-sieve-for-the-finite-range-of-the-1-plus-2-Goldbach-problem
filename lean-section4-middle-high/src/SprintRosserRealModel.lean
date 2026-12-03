import SprintRosserRealResponse
import SprintRosserEvenCapacity
import SprintCentralIntegralRecurrence

namespace UnifiedSievePilot

open MeasureTheory Set SprintCentralIntegral
open scoped ENNReal

noncomputable section

private theorem rosserRealMass_antitone (phase : Bool) {top : ℝ} (topLe : 1 ≤ top) :
    Antitone (fun capacity => rosserRealMass phase capacity top) := by
  intro smaller larger ordered
  unfold rosserRealMass
  simp_rw [continuousFirstRejectionMass_eq_recursiveMass]
  apply ENNReal.toReal_mono (rosserRecursiveMass_finite phase smaller topLe).ne
  exact rosserRecursiveMass_antitone_capacity rosserTruncatedMass_evenContinuation phase top ordered

private theorem intervalIntegrable_rosserRealResponse (phase : Bool) (capacity : ℝ) {left right : ℝ}
    (leftLe : 1 ≤ left) (ordered : left ≤ right) :
    IntervalIntegrable (rosserRealResponse phase capacity) volume left right :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ordered).mpr
    ((integrableOn_rosserRealResponse phase capacity leftLe).mono_set Ioc_subset_Icc_self)

private theorem intervalIntegrable_rosserRealContinuation (phase : Bool) (capacity : ℝ) {left right : ℝ}
    (leftLe : 1 ≤ left) (ordered : left ≤ right) :
    IntervalIntegrable (fun label => rosserRealMass phase (capacity - label) label / label) volume left right :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ordered).mpr
    ((integrableOn_rosserRealContinuation phase capacity leftLe).mono_set Ioc_subset_Icc_self)

private theorem setIntegral_Icc_eq_interval (integrand : ℝ → ℝ) {left right : ℝ} (ordered : left ≤ right) :
    (∫ label in Icc left right, integrand label) = ∫ label in left..right, integrand label := by
  rw [intervalIntegral.integral_of_le ordered, setIntegral_congr_set Ioc_ae_eq_Icc]

theorem rosserRealMass_adjacent (phase : Bool) (capacity : ℝ) {left right : ℝ}
    (leftLe : 1 ≤ left) (ordered : left ≤ right) :
    rosserRealMass phase capacity right = rosserRealMass phase capacity left +
      ∫ label in left..right, rosserRealResponse phase capacity label := by
  rw [rosserRealMass_response_integral phase capacity right, rosserRealMass_response_integral phase capacity left,
    setIntegral_Icc_eq_interval _ (leftLe.trans ordered), setIntegral_Icc_eq_interval _ leftLe,
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rosserRealResponse _ _ le_rfl leftLe)
      (intervalIntegrable_rosserRealResponse _ _ leftLe ordered)]

private theorem intervalIntegral_congr_on_open {first second : ℝ → ℝ} {left right : ℝ}
    (ordered : left ≤ right) (agree : ∀ label ∈ Ioo left right, first label = second label) :
    (∫ label in left..right, first label) = ∫ label in left..right, second label := by
  simp only [intervalIntegral.integral_of_le ordered]
  calc
    _ = ∫ label in Ioo left right, first label := setIntegral_congr_set Ioo_ae_eq_Ioc.symm
    _ = ∫ label in Ioo left right, second label := setIntegral_congr_fun measurableSet_Ioo agree
    _ = _ := setIntegral_congr_set Ioo_ae_eq_Ioc

private theorem rosserRealResponse_split (capacity : ℝ) {left right : ℝ}
    (leftLe : 1 ≤ left) (ordered : left ≤ right) :
    (∫ label in left..right, rosserRealResponse true capacity label) =
      (∫ label in left..continuationEnd capacity left right,
        rosserRealMass false (capacity - label) label / label) +
      (∫ label in continuationEnd capacity left right..right, 1 / label ^ 2) := by
  have boundaryLower := left_le_continuationEnd (capacity := capacity) ordered
  have boundaryUpper := continuationEnd_le_right capacity left right
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rosserRealResponse true capacity leftLe boundaryLower)
    (intervalIntegrable_rosserRealResponse true capacity (leftLe.trans boundaryLower) boundaryUpper)]
  congr 1
  · apply intervalIntegral_congr_on_open boundaryLower
    intro label membership
    have toMax : label < max left (capacity / 3) :=
      membership.2.trans_le (min_le_right _ _)
    have under : label < capacity / 3 := (lt_max_iff.mp toMax).resolve_left (not_lt_of_ge membership.1.le)
    have passes : ¬capacity ≤ 3 * label := by linarith only [under]
    simp [rosserRealResponse, passes]
  · apply intervalIntegral_congr_on_open boundaryUpper
    intro label membership
    have fromMax : max left (capacity / 3) < label :=
      (min_lt_iff.mp membership.1).resolve_left (not_lt_of_ge membership.2.le)
    have fails : capacity ≤ 3 * label := by linarith only [(le_max_right left (capacity / 3)).trans fromMax.le]
    simp [rosserRealResponse, fails]

/-- The central grid's analytic input is inhabited by the original
first-rejection integrals, including the parity changes and the reciprocal
square term at a tested failure. -/
def actualContinuousRosserMass : FirstRejectionMass where
  untested := rosserRealMass false
  tested := rosserRealMass true
  untested_one := fun capacity => by simp [rosserRealMass, continuousFirstRejectionMass_at_one]
  tested_one := fun capacity => by simp [rosserRealMass, continuousFirstRejectionMass_at_one]
  untested_capacity := fun _ topLe => rosserRealMass_antitone false topLe
  tested_capacity := fun _ topLe => rosserRealMass_antitone true topLe
  untested_top := by
    intro capacity left leftLe right rightLe ordered
    exact continuousFirstRejectionMass_toReal_mono false capacity le_rfl ordered
      (continuousFirstRejectionMass_finite false capacity rightLe).ne
  tested_top := by
    intro capacity left leftLe right rightLe ordered
    exact continuousFirstRejectionMass_toReal_mono true capacity le_rfl ordered
      (continuousFirstRejectionMass_finite true capacity rightLe).ne
  untested_clamp := fun capacity top _ => congrArg ENNReal.toReal (continuousFirstRejectionMass_clamp false capacity top)
  tested_clamp := fun capacity top _ => congrArg ENNReal.toReal (continuousFirstRejectionMass_clamp true capacity top)
  untested_integrable := fun capacity _ _ leftLe ordered =>
    intervalIntegrable_rosserRealContinuation true capacity leftLe ordered
  tested_integrable := fun capacity _ _ leftLe ordered =>
    intervalIntegrable_rosserRealContinuation false capacity leftLe (left_le_continuationEnd ordered)
  untested_step := fun capacity _ _ leftLe ordered => rosserRealMass_adjacent false capacity leftLe ordered
  tested_step := fun capacity _ _ leftLe ordered => by
    rw [rosserRealMass_adjacent true capacity leftLe ordered, rosserRealResponse_split capacity leftLe ordered,
      add_assoc]

#print axioms actualContinuousRosserMass

end

end UnifiedSievePilot
