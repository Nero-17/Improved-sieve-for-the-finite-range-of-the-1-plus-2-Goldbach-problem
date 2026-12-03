import SprintCentralOrdinarySingletonActualMarked

namespace UnifiedSievePilot

open Real Finset ChenSections
open scoped Classical BigOperators

/-- The physical root and half-marked singleton terms fit the directed
singleton budget throughout the central late range. -/
theorem centralOrdinary_lateSingletonActual_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    (∑ last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊,
      ((tailDistributionSingletonRootCount N last sample : ℝ) +
        (tailDistributionSingletonMarkCount N last sample : ℝ) / 2) *
        sprintTailTerminalChildMass (tailLastPrimeChildren last)) ≤
      exp (((19 / 40) / 0.998529) * length) * (CentralLateAPExpression.singletonCost.evaluate length) := by
  dsimp only
  let length := log (N : ℝ)
  let coordinates := centralSingletonCoordinates length
  let width := centralSingletonWidth length
  let P := centralSingletonPrimeCoefficient width
  let coefficient := centralSingletonPrimeCoefficient ((21 / 80) * length / 2)
  let shape := exp (centralSingletonEffective * length - width)
  let children := fun last => sprintTailTerminalChildMass (tailLastPrimeChildren last)
  have root := (centralSingleton_root_mass_le N sample).trans (centralSingleton_root_scalar lower)
  have marked := centralSingleton_marked_mass_le lower sample unit
  have combine : (∑ last ∈ coordinates,
      ((tailDistributionSingletonRootCount N last sample : ℝ) + (tailDistributionSingletonMarkCount N last sample : ℝ) / 2) *
        children last) =
      (∑ last ∈ coordinates, (tailDistributionSingletonRootCount N last sample : ℝ) * children last) +
        (∑ last ∈ coordinates, (tailDistributionSingletonMarkCount N last sample : ℝ) * children last) / 2 := by
    rw [sum_div, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [centralSingleton_expression]
  change (∑ last ∈ coordinates, _) ≤ _
  rw [combine]
  refine (add_le_add root marked).trans ?_
  have pNonnegative : 0 ≤ P := (centralSingleton_primeCoeff_positive
    ((by norm_num : (0 : ℝ) < 7).trans_le (centralSingleton_width_bounds lower).1)).le
  calc
    _ = shape * (1.5 * P * (P + exp (-width)) * coefficient) := by
      simp only [shape, width, P, coefficient, length] <;> ring
    _ ≤ shape * (1.5 * P * (P + exp (-width)) * (exp (-((21 / 80) * length / 6)) + coefficient)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) (by positivity)
    _ = _ := by
      unfold shape
      rw [sub_eq_add_neg, exp_add]
      unfold centralSingletonEffective
      ring

#print axioms centralOrdinary_lateSingletonActual_le

/-- The same physical signed singleton allocation in the certificate's
dimensionless units. -/
theorem centralOrdinary_lateSingletonActual_normalized_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    (∑ last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊,
      ((tailDistributionSingletonRootCount N last sample : ℝ) +
        (tailDistributionSingletonMarkCount N last sample : ℝ) / 2) *
        sprintTailTerminalChildMass (tailLastPrimeChildren last)) /
        exp (((19 / 40) / 0.998529) * length) ≤ CentralLateAPExpression.singletonCost.evaluate length := by
  dsimp only
  exact (div_le_iff₀ (exp_pos _)).mpr (by simpa only [mul_comm] using centralOrdinary_lateSingletonActual_le lower sample unit)

#print axioms centralOrdinary_lateSingletonActual_normalized_le

end UnifiedSievePilot
