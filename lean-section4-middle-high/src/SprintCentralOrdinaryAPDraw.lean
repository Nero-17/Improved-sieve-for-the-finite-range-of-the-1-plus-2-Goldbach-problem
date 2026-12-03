import SprintCentralOrdinaryAPTestedPrefix

namespace UnifiedSievePilot

open MeasureTheory Real Set

noncomputable section

private theorem centralOrdinary_draw_map {coordinates : Finset ℕ} {p : ℕ}
    (member : p ∈ coordinates) :
    Measure.map (fun sample : ↥coordinates → ℝ => sieveSample coordinates sample p)
      (uniformLabelDraws coordinates) = volume.restrict (Icc (0 : ℝ) 1) := by
  classical
  let coordinate : ↥coordinates := ⟨p, member⟩
  have evaluation : (fun sample : ↥coordinates → ℝ => sieveSample coordinates sample p) =
      fun sample => sample coordinate := by funext sample; simp [sieveSample, coordinate, member]
  rw [evaluation]
  ext s measurable
  rw [Measure.map_apply (measurable_pi_apply coordinate) measurable]
  let region (i : ↥coordinates) : Set ℝ := if i = coordinate then s else univ
  have preimage : (fun sample : ↥coordinates → ℝ => sample coordinate) ⁻¹' s = univ.pi region := by
    ext sample
    constructor
    · intro inside i _
      by_cases same : i = coordinate
      · subst i
        simpa [region] using inside
      · simp [region, same]
    · intro inside
      simpa [region] using inside coordinate (mem_univ coordinate)
  rw [preimage, uniformLabelDraws, Measure.pi_pi]
  have unit : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  calc
    _ = ∏ i : ↥coordinates, if i = coordinate then (volume.restrict (Icc (0 : ℝ) 1)) s else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases same : i = coordinate <;> simp [region, same, unit]
    _ = _ := by rw [Finset.prod_ite_eq']; simp

/-- Average a single present physical label coordinate against the
actual product probability law used by the Rosser weights. -/
theorem centralOrdinary_draw_integral {coordinates : Finset ℕ} {p : ℕ}
    (member : p ∈ coordinates) {weight : ℝ → ℝ} (measurable : Measurable weight) :
    (∫ sample, weight (sieveSample coordinates sample p) ∂uniformLabelDraws coordinates) =
      ∫ x in (0 : ℝ)..1, weight x := by
  have evalMeasurable : Measurable (fun sample : ↥coordinates → ℝ => sieveSample coordinates sample p) := by
    simpa [sieveSample, member] using
      (measurable_pi_apply (⟨p, member⟩ : ↥coordinates) : Measurable (fun sample : ↥coordinates → ℝ => sample ⟨p, member⟩))
  rw [← integral_map evalMeasurable.aemeasurable measurable.aestronglyMeasurable,
    centralOrdinary_draw_map member, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

/-- The effective last-tested cutoff is paid by averaging over the
same independent draw as the physical ordinary sieve. -/
theorem centralOrdinary_actualLastTestedDraw_average {coordinates : Finset ℕ} {p : ℕ}
    (member : p ∈ coordinates) {charge density : ℝ}
    (chargePositive : 0 < charge) (densityPositive : 0 < density) (densitySmall : density < 1) :
    (∫ sample, exp (-(charge / (1 - density * sieveSample coordinates sample p)))
      ∂uniformLabelDraws coordinates) ≤
      exp (-charge) * (1 - exp (-(charge * density))) / (charge * density) := by
  rw [centralOrdinary_draw_integral member (weight := fun x => exp (-(charge / (1 - density * x)))) (by fun_prop)]
  exact centralOrdinary_lastTestedDraw_average chargePositive densityPositive densitySmall

#print axioms centralOrdinary_actualLastTestedDraw_average

end
end UnifiedSievePilot
