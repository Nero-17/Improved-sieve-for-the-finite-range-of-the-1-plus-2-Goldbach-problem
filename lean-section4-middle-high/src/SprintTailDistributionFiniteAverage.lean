import SprintTailDistributionChargeCap
import SprintCentralOrdinaryAPDraw

namespace UnifiedSievePilot

open Finset Real MeasureTheory
open scoped Classical BigOperators

noncomputable section

/-- The finite-group envelope at the sampled last coordinates. -/
def tailDistributionFiniteMass (coordinates : Finset ℕ) (points : ↥coordinates → ℝ) : ℝ :=
  ∑ r ∈ tailLastPrimeFinite, (tailLastPrimeHarmonicWeight r : ℝ) *
    exp (-((tailLastPrimeLabel r : ℝ) / (1 - (centralLastPrimeDensity r : ℝ) * sieveSample coordinates points r)))

private theorem tail_finite_densityFacts {r : ℕ} (member : r ∈ tailLastPrimeFinite) :
    (0 : ℝ) < (centralLastPrimeDensity r : ℝ) ∧ (centralLastPrimeDensity r : ℝ) < 1 := by
  have lower : (11 : ℝ) ≤ r := by exact_mod_cast (mem_filter.mp member).2.1
  unfold centralLastPrimeDensity
  push_cast
  have positive : 0 < (r : ℝ) - 1 := by linarith only [lower]
  exact ⟨div_pos zero_lt_one positive, (div_lt_one positive).mpr (by linarith only [lower])⟩

private theorem tail_finite_weightNonneg {r : ℕ} (member : r ∈ tailLastPrimeFinite) :
    0 ≤ (tailLastPrimeHarmonicWeight r : ℝ) := by
  obtain ⟨lower, prime⟩ := (mem_filter.mp member).2
  rw [tail_lastPrimeHarmonicWeight_real prime lower]
  unfold sprintTailTerminalChildMass
  apply add_nonneg (abs_nonneg _)
  apply sum_nonneg
  intro p hp
  have large : (11 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
  unfold ordinaryPrimeDensity
  exact sub_nonneg.mpr ((div_le_one (by linarith only [large])).mpr (by linarith only [large]))

private theorem tail_finite_chargePositive {r : ℕ} (member : r ∈ tailLastPrimeFinite) :
    (0 : ℝ) < (tailLastPrimeLabel r : ℝ) := by
  simpa using (tail_finiteLastCharge_le member (draw := 0) (by norm_num)).1

private theorem tail_finite_lastExp_integrable {coordinates : Finset ℕ} {r : ℕ}
    (member : r ∈ tailLastPrimeFinite) (coordinate : r ∈ coordinates) :
    Integrable (fun points : ↥coordinates → ℝ =>
      exp (-((tailLastPrimeLabel r : ℝ) / (1 - (centralLastPrimeDensity r : ℝ) * sieveSample coordinates points r))))
      (uniformLabelDraws coordinates) := by
  letI : IsProbabilityMeasure (uniformLabelDraws coordinates) := uniformLabelDraws_probability coordinates
  have measured : Measurable (fun points : ↥coordinates → ℝ => sieveSample coordinates points r) := by
    simpa [sieveSample, coordinate] using
      (measurable_pi_apply (⟨r, coordinate⟩ : ↥coordinates) :
        Measurable (fun points : ↥coordinates → ℝ => points ⟨r, coordinate⟩))
  have weightMeasurable : Measurable (fun points : ↥coordinates → ℝ =>
      exp (-((tailLastPrimeLabel r : ℝ) / (1 - (centralLastPrimeDensity r : ℝ) * sieveSample coordinates points r)))) := by
    fun_prop
  apply (integrable_const (1 : ℝ)).mono' weightMeasurable.aestronglyMeasurable
  filter_upwards [ordinaryDraws_unit_ae coordinates] with points inUnit
  obtain ⟨densityPos, densityLt⟩ := tail_finite_densityFacts member
  have positive : 0 < 1 - (centralLastPrimeDensity r : ℝ) * sieveSample coordinates points r := by
    have bound := mul_le_mul_of_nonneg_left (inUnit r).2 densityPos.le
    linarith only [bound, densityLt]
  have charge := div_pos (tail_finite_chargePositive member) positive
  rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr charge.le)

/-- The sample-dependent physical mass is integrable, and its average is the
verified sum of the three directed finite-group constants. -/
theorem tailDistributionFiniteMass_average {coordinates : Finset ℕ}
    (allPresent : tailLastPrimeFinite ⊆ coordinates) :
    Integrable (tailDistributionFiniteMass coordinates) (uniformLabelDraws coordinates) ∧
    (∫ points, tailDistributionFiniteMass coordinates points ∂uniformLabelDraws coordinates) ≤ 0.003104 := by
  have component (r : ℕ) (member : r ∈ tailLastPrimeFinite) :=
    (tail_finite_lastExp_integrable member (allPresent member)).const_mul (tailLastPrimeHarmonicWeight r : ℝ)
  refine ⟨integrable_finsetSum _ component, ?_⟩
  unfold tailDistributionFiniteMass
  rw [integral_finsetSum _ component]
  refine (sum_le_sum ?_).trans centralLastPrimeAveragedMass_total
  intro r member
  rw [integral_const_mul]
  obtain ⟨positive, small⟩ := tail_finite_densityFacts member
  have estimate := centralOrdinary_actualLastTestedDraw_average (allPresent member)
    (tail_finite_chargePositive member) positive small
  have weight := mul_le_mul_of_nonneg_left estimate (tail_finite_weightNonneg member)
  unfold centralLastPrimeAveragedMass
  push_cast
  simpa only [mul_div_assoc, mul_assoc] using weight

#print axioms tailDistributionFiniteMass_average

theorem tailDistributionFiniteMass_nonneg {coordinates : Finset ℕ} (points : ↥coordinates → ℝ) :
    0 ≤ tailDistributionFiniteMass coordinates points := by
  apply sum_nonneg
  intro r member
  exact mul_nonneg (tail_finite_weightNonneg member) (exp_pos _).le

end
end UnifiedSievePilot
