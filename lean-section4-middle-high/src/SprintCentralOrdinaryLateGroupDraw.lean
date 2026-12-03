import SprintCentralOrdinaryLateGroupSum
import SprintCentralOrdinaryWeightedDraw
import SprintTailDistributionLastPrimeData

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections
open scoped BigOperators

noncomputable section

def centralOrdinaryLateSampledGroup (coordinates : Finset ℕ) (length : ℝ)
    (group : Fin 3) (points : ↥coordinates → ℝ) : ℝ :=
  ∑ p ∈ centralLastPrimeGroup group, centralOrdinaryLateFinitePrice length group p *
    ((tailLastPrimeHarmonicWeight p : ℝ) *
      exp (-((tailLastPrimeLabel p : ℝ) /
        (1 - (centralLastPrimeDensity p : ℝ) * sieveSample coordinates points p))))

theorem centralOrdinary_late_group_present {length : ℝ} (lower : 108 ≤ length) (group : Fin 3) :
    centralLastPrimeGroup group ⊆ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊ := by
  intro p member
  obtain ⟨prime, large, pBound, _, _⟩ := centralLast_group_physical member
  have pReal : (p : ℝ) ≤ 251 := by exact_mod_cast (show p ≤ 251 by omega)
  have cutoff := (Nat.le_floor_iff (exp_pos _).le).mpr
    (pReal.trans ((by norm_num : (251 : ℝ) ≤ 4500).trans (centralOrdinary_late_cutoff_large lower)))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le cutoff), by omega, prime⟩

/-- Price one sample of a last-prime group by its exact draw-dependent
cutoff. Ordinary physical cubic and rank-five counts have already been
combined, so the argument only needs their sum. -/
theorem centralOrdinary_late_group_point_le {N : ℕ} (group : Fin 3) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    ∀ points : ↥coordinates → ℝ,
    let sample := sieveSample coordinates points
    (∀ p ∈ centralLastPrimeGroup group,
      tailDistributionNonSingletonCount N p sample ≤
        centralOrdinaryLastDrawCutoff length p (sample p) * centralOrdinaryLateFinitePrice length group p) →
    (∑ p ∈ centralLastPrimeGroup group, tailDistributionNonSingletonCount N p sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren p)) ≤
      exp (((19 / 40) / 0.998529) * length) *
        centralOrdinaryLateSampledGroup coordinates length group points := by
  intro length coordinates points sample pointwise
  unfold centralOrdinaryLateSampledGroup
  rw [mul_sum]
  apply sum_le_sum
  intro p member
  obtain ⟨prime, large, _, _, _⟩ := centralLast_group_physical member
  have nonnegative : 0 ≤ sprintTailTerminalChildMass (tailLastPrimeChildren p) := by
    unfold sprintTailTerminalChildMass
    apply add_nonneg (abs_nonneg _) (sum_nonneg ?_)
    intro q hq
    have qLarge : (11 : ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.1
    unfold ordinaryPrimeDensity
    exact sub_nonneg.mpr ((div_le_one (by linarith only [qLarge])).mpr (by linarith only [qLarge]))
  have paid := mul_le_mul_of_nonneg_right (pointwise p member) nonnegative
  rw [← tail_lastPrimeHarmonicWeight_real prime large] at paid ⊢
  refine paid.trans_eq ?_
  unfold centralOrdinaryLastDrawCutoff sample
  rw [sub_eq_add_neg, exp_add]
  ring

/-- Integrating the actual group envelope yields the deterministic
three-component endpoint majorant. -/
theorem centralOrdinary_late_group_average {length : ℝ} (lower : 108 ≤ length) (group : Fin 3) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    Integrable (centralOrdinaryLateSampledGroup coordinates length group) (uniformLabelDraws coordinates) ∧
      (∫ points, centralOrdinaryLateSampledGroup coordinates length group points
        ∂uniformLabelDraws coordinates) ≤ centralOrdinaryLateGroupRealPrice length group := by
  intro coordinates
  have ready : centralLastPrimeGroup group ⊆ tailLastPrimeFinite := fun _ hp => (mem_filter.mp hp).1
  obtain ⟨integrable, mean⟩ := centralOrdinary_weighted_finite_draw ready
    (centralOrdinary_late_group_present lower group) (centralOrdinaryLateFinitePrice length group)
    (fun _ hp => centralOrdinary_late_finitePrice_nonnegative lower hp)
  refine ⟨integrable, mean.trans ?_⟩
  have bound := centralOrdinary_late_group_weighted_bound lower group
  simpa only [mul_comm] using bound

#print axioms centralOrdinary_late_group_point_le
#print axioms centralOrdinary_late_group_average

end
end UnifiedSievePilot
