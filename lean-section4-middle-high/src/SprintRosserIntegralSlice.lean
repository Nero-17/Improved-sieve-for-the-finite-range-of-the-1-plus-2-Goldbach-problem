import SprintRosserSlice
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def continuousFirstRejectionIntegrand (startsTested : Bool) (rank : ℕ) (level lower upper : ℝ) :
    (Fin (rank + 1) → ℝ) → ℝ≥0∞ :=
  (continuousFirstRejectionDomain startsTested rank level lower upper).indicator
    (continuousFirstRejectionDensity rank)

theorem measurable_continuousFirstRejectionIntegrand (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) : Measurable (continuousFirstRejectionIntegrand startsTested rank level lower upper) :=
  (measurable_continuousFirstRejectionDensity rank).indicator
    (measurable_continuousFirstRejectionDomain startsTested rank level lower upper)

private theorem continuousFirstRejectionAtRank_indicator (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) :
    continuousFirstRejectionAtRank startsTested rank level lower upper =
      ∫⁻ labels, continuousFirstRejectionIntegrand startsTested rank level lower upper labels := by
  unfold continuousFirstRejectionAtRank continuousFirstRejectionIntegrand
  rw [lintegral_indicator (measurable_continuousFirstRejectionDomain startsTested rank level lower upper)]

private theorem firstRejectionDensity_cons {rank : ℕ} {largest : ℝ} (nonnegative : 0 ≤ largest)
    (remaining : Fin (rank + 1) → ℝ) :
    continuousFirstRejectionDensity (rank + 1) (Fin.cons largest remaining) =
      ENNReal.ofReal largest⁻¹ * continuousFirstRejectionDensity rank remaining := by
  have index (i : Fin rank) : i.succ.castSucc = i.castSucc.succ := rfl
  have last : Fin.last (rank + 1) = (Fin.last rank).succ := rfl
  simp only [continuousFirstRejectionDensity, Fin.prod_univ_succ (n := rank), index, last,
    Fin.cons_succ]
  change ENNReal.ofReal ((largest⁻¹ * _) * _) = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr nonnegative), mul_assoc]

private theorem firstCoordinate_lintegral {rank : ℕ} (integrand : (Fin (rank + 2) → ℝ) → ℝ≥0∞)
    (measurable : Measurable integrand) :
    (∫⁻ labels, integrand labels) = ∫⁻ largest, ∫⁻ remaining : Fin (rank + 1) → ℝ,
      integrand (Fin.cons largest remaining) := by
  let join := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (rank + 2) => ℝ) 0).symm
  have preserving := (volume_preserving_piFinSuccAbove (fun _ : Fin (rank + 2) => ℝ) 0).symm
  have same (p : ℝ × (Fin (rank + 1) → ℝ)) : join p = Fin.cons p.1 p.2 := by
    simp [join, MeasurableEquiv.piFinSuccAbove_symm_apply]
  calc
    _ = ∫⁻ p : ℝ × (Fin (rank + 1) → ℝ), integrand (join p)
          ∂((volume : Measure ℝ).prod volume) := (preserving.lintegral_comp measurable).symm
    _ = ∫⁻ largest, ∫⁻ remaining : Fin (rank + 1) → ℝ,
          integrand (join (largest, remaining)) :=
        lintegral_prod (fun p => integrand (join p)) (measurable.comp join.measurable).aemeasurable
    _ = _ := by simp only [same]

def acceptedLargestLabel (startsTested : Bool) (level lower upper : ℝ) : Set ℝ :=
  {label | label ∈ Ico lower upper ∧ (startsTested = true → 3 * label < level)}

private theorem measurable_acceptedLargestLabel (startsTested : Bool) (level lower upper : ℝ) :
    MeasurableSet (acceptedLargestLabel startsTested level lower upper) := by
  cases startsTested
  · have same : acceptedLargestLabel false level lower upper = Ico lower upper := by
      ext label
      simp [acceptedLargestLabel]
    rw [same]
    exact measurableSet_Ico
  · have same : acceptedLargestLabel true level lower upper = Ico lower upper ∩
        {label : ℝ | 3 * label < level} := by
      ext label
      simp [acceptedLargestLabel]
    rw [same]
    apply measurableSet_Ico.inter
    exact measurableSet_lt (measurable_id.const_mul (3 : ℝ)) measurable_const

/-- The exact integral recurrence of a fixed non-singleton length, before
the sum over the two parity classes. -/
theorem continuousFirstRejectionAtRank_succ (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) (lowerNonnegative : 0 ≤ lower) :
    continuousFirstRejectionAtRank startsTested (rank + 1) level lower upper =
      ∫⁻ largest in acceptedLargestLabel startsTested level lower upper,
        ENNReal.ofReal largest⁻¹ *
          continuousFirstRejectionAtRank (!startsTested) rank (level - largest) lower largest := by
  rw [continuousFirstRejectionAtRank_indicator,
    firstCoordinate_lintegral _ (measurable_continuousFirstRejectionIntegrand _ _ _ _ _),
    ← lintegral_indicator (measurable_acceptedLargestLabel startsTested level lower upper)]
  apply lintegral_congr
  intro largest
  by_cases accepts : largest ∈ acceptedLargestLabel startsTested level lower upper
  · rw [indicator_of_mem accepts, continuousFirstRejectionAtRank_indicator,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro remaining
    have equivalence := continuousFirstRejectionDomain_cons_iff startsTested rank level lower upper largest remaining
    have remainingIff : Fin.cons largest remaining ∈ continuousFirstRejectionDomain startsTested
        (rank + 1) level lower upper ↔ remaining ∈ continuousFirstRejectionDomain (!startsTested)
          rank (level - largest) lower largest := by
      exact equivalence.trans ⟨fun membership => membership.2.2,
        fun membership => ⟨accepts.1, accepts.2, membership⟩⟩
    unfold continuousFirstRejectionIntegrand
    by_cases rejected : remaining ∈
        continuousFirstRejectionDomain (!startsTested) rank (level - largest) lower largest
    · rw [indicator_of_mem rejected, indicator_of_mem (remainingIff.mpr rejected)]
      exact firstRejectionDensity_cons (lowerNonnegative.trans accepts.1.1) remaining
    · rw [indicator_of_notMem rejected, indicator_of_notMem (fun member => rejected (remainingIff.mp member)),
        mul_zero]
  · rw [indicator_of_notMem accepts]
    have empty (remaining : Fin (rank + 1) → ℝ) :
        continuousFirstRejectionIntegrand startsTested (rank + 1) level lower upper
          (Fin.cons largest remaining) = 0 := by
      apply indicator_of_notMem
      intro member
      have split := (continuousFirstRejectionDomain_cons_iff startsTested rank level lower upper largest remaining).mp member
      exact accepts ⟨split.1, split.2.1⟩
    simp only [empty, lintegral_zero]

/-- The one-label term is precisely the tested terminal payment. The
untested phase cannot have a first rejection at its first label. -/
theorem continuousFirstRejectionAtRank_zero (startsTested : Bool) (level lower upper : ℝ) :
    continuousFirstRejectionAtRank startsTested 0 level lower upper =
      ∫⁻ label in Ico lower upper,
        if startsTested = true ∧ level ≤ 3 * label then ENNReal.ofReal ((label ^ 2)⁻¹) else 0 := by
  rw [continuousFirstRejectionAtRank_indicator, ← lintegral_indicator measurableSet_Ico]
  let join := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have preserving := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have mapped := preserving.lintegral_comp (measurable_continuousFirstRejectionIntegrand startsTested
    0 level lower upper)
  refine mapped.symm.trans ?_
  apply lintegral_congr
  intro label
  have test : rosserTestValue (fun _ : Fin (0 + 1) => label) (0 : Fin (0 + 1)) = 3 * label := by
    simp [rosserTestValue]
  have order : StrictAnti (fun _ : Fin 1 => label) := by
    intro first second less
    have equal : first = second := Subsingleton.elim _ _
    exact (ne_of_lt less equal).elim
  have membership : (fun _ : Fin 1 => label) ∈
      continuousFirstRejectionDomain startsTested 0 level lower upper ↔
      label ∈ Ico lower upper ∧ (startsTested = true ∧ level ≤ 3 * label) := by
    simp [continuousFirstRejectionDomain, test, order, rosserLevelTested_zero]
  change continuousFirstRejectionIntegrand startsTested 0 level lower upper (fun _ => label) = _
  unfold continuousFirstRejectionIntegrand
  by_cases inRange : label ∈ Ico lower upper
  · rw [indicator_of_mem inRange]
    by_cases doesStop : startsTested = true ∧ level ≤ 3 * label
    · rw [indicator_of_mem (membership.mpr ⟨inRange, doesStop⟩), if_pos doesStop]
      simp [continuousFirstRejectionDensity]
    · rw [indicator_of_notMem (fun h => doesStop (membership.mp h).2), if_neg doesStop]
  · rw [indicator_of_notMem inRange, indicator_of_notMem (fun h => inRange (membership.mp h).1)]

#print axioms continuousFirstRejectionAtRank_succ
#print axioms continuousFirstRejectionAtRank_zero

end

end UnifiedSievePilot
