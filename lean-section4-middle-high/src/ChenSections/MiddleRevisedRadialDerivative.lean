import ChenSections.MiddleRevisedRadialBoundary
import ChenSections.MiddleRevisedRadialConvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Real Set

namespace ChenSections.MiddleRevised

noncomputable section

/-- The radial density for one short gate and two equal long gates. -/
def radialB (total shortGate longGate : ℝ) : ℝ :=
  (∫ u in Ioc shortGate (total - 2 * longGate),
    longGateDensity (total - u) longGate longGate / u) / 4

/-- The scalar kernel H in the R009 radial integral. -/
def radialKernel (x : ℝ) : ℝ :=
  if 0 < x then 2 * log (1 + x) / (2 + x) else 0

/-- The two-gate density is continuous as a function of the total. -/
theorem longGateDensity_continuous {leftGate rightGate : ℝ}
    (leftPos : 0 < leftGate) (rightPos : 0 < rightGate) :
    Continuous (fun total => longGateDensity total leftGate rightGate) := by
  let cutoff (total : ℝ) := max total (leftGate + rightGate)
  have formula : (fun total => longGateDensity total leftGate rightGate) =
      fun total => log ((cutoff total - leftGate) * (cutoff total - rightGate) /
        (leftGate * rightGate)) / cutoff total := by
    funext total
    by_cases support : leftGate + rightGate < total
    · simp [longGateDensity, support, cutoff, max_eq_left support.le]
    · simp [longGateDensity, support, cutoff, max_eq_right (le_of_not_gt support),
        leftPos.ne', rightPos.ne', mul_comm]
  rw [formula]
  refine continuous_iff_continuousAt.mpr fun total => ?_
  have cutoffContinuous : Continuous cutoff := continuous_id.max continuous_const
  have gateSumLe : leftGate + rightGate ≤ cutoff total := le_max_right _ _
  have positive : 0 < cutoff total := by linarith
  have leftRemaining : 0 < cutoff total - leftGate := by linarith
  have rightRemaining : 0 < cutoff total - rightGate := by linarith
  have ratioContinuous : ContinuousAt (fun t => (cutoff t - leftGate) * (cutoff t - rightGate) /
      (leftGate * rightGate)) total := by
    fun_prop
  exact (ratioContinuous.log (div_pos (mul_pos leftRemaining rightRemaining)
    (mul_pos leftPos rightPos)).ne').div cutoffContinuous.continuousAt positive.ne'

private theorem mul_diagonal_density {total gate : ℝ} (gatePos : 0 < gate)
    (support : 2 * gate ≤ total) :
    total * longGateDensity total gate gate = 2 * log ((total - gate) / gate) := by
  by_cases interior : gate + gate < total
  · have totalPos : 0 < total := by linarith
    have ratioPos : 0 < (total - gate) / gate := div_pos (by linarith) gatePos
    rw [longGateDensity, ite_eq_left interior, ← div_mul_div_comm, Real.log_mul ratioPos.ne' ratioPos.ne']
    field_simp [totalPos.ne']
    ring
  · have boundary : total = gate + gate := by linarith
    rw [boundary]
    simp [longGateDensity, gatePos.ne']

/-- Scaling the equal-gate density gives the kernel H. -/
theorem longGateDensity_diagonal_eq_radialKernel {total gate : ℝ} (gatePos : 0 < gate) :
    longGateDensity total gate gate = radialKernel ((total - 2 * gate) / gate) / gate := by
  by_cases support : gate + gate < total
  · have totalPos : 0 < total := by linarith
    have kernelPositive : 0 < (total - 2 * gate) / gate := div_pos (by linarith) gatePos
    have logArgument : 1 + (total - 2 * gate) / gate = (total - gate) / gate := by
      field_simp
      ring
    have denominator : (2 + (total - 2 * gate) / gate) * gate = total := by
      field_simp
      ring
    rw [radialKernel, ite_eq_left kernelPositive, logArgument, div_div, denominator]
    exact (eq_div_iff totalPos.ne').2 (by
      rw [mul_comm]
      exact mul_diagonal_density gatePos (by linarith))
  · have kernelNonpositive : (total - 2 * gate) / gate ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) gatePos.le
    simp [longGateDensity, support, radialKernel, not_lt_of_ge kernelNonpositive]

/-- The kernel formula for B, including the empty integration interval. -/
theorem radialB_eq_radialKernel {total shortGate longGate : ℝ} (longPos : 0 < longGate) :
    radialB total shortGate longGate = 1 / (4 * longGate) *
      ∫ u in Ioc shortGate (total - 2 * longGate),
        radialKernel ((total - 2 * longGate - u) / longGate) / u := by
  calc
    _ = (∫ u in Ioc shortGate (total - 2 * longGate),
        (radialKernel ((total - 2 * longGate - u) / longGate) / u) / longGate) / 4 := by
      unfold radialB
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u _
      change longGateDensity (total - u) longGate longGate / u =
        (radialKernel ((total - 2 * longGate - u) / longGate) / u) / longGate
      rw [longGateDensity_diagonal_eq_radialKernel longPos,
        show total - u - 2 * longGate = total - 2 * longGate - u by ring]
      simp only [div_div, mul_comm u]
    _ = _ := by
      rw [MeasureTheory.integral_div]
      ring

private theorem radialKernel_nonneg (x : ℝ) : 0 ≤ radialKernel x := by
  by_cases positive : 0 < x
  · rw [radialKernel, ite_eq_left positive]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)
  · simp [radialKernel, positive]

/-- The R009 kernel increases up to an argument of one, including its zero region. -/
theorem radialKernel_monotoneOn : MonotoneOn radialKernel (Iic 1) := by
  let smooth (x : ℝ) := 2 * log (1 + x) / (2 + x)
  have derivative (x : ℝ) (nonnegative : 0 ≤ x) : HasDerivAt smooth
      ((2 * (1 + x)⁻¹ * (2 + x) - 2 * log (1 + x)) / (2 + x)^2) x := by
    have shiftOne : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
    have shiftTwo : HasDerivAt (fun t : ℝ => 2 + t) 1 x := (hasDerivAt_id' x).const_add 2
    have logDerivative := shiftOne.log (by linarith : 1 + x ≠ 0)
    simpa [smooth, div_eq_mul_inv] using
      (logDerivative.const_mul 2).fun_div shiftTwo (by linarith : 2 + x ≠ 0)
  have increasing : MonotoneOn smooth (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (derivative x hx.1).continuousAt.continuousWithinAt
    · exact fun x hx => (derivative x (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have inside : x ∈ Icc (0 : ℝ) 1 := interior_subset hx
      have shiftPositive : 0 < 1 + x := by linarith [inside.1]
      have logarithm : log (1 + x) ≤ 1 :=
        (Real.log_le_sub_one_of_pos shiftPositive).trans (by linarith [inside.2])
      have ratio : 1 ≤ (1 + x)⁻¹ * (2 + x) := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact (le_div_iff₀ shiftPositive).2 (by linarith)
      rw [(derivative x inside.1).deriv]
      exact div_nonneg (by linarith only [ratio, logarithm]) (sq_nonneg _)
  intro x hx y hy ordered
  by_cases positive : 0 < x
  · have yPositive := positive.trans_le ordered
    simpa [smooth, radialKernel, positive, yPositive] using
      increasing ⟨positive.le, hx⟩ ⟨yPositive.le, hy⟩ ordered
  · rw [show radialKernel x = 0 by simp [radialKernel, positive]]
    exact radialKernel_nonneg y

private theorem radial_integrand_integrable {total shortGate longGate : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate) :
    IntegrableOn (fun u => longGateDensity (total - u) longGate longGate / u)
      (Ioc shortGate (total - 2 * longGate)) := by
  have densityContinuous : Continuous (fun u => longGateDensity (total - u) longGate longGate) :=
    (longGateDensity_continuous longPos longPos).comp (continuous_const.sub continuous_id)
  have integrandContinuous : ContinuousOn (fun u => longGateDensity (total - u) longGate longGate / u)
      (Icc shortGate (total - 2 * longGate)) := by
    intro u hu
    exact (densityContinuous.continuousAt.div continuousAt_id (shortPos.trans_le hu.1).ne').continuousWithinAt
  exact (integrandContinuous.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- The radial density is increasing whenever the kernel arguments are at most one. -/
theorem radialB_monotoneOn {shortGate longGate : ℝ} (shortPos : 0 < shortGate)
    (longPos : 0 < longGate) :
    MonotoneOn (fun total => radialB total shortGate longGate) (Iic (shortGate + 3 * longGate)) := by
  intro left _ right rightLe ordered
  have intervalSubset : Ioc shortGate (left - 2 * longGate) ⊆ Ioc shortGate (right - 2 * longGate) :=
    Ioc_subset_Ioc_right (sub_le_sub_right ordered _)
  unfold radialB
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    (∫ u in Ioc shortGate (left - 2 * longGate), longGateDensity (left - u) longGate longGate / u) ≤
        ∫ u in Ioc shortGate (left - 2 * longGate), longGateDensity (right - u) longGate longGate / u := by
      apply setIntegral_mono_on (radial_integrand_integrable shortPos longPos)
        ((radial_integrand_integrable shortPos longPos).mono_set intervalSubset) measurableSet_Ioc
      intro u hu
      have uPos := shortPos.trans hu.1
      apply div_le_div_of_nonneg_right _ uPos.le
      simp only [longGateDensity_diagonal_eq_radialKernel longPos]
      apply div_le_div_of_nonneg_right _ longPos.le
      have rightBound : right ≤ shortGate + 3 * longGate := rightLe
      have rightArgument : (right - u - 2 * longGate) / longGate ≤ 1 :=
        (div_le_iff₀ longPos).2 (by linarith [hu.1])
      have argumentOrder : (left - u - 2 * longGate) / longGate ≤ (right - u - 2 * longGate) / longGate :=
        div_le_div_of_nonneg_right (by linarith) longPos.le
      exact radialKernel_monotoneOn (argumentOrder.trans rightArgument) rightArgument argumentOrder
    _ ≤ _ := by
      apply setIntegral_mono_set (radial_integrand_integrable shortPos longPos) _
        (Filter.Eventually.of_forall fun _ hu => intervalSubset hu)
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u hu => ?_)
      change 0 ≤ longGateDensity (right - u) longGate longGate / u
      rw [longGateDensity_diagonal_eq_radialKernel longPos]
      exact div_nonneg (div_nonneg (radialKernel_nonneg _) longPos.le) (shortPos.trans hu.1).le

private theorem integral_triangle_slice {total u longGate : ℝ} (longPos : 0 < longGate)
    (ordered : u + 2 * longGate ≤ total) :
    (∫ t in Icc (u + 2 * longGate) total, 1 / (u * (t - longGate - u))) =
      log ((total - longGate - u) / longGate) / u := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ordered]
  calc
    (∫ t in u + 2 * longGate..total, 1 / (u * (t - longGate - u))) =
        (∫ t in u + 2 * longGate..total, 1 / (t - (longGate + u))) / u := by
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro t _
      change 1 / (u * (t - longGate - u)) = (1 / (t - (longGate + u))) / u
      rw [show t - (longGate + u) = t - longGate - u by ring]
      simp [div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => 1 / t) (longGate + u),
        show u + 2 * longGate - (longGate + u) = longGate by ring,
        show total - (longGate + u) = total - longGate - u by ring,
        integral_one_div_of_pos longPos (by linarith)]

private theorem log_integral_eq_mixed {total shortGate longGate : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate) :
    (∫ u in Ioc shortGate (total - 2 * longGate), log ((total - longGate - u) / longGate) / u) =
      ∫ t in Ioc (shortGate + 2 * longGate) total, longGateDensity (t - longGate) shortGate longGate := by
  let triangle : Set (ℝ × ℝ) :=
    (Icc shortGate (total - 2 * longGate) ×ˢ Icc (shortGate + 2 * longGate) total) ∩
      {p | p.1 + 2 * longGate ≤ p.2}
  let reciprocal (p : ℝ × ℝ) : ℝ := 1 / (p.1 * (p.2 - longGate - p.1))
  have triangleCompact : IsCompact triangle :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_const) continuous_snd)
  have reciprocalContinuous : ContinuousOn reciprocal triangle := by
    intro p hp
    have uPos : 0 < p.1 := shortPos.trans_le hp.1.1.1
    have differencePos : 0 < p.2 - longGate - p.1 := by
      have sides : p.1 + 2 * longGate ≤ p.2 := hp.2
      linarith
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun p : ℝ × ℝ => 1 / (p.1 * (p.2 - longGate - p.1))) p
    have denominatorContinuous : Continuous (fun z : ℝ × ℝ => z.1 * (z.2 - longGate - z.1)) :=
      continuous_fst.mul ((continuous_snd.sub continuous_const).sub continuous_fst)
    exact continuousAt_const.div denominatorContinuous.continuousAt (mul_pos uPos differencePos).ne'
  have integrable : Integrable (triangle.indicator reciprocal) (volume : Measure (ℝ × ℝ)) :=
    (reciprocalContinuous.integrableOn_compact triangleCompact).integrable_indicator
      triangleCompact.isClosed.measurableSet
  have inTriangle {u t : ℝ} (hu : u ∈ Ioc shortGate (total - 2 * longGate))
      (ht : t ∈ Ioc (shortGate + 2 * longGate) total) :
      (u, t) ∈ triangle ↔ u + 2 * longGate ≤ t :=
    ⟨fun h => h.2, fun h => ⟨⟨⟨hu.1.le, hu.2⟩, ⟨ht.1.le, ht.2⟩⟩, h⟩⟩
  have firstSlice (u : ℝ) (hu : u ∈ Ioc shortGate (total - 2 * longGate)) :
      (∫ t in Ioc (shortGate + 2 * longGate) total,
        triangle.indicator reciprocal (u, t)) = log ((total - longGate - u) / longGate) / u := by
    have sectionEq : Ioc (shortGate + 2 * longGate) total ∩ {t | u + 2 * longGate ≤ t} =
        Icc (u + 2 * longGate) total := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨h.2, h.1.2⟩
      · intro h
        exact ⟨⟨by linarith [hu.1, h.1], h.2⟩, h.1⟩
    calc
      (∫ t in Ioc (shortGate + 2 * longGate) total, triangle.indicator reciprocal (u, t)) =
          ∫ t in Ioc (shortGate + 2 * longGate) total,
            {t | u + 2 * longGate ≤ t}.indicator (fun t => reciprocal (u, t)) t := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        change triangle.indicator reciprocal (u, t) =
          {t | u + 2 * longGate ≤ t}.indicator (fun t => reciprocal (u, t)) t
        simp only [Set.indicator_apply, inTriangle hu ht, mem_ofPred_eq]
      _ = _ := by
        have sectionMeasurable : MeasurableSet {t : ℝ | u + 2 * longGate ≤ t} := measurableSet_Ici
        rw [setIntegral_indicator sectionMeasurable, sectionEq]
        exact integral_triangle_slice longPos (by linarith [hu.2])
  have secondSlice (t : ℝ) (ht : t ∈ Ioc (shortGate + 2 * longGate) total) :
      (∫ u in Ioc shortGate (total - 2 * longGate), triangle.indicator reciprocal (u, t)) =
        longGateDensity (t - longGate) shortGate longGate := by
    have sectionEq : Ioc shortGate (total - 2 * longGate) ∩ {u | u + 2 * longGate ≤ t} =
        Ioc shortGate (t - 2 * longGate) := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨h.1.1, by linarith [h.2]⟩
      · intro h
        exact ⟨⟨h.1, by linarith [h.2, ht.2]⟩, by linarith [h.2]⟩
    calc
      (∫ u in Ioc shortGate (total - 2 * longGate), triangle.indicator reciprocal (u, t)) =
          ∫ u in Ioc shortGate (total - 2 * longGate),
            {u | u + 2 * longGate ≤ t}.indicator (fun u => reciprocal (u, t)) u := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        change triangle.indicator reciprocal (u, t) =
          {u | u + 2 * longGate ≤ t}.indicator (fun u => reciprocal (u, t)) u
        simp only [Set.indicator_apply, inTriangle hu ht, mem_ofPred_eq]
      _ = _ := by
        have sectionMeasurable : MeasurableSet {u : ℝ | u + 2 * longGate ≤ t} :=
          (isClosed_le (continuous_id.add continuous_const) continuous_const).measurableSet
        rw [setIntegral_indicator sectionMeasurable, sectionEq,
          longGateDensity_eq_reciprocal_integral shortPos longPos,
          show t - longGate - longGate = t - 2 * longGate by ring]
  calc
    (∫ u in Ioc shortGate (total - 2 * longGate), log ((total - longGate - u) / longGate) / u) =
        ∫ u in Ioc shortGate (total - 2 * longGate), ∫ t in Ioc (shortGate + 2 * longGate) total,
          triangle.indicator reciprocal (u, t) := by
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu => (firstSlice u hu).symm
    _ = ∫ t in Ioc (shortGate + 2 * longGate) total, ∫ u in Ioc shortGate (total - 2 * longGate),
          triangle.indicator reciprocal (u, t) := by
      apply integral_integral_swap
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact integrable.integrableOn
    _ = _ := setIntegral_congr_fun measurableSet_Ioc secondSlice

/-- The weighted radial density has a primitive representation in terms of the
two-gate densities. The logarithm term is integrated over the triangle that
projects to the short-long convolution. -/
theorem radial_mul_eq_integrals {total shortGate longGate : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate)
    (support : shortGate + 2 * longGate < total) :
    4 * (total * radialB total shortGate longGate) =
      (∫ s in 2 * longGate..total - shortGate, longGateDensity s longGate longGate) +
        2 * ∫ t in shortGate + 2 * longGate..total, longGateDensity (t - longGate) shortGate longGate := by
  have ordered : shortGate ≤ total - 2 * longGate := by linarith
  have densityContinuous : Continuous (fun u => longGateDensity (total - u) longGate longGate) :=
    (longGateDensity_continuous longPos longPos).comp (continuous_const.sub continuous_id)
  have densityIntegrable : IntegrableOn (fun u => longGateDensity (total - u) longGate longGate)
      (Ioc shortGate (total - 2 * longGate)) :=
    (densityContinuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have logContinuous : ContinuousOn (fun u => log ((total - longGate - u) / longGate) / u)
      (Icc shortGate (total - 2 * longGate)) := by
    intro u hu
    have uPos := shortPos.trans_le hu.1
    have ratioPos : 0 < (total - longGate - u) / longGate := div_pos (by linarith [hu.2]) longPos
    apply ContinuousAt.continuousWithinAt
    have ratioContinuous : ContinuousAt (fun u => (total - longGate - u) / longGate) u := by fun_prop
    exact (ratioContinuous.log ratioPos.ne').div continuousAt_id uPos.ne'
  have logIntegrable : IntegrableOn (fun u => log ((total - longGate - u) / longGate) / u)
      (Ioc shortGate (total - 2 * longGate)) :=
    (logContinuous.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have split (u : ℝ) (hu : u ∈ Ioc shortGate (total - 2 * longGate)) :
      total * (longGateDensity (total - u) longGate longGate / u) =
        longGateDensity (total - u) longGate longGate +
          2 * (log ((total - longGate - u) / longGate) / u) := by
    have uPos := shortPos.trans hu.1
    calc
      _ = longGateDensity (total - u) longGate longGate +
          (total - u) * longGateDensity (total - u) longGate longGate / u := by
        field_simp [uPos.ne']
        ring
      _ = _ := by
        rw [mul_diagonal_density longPos (by linarith [hu.2]),
          show total - u - longGate = total - longGate - u by ring]
        ring
  have reflected :
      (∫ u in Ioc shortGate (total - 2 * longGate), longGateDensity (total - u) longGate longGate) =
        ∫ s in 2 * longGate..total - shortGate, longGateDensity s longGate longGate := by
    rw [← intervalIntegral.integral_of_le ordered,
      intervalIntegral.integral_comp_sub_left (fun s => longGateDensity s longGate longGate) total,
      show total - (total - 2 * longGate) = 2 * longGate by ring]
  calc
    _ = ∫ u in Ioc shortGate (total - 2 * longGate),
        total * (longGateDensity (total - u) longGate longGate / u) := by
      rw [radialB, integral_const_mul]
      ring
    _ = ∫ u in Ioc shortGate (total - 2 * longGate),
        longGateDensity (total - u) longGate longGate +
          2 * (log ((total - longGate - u) / longGate) / u) :=
      setIntegral_congr_fun measurableSet_Ioc split
    _ = _ := by
      rw [integral_add densityIntegrable (logIntegrable.const_mul 2), integral_const_mul, reflected,
        log_integral_eq_mixed shortPos longPos, ← intervalIntegral.integral_of_le support.le]

/-- The density vanishes when the gates leave no interval of integration. -/
theorem radialB_eq_zero {total shortGate longGate : ℝ} (below : total ≤ shortGate + 2 * longGate) :
    radialB total shortGate longGate = 0 := by
  have empty : Ioc shortGate (total - 2 * longGate) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    linarith [hu.1, hu.2]
  simp [radialB, empty]

private theorem radial_mul_eq_integrals_all {total shortGate longGate : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate) :
    4 * (total * radialB total shortGate longGate) =
      (∫ s in 2 * longGate..total - shortGate, longGateDensity s longGate longGate) +
        2 * ∫ t in shortGate + 2 * longGate..total, longGateDensity (t - longGate) shortGate longGate := by
  by_cases support : shortGate + 2 * longGate < total
  · exact radial_mul_eq_integrals shortPos longPos support
  · have below := le_of_not_gt support
    have sameZero : (∫ s in 2 * longGate..total - shortGate, longGateDensity s longGate longGate) = 0 := by
      calc
        _ = ∫ _ in 2 * longGate..total - shortGate, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_ge (show total - shortGate ≤ 2 * longGate by linarith)]
          intro s hs
          exact ite_eq_right (show ¬ longGate + longGate < s by linarith [hs.2])
        _ = 0 := by simp
    have mixedZero :
        (∫ t in shortGate + 2 * longGate..total, longGateDensity (t - longGate) shortGate longGate) = 0 := by
      calc
        _ = ∫ _ in shortGate + 2 * longGate..total, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_ge below]
          intro t ht
          exact ite_eq_right (show ¬ shortGate + longGate < t - longGate by linarith [ht.2])
        _ = 0 := by simp
    simp [radialB_eq_zero below, sameZero, mixedZero]

/-- The radial derivative, including the endpoint where the density starts. -/
theorem radial_mul_hasDerivAt_all {total shortGate longGate : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate) :
    HasDerivAt (fun x => x * radialB x shortGate longGate) (radialBoundary total shortGate longGate) total := by
  have sameDerivative := ((longGateDensity_continuous longPos longPos).integral_hasStrictDerivAt
    (2 * longGate) (total - shortGate)).hasDerivAt
  have shifted := sameDerivative.comp total ((hasDerivAt_id' total).sub_const shortGate)
  have mixedContinuous : Continuous (fun t => longGateDensity (t - longGate) shortGate longGate) :=
    (longGateDensity_continuous shortPos longPos).comp (continuous_id.sub continuous_const)
  have mixedDerivative := (mixedContinuous.integral_hasStrictDerivAt
    (shortGate + 2 * longGate) total).hasDerivAt
  have combined : HasDerivAt (fun x =>
      ((∫ s in 2 * longGate..x - shortGate, longGateDensity s longGate longGate) +
        2 * ∫ t in shortGate + 2 * longGate..x, longGateDensity (t - longGate) shortGate longGate) / 4)
      (radialBoundary total shortGate longGate) total := by
    simpa only [radialBoundary, Function.comp_def, Pi.add_apply, mul_one] using
      (shifted.add (mixedDerivative.const_mul 2)).div_const 4
  refine combined.congr_of_eventuallyEq ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have equality := radial_mul_eq_integrals_all (total := x) shortPos longPos
  linarith only [equality]

/-- The radial derivative on the interior of the support, with the normalization of R009. -/
theorem radial_mul_hasDerivAt {total shortGate longGate : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate)
    (_support : shortGate + 2 * longGate < total) :
    HasDerivAt (fun x => x * radialB x shortGate longGate) (radialBoundary total shortGate longGate) total :=
  radial_mul_hasDerivAt_all shortPos longPos

/-- The R009 radial density is continuous, with zero values below its support. -/
theorem radialB_continuous {shortGate longGate : ℝ} (shortPos : 0 < shortGate)
    (longPos : 0 < longGate) : Continuous (fun x => radialB x shortGate longGate) := by
  refine continuous_iff_continuousAt.mpr fun total => ?_
  by_cases positive : 0 < total
  · have weighted := (radial_mul_hasDerivAt_all (total := total) shortPos longPos).continuousAt
    apply (weighted.div continuousAt_id positive.ne').congr
    filter_upwards [Ioi_mem_nhds positive] with x hx
    change x * radialB x shortGate longGate / x = _
    rw [mul_comm x, mul_div_cancel_right₀ _ (show 0 < x from hx).ne']
  · have below : total < shortGate + 2 * longGate := by linarith [le_of_not_gt positive]
    apply (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) total from continuousAt_const).congr
    filter_upwards [Iio_mem_nhds below] with x hx
    exact (radialB_eq_zero (show x < shortGate + 2 * longGate from hx).le).symm

#print axioms radialB_eq_radialKernel
#print axioms radialB_monotoneOn
#print axioms radial_mul_eq_integrals
#print axioms radial_mul_hasDerivAt
#print axioms radial_mul_hasDerivAt_all
#print axioms radialB_continuous

end

end ChenSections.MiddleRevised
