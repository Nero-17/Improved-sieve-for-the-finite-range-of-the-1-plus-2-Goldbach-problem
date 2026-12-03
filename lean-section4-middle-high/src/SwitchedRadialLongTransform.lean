import SwitchedRadialJumpPayment
import Mathlib.MeasureTheory.Integral.Prod

namespace UnifiedSievePilot

open MeasureTheory Set Real

noncomputable section

/-- The compactly supported radial weight in physical logarithms. -/
def switchedLongQuarticWeight (length center t : ℝ) : ℝ :=
  switchedRadialQuartic length (max 0 (center - t))

def switchedLongContinuousColumns
    (length center firstGate firstCap secondGate secondCap : ℝ) : ℝ :=
  ∫ x in firstGate..firstCap,
    (∫ y in secondGate..secondCap, switchedLongQuarticWeight length (center - y) x / y) / x

theorem switchedLongGateDensity_scale_right {scale total first second : ℝ}
    (scalePositive : 0 < scale) (firstPositive : 0 < first) (secondPositive : 0 < second) :
    switchedLongGateDensity (total * scale) (first * scale) (second * scale) =
      switchedLongGateDensity total first second / scale := by
  by_cases supported : first + second < total
  · have scaled : first * scale + second * scale < total * scale := by
      rw [← add_mul]
      exact mul_lt_mul_of_pos_right supported scalePositive
    have ratio : ((total * scale - first * scale) * (total * scale - second * scale)) /
        ((first * scale) * (second * scale)) = ((total - first) * (total - second)) / (first * second) := by
      field_simp [scalePositive.ne', firstPositive.ne', secondPositive.ne'] <;> ring
    rw [switchedLongGateDensity, ite_eq_left scaled, switchedLongGateDensity,
      ite_eq_left supported, ratio, div_div]
  · have scaled : ¬ first * scale + second * scale < total * scale := by
      rw [← add_mul]
      exact not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt supported) scalePositive.le)
    simp [switchedLongGateDensity, scaled, supported]

/-- Reflecting the second logarithm isolates the positive radial coordinate. -/
theorem switchedLongColumn_integral_reflect {length center first gate cap : ℝ}
    (gateInCap : gate ≤ cap) (centerBelow : center - first ≤ cap) :
    (∫ second in gate..cap, switchedLongQuarticWeight length (center - second) first / second) =
      ∫ v in Ioc 0 (center - first - gate), switchedRadialQuartic length v / (center - first - v) := by
  have reflected : (fun second => switchedLongQuarticWeight length (center - second) first / second) =
      (fun second => (fun v => switchedRadialQuartic length (max 0 v) / (center - first - v))
        (center - first - second)) := by
    funext second
    change switchedRadialQuartic length (max 0 (center - second - first)) / second =
      switchedRadialQuartic length (max 0 (center - first - second)) /
        (center - first - (center - first - second))
    rw [show center - second - first = center - first - second by ring,
      show center - first - (center - first - second) = second by ring]
  have clamped : (fun v => switchedRadialQuartic length (max 0 v) / (center - first - v)) =
      (Ioi (0 : ℝ)).indicator (fun v => switchedRadialQuartic length v / (center - first - v)) := by
    funext v
    by_cases positive : 0 < v
    · simp [positive, max_eq_right positive.le]
    · simp [positive, max_eq_left (le_of_not_gt positive), switchedRadialQuartic, switchedRadialBase]
  have intersection : Ioc (center - first - cap) (center - first - gate) ∩ Ioi 0 =
      Ioc 0 (center - first - gate) := by
    ext v
    constructor
    · exact fun member => ⟨member.2, member.1.2⟩
    · exact fun member => ⟨⟨(sub_nonpos.mpr centerBelow).trans_lt member.1, member.2⟩, member.1⟩
  rw [reflected, intervalIntegral.integral_comp_sub_left
    (fun v => switchedRadialQuartic length (max 0 v) / (center - first - v)) (center - first),
    intervalIntegral.integral_of_le (sub_le_sub_left gateInCap (center - first)), clamped,
    setIntegral_indicator measurableSet_Ioi, intersection]

/-- On common caps covering the active region, the continuous long columns
are the radial kernel integrated against the two-gate density. -/
theorem switchedLongContinuousColumns_eq_radialIntegral
    {length center firstGate secondGate cap : ℝ}
    (firstPositive : 0 < firstGate) (secondPositive : 0 < secondGate)
    (firstInCap : firstGate ≤ cap) (secondInCap : secondGate ≤ cap)
    (firstCovers : center ≤ cap + firstGate) (secondCovers : center ≤ cap + secondGate) :
    switchedLongContinuousColumns length center firstGate cap secondGate cap =
      ∫ v in Ioi (0 : ℝ), switchedRadialQuartic length v * switchedLongGateDensity (center - v) firstGate secondGate := by
  let radialTop := center - firstGate - secondGate
  let triangle : Set (ℝ × ℝ) := {z | z.2 ≤ center - z.1 - secondGate}
  let kernel (z : ℝ × ℝ) := switchedRadialQuartic length z.2 /
    (max firstGate z.1 * max secondGate (center - z.1 - z.2))
  have triangleMeasurable : MeasurableSet triangle := by
    exact (isClosed_le continuous_snd ((continuous_const.sub continuous_fst).sub continuous_const)).measurableSet
  have kernelContinuous : Continuous kernel := by
    have numerator : Continuous (fun z : ℝ × ℝ => switchedRadialQuartic length z.2) := by
      unfold switchedRadialQuartic switchedRadialBase
      fun_prop
    exact numerator.div (by fun_prop) (fun z =>
      (mul_pos (firstPositive.trans_le (le_max_left _ _))
        (secondPositive.trans_le (le_max_left _ _))).ne')
  have kernelIntegrable : Integrable kernel
      ((volume.restrict (Ioc firstGate cap)).prod (volume.restrict (Ioc 0 radialTop))) :=
    by
      rw [Measure.prod_restrict]
      have compact := (isCompact_Icc (a := firstGate) (b := cap)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := radialTop))
      exact (kernelContinuous.continuousOn.integrableOn_compact compact).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have triangleIntegrable := kernelIntegrable.indicator triangleMeasurable
  have firstSlice (x : ℝ) (inside : x ∈ Ioc firstGate cap) :
      (∫ y in secondGate..cap, switchedLongQuarticWeight length (center - y) x / y) / x =
        ∫ v in Ioc (0 : ℝ) radialTop, triangle.indicator kernel (x,v) := by
    have centerBelow : center - x ≤ cap := by linarith [inside.1]
    have sectionMeasurable : MeasurableSet (Iic (center - x - secondGate)) := measurableSet_Iic
    have gated_eq : (fun v => triangle.indicator kernel (x,v)) =
        (Iic (center - x - secondGate)).indicator (fun v => kernel (x,v)) := by
      funext v
      by_cases supported : v ≤ center - x - secondGate <;> simp [triangle, Set.indicator_apply, supported]
    have sectionEq : Ioc (0 : ℝ) radialTop ∩ Iic (center - x - secondGate) =
        Ioc 0 (center - x - secondGate) := by
      have upper : center - x - secondGate ≤ radialTop := by dsimp [radialTop]; linarith [inside.1]
      ext v
      constructor
      · exact fun member => ⟨member.1.1, member.2⟩
      · exact fun member => ⟨⟨member.1, member.2.trans upper⟩, member.2⟩
    rw [switchedLongColumn_integral_reflect secondInCap centerBelow, gated_eq,
      setIntegral_indicator sectionMeasurable, sectionEq, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v member
    have secondInside : secondGate ≤ center - x - v := by linarith [member.2]
    change switchedRadialQuartic length v / (center - x - v) / x = kernel (x,v)
    simp only [kernel, max_eq_right inside.1.le, max_eq_right secondInside, div_div, mul_comm x]
  have secondSlice (v : ℝ) (inside : v ∈ Ioc (0 : ℝ) radialTop) :
      (∫ x in Ioc firstGate cap, triangle.indicator kernel (x,v)) =
        switchedRadialQuartic length v * switchedLongGateDensity (center - v) firstGate secondGate := by
    have triangle_iff (x : ℝ) : (x,v) ∈ triangle ↔ x ≤ center - v - secondGate := by
      change v ≤ center - x - secondGate ↔ x ≤ center - v - secondGate
      constructor <;> intro h <;> linarith
    have gated_eq : (fun x => triangle.indicator kernel (x,v)) =
        (Iic (center - v - secondGate)).indicator (fun x => kernel (x,v)) := by
      funext x
      simp only [Set.indicator_apply, triangle_iff, mem_Iic]
    have sectionEq : Ioc firstGate cap ∩ Iic (center - v - secondGate) =
        Ioc firstGate (center - v - secondGate) := by
      have upper : center - v - secondGate ≤ cap := by linarith [inside.1]
      ext x
      constructor
      · exact fun member => ⟨member.1.1, member.2⟩
      · exact fun member => ⟨⟨member.1, member.2.trans upper⟩, member.2⟩
    rw [gated_eq, setIntegral_indicator measurableSet_Iic, sectionEq,
      switchedLongGateDensity_eq_reciprocal_integral firstPositive secondPositive, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x member
    have secondInside : secondGate ≤ center - x - v := by linarith [member.2]
    change kernel (x,v) = switchedRadialQuartic length v * (1 / (x * (center - v - x)))
    rw [show center - v - x = center - x - v by ring]
    simp only [kernel, max_eq_right member.1.le, max_eq_right secondInside, div_eq_mul_inv, one_mul]
  have beyondSupport (v : ℝ) (outside : v ∉ Iic radialTop) :
      switchedRadialQuartic length v * switchedLongGateDensity (center - v) firstGate secondGate = 0 := by
    have unsupported : ¬firstGate + secondGate < center - v := by
      have above : radialTop < v := lt_of_not_ge outside
      dsimp [radialTop] at above
      linarith
    rw [switchedLongGateDensity, ite_eq_right unsupported, mul_zero]
  have radialInterval : (∫ v in Ioc (0 : ℝ) radialTop,
      switchedRadialQuartic length v * switchedLongGateDensity (center - v) firstGate secondGate) =
      ∫ v in Ioi (0 : ℝ), switchedRadialQuartic length v * switchedLongGateDensity (center - v) firstGate secondGate := by
    have extension := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume.restrict (Ioi (0 : ℝ))) (s := Iic radialTop) beyondSupport
    have intersection : Iic radialTop ∩ Ioi (0 : ℝ) = Ioc 0 radialTop := by
      ext v
      exact ⟨fun member => ⟨member.2, member.1⟩, fun member => ⟨member.2, member.1⟩⟩
    rw [Measure.restrict_restrict measurableSet_Iic, intersection] at extension
    exact extension
  unfold switchedLongContinuousColumns
  rw [intervalIntegral.integral_of_le firstInCap]
  calc
    _ = ∫ x in Ioc firstGate cap, ∫ v in Ioc (0 : ℝ) radialTop, triangle.indicator kernel (x,v) :=
      setIntegral_congr_fun measurableSet_Ioc firstSlice
    _ = ∫ v in Ioc (0 : ℝ) radialTop, ∫ x in Ioc firstGate cap, triangle.indicator kernel (x,v) :=
      integral_integral_swap (f := fun x v => triangle.indicator kernel (x,v)) triangleIntegrable
    _ = ∫ v in Ioc (0 : ℝ) radialTop,
        switchedRadialQuartic length v * switchedLongGateDensity (center - v) firstGate secondGate :=
      setIntegral_congr_fun measurableSet_Ioc secondSlice
    _ = _ := radialInterval

#print axioms switchedLongContinuousColumns_eq_radialIntegral

end
end UnifiedSievePilot
