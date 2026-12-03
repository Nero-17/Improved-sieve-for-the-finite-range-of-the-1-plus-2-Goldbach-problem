import SwitchedLongGateAverage

namespace UnifiedSievePilot

open MeasureTheory Set

noncomputable section

/-- Uniform upper error on each of the two halves of a gate window. -/
def pilotLongTwoGateStep (left right firstError secondError gate : ℝ) : ℝ :=
  if gate ≤ (left + right) / 2 then firstError else secondError

private theorem pilotLongTwoGateStep_measurable (left right firstError secondError : ℝ) :
    Measurable (pilotLongTwoGateStep left right firstError secondError) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private theorem pilotLongTwoGateStep_intervalIntegral
    {left right : ℝ} (ordered : left < right) (firstError secondError : ℝ) :
    ∫ u in Ioc left right, pilotLongTwoGateStep left right firstError secondError u =
      (right - left) * ((firstError + secondError) / 2) := by
  let midpoint : ℝ := (left + right) / 2
  have leftOrder : left ≤ midpoint := by dsimp [midpoint]; linarith
  have rightOrder : midpoint ≤ right := by dsimp [midpoint]; linarith
  have first : (∫ u in left..midpoint, pilotLongTwoGateStep left right firstError secondError u) =
      (midpoint - left) * firstError := by
    rw [intervalIntegral.integral_of_le leftOrder]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => firstError) (fun u member => by
      simp [pilotLongTwoGateStep, show u ≤ (left + right) / 2 from member.2])]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le leftOrder, smul_eq_mul]
  have second : (∫ u in midpoint..right, pilotLongTwoGateStep left right firstError secondError u) =
      (right - midpoint) * secondError := by
    rw [intervalIntegral.integral_of_le rightOrder]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => secondError) (fun u member => by
      simp [pilotLongTwoGateStep, not_le_of_gt (show (left + right) / 2 < u from member.1)])]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le rightOrder, smul_eq_mul]
  have integrable (a b : ℝ) :
      IntervalIntegrable (pilotLongTwoGateStep left right firstError secondError) volume a b := by
    have boundedOn (l r : ℝ) :
        IntegrableOn (pilotLongTwoGateStep left right firstError secondError) (Ioc l r) := by
      let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc l r)) := isFiniteMeasure_restrict.mpr (by simp)
      apply Integrable.of_mem_Icc (min firstError secondError) (max firstError secondError)
        (pilotLongTwoGateStep_measurable _ _ _ _).aemeasurable
      exact Filter.Eventually.of_forall fun u => by
        unfold pilotLongTwoGateStep
        split <;> simp
    exact ⟨boundedOn a b, boundedOn b a⟩
  rw [← intervalIntegral.integral_of_le ordered.le,
    ← intervalIntegral.integral_add_adjacent_intervals (integrable left midpoint) (integrable midpoint right),
    first, second]
  dsimp [midpoint]
  ring

/-- The uniform product of independent gate parameters has the half-window
arithmetic mean as its first moment, and the square of the mean as its mixed moment. -/
theorem pilotLongTwoGateStep_average
    {left right firstError secondError : ℝ} (ordered : left < right) (companion : ℝ) :
    let step := pilotLongTwoGateStep left right firstError secondError
    let mean := (firstError + secondError) / 2
    let μ := pilotLongGatePairMeasure left right left right
    Integrable (fun z : ℝ × ℝ =>
      (4 / 27) * ((step z.1 + step z.2) * companion + step z.1 * step z.2)) μ ∧
    (∫ z : ℝ × ℝ, (4 / 27) * ((step z.1 + step z.2) * companion + step z.1 * step z.2) ∂μ) =
      (right - left) ^ 2 * ((4 / 27) * (2 * mean * companion + mean ^ 2)) := by
  dsimp only
  let step := pilotLongTwoGateStep left right firstError secondError
  let mean := (firstError + secondError) / 2
  let window := (volume : Measure ℝ).restrict (Ioc left right)
  let : IsFiniteMeasure window := isFiniteMeasure_restrict.mpr (by simp)
  let integrand (z : ℝ × ℝ) : ℝ :=
    (4 / 27) * ((step z.1 + step z.2) * companion + step z.1 * step z.2)
  have measurableFst : Measurable (fun z : ℝ × ℝ => step z.1) :=
    (pilotLongTwoGateStep_measurable _ _ _ _).comp measurable_fst
  have measurableSnd : Measurable (fun z : ℝ × ℝ => step z.2) :=
    (pilotLongTwoGateStep_measurable _ _ _ _).comp measurable_snd
  have integrable : Integrable integrand (window.prod window) := by
    let A := (4 / 27 : ℝ) * ((firstError + firstError) * companion + firstError * firstError)
    let B := (4 / 27 : ℝ) * ((firstError + secondError) * companion + firstError * secondError)
    let C := (4 / 27 : ℝ) * ((secondError + firstError) * companion + secondError * firstError)
    let D := (4 / 27 : ℝ) * ((secondError + secondError) * companion + secondError * secondError)
    apply Integrable.of_mem_Icc (min (min A B) (min C D)) (max (max A B) (max C D))
      (measurable_const.mul (((measurableFst.add measurableSnd).mul measurable_const).add
        (measurableFst.mul measurableSnd))).aemeasurable
    exact Filter.Eventually.of_forall fun z => by
      change integrand z ∈ Icc (min (min A B) (min C D)) (max (max A B) (max C D))
      simp only [integrand, step, pilotLongTwoGateStep]
      split_ifs <;> simp [A, B, C, D]
  have stepIntegrable : Integrable step window := by
    apply Integrable.of_mem_Icc (min firstError secondError) (max firstError secondError)
      (pilotLongTwoGateStep_measurable _ _ _ _).aemeasurable
    exact Filter.Eventually.of_forall fun u => by
      unfold pilotLongTwoGateStep
      split <;> simp
  have stepIntegral : (∫ u, step u ∂window) = (right - left) * mean :=
    pilotLongTwoGateStep_intervalIntegral ordered firstError secondError
  have constant (u : ℝ) : (∫ _ : ℝ, u ∂window) = (right - left) * u := by
    dsimp only [window]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ordered.le, smul_eq_mul]
  have inner (u : ℝ) : (∫ v, integrand (u, v) ∂window) =
      (4 / 27) * ((right - left) * (step u * companion) + (companion + step u) * ((right - left) * mean)) := by
    have formula : (fun v => integrand (u, v)) =
        fun v => (4 / 27) * (step u * companion + (companion + step u) * step v) := by
      ext v
      dsimp only [integrand]
      ring
    rw [formula, integral_const_mul,
      integral_add (integrable_const _) (stepIntegrable.const_mul _),
      integral_const_mul (μ := window) (companion + step u) step, constant, stepIntegral]
  change Integrable integrand (window.prod window) ∧ (∫ z, integrand z ∂window.prod window) = _
  refine ⟨integrable, ?_⟩
  rw [integral_prod _ integrable]
  simp_rw [inner]
  have outer (u : ℝ) :
      (right - left) * (step u * companion) + (companion + step u) * ((right - left) * mean) =
        (right - left) * companion * mean + ((right - left) * companion + (right - left) * mean) * step u := by
    ring
  simp_rw [outer]
  rw [integral_const_mul, integral_add (integrable_const _) (stepIntegrable.const_mul _),
    integral_const_mul (μ := window) ((right - left) * companion + (right - left) * mean) step,
    constant, stepIntegral]
  change _ = (right - left) ^ 2 * ((4 / 27) * (2 * mean * companion + mean ^ 2))
  ring

#print axioms pilotLongTwoGateStep_average

end

end UnifiedSievePilot
