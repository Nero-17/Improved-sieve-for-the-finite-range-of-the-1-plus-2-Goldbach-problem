import SprintCentralAbelMertens
import Mathlib.NumberTheory.AbelSummation

namespace UnifiedSievePilot

open Real Finset MeasureTheory Set ChenSections.MiddleRevised

noncomputable section

private theorem centralOrdinaryHarmonicPrefix_monotone : Monotone centralHarmonicPrefix := by
  intro left right order
  have split := centralHarmonicPrefix_add_mass order
  have nonnegative : 0 ≤ reciprocalPrimeMass left right := by
    unfold reciprocalPrimeMass
    exact sum_nonneg (fun _ _ => by positivity)
  linarith only [split, nonnegative]

private theorem centralOrdinary_cutoffRamp_identity {cutoff radius : ℝ}
    (cutoffPositive : 0 < cutoff) (ordered : cutoff ≤ radius) :
    (∑ p ∈ (Finset.Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime, (1 / (p : ℝ) - 1 / radius)) =
      (∫ x in cutoff..radius, reciprocalPrimeMass cutoff x) / radius := by
  have radiusPositive := cutoffPositive.trans_le ordered
  let coefficient (p : ℕ) : ℝ := if p.Prime then 1 / (p : ℝ) else 0
  let weight (x : ℝ) : ℝ := 1 - x / radius
  have derivative (x : ℝ) : HasDerivAt weight (-(1 / radius)) x := by
    simpa only [id_eq, zero_sub] using ((hasDerivAt_id x).div_const radius).const_sub 1
  have integrable : IntegrableOn (deriv weight) (Set.Icc cutoff radius) := by
    rw [show deriv weight = (fun _ => -(1 / radius)) from funext fun x => (derivative x).deriv]
    exact integrable_const _
  have prefixSum (x : ℝ) : (∑ p ∈ Finset.Icc 0 ⌊x⌋₊, coefficient p) = centralHarmonicPrefix x := by
    rw [centralHarmonicPrefix, sum_filter]
  have weighted :
      (∑ p ∈ (Finset.Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime, (1 / (p : ℝ) - 1 / radius)) =
        ∑ p ∈ Finset.Ioc ⌊cutoff⌋₊ ⌊radius⌋₊, weight p * coefficient p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases prime : p.Prime
    · simp only [prime, ite_true, coefficient, weight]
      field_simp [radiusPositive.ne', (Nat.cast_pos.mpr prime.pos : (0 : ℝ) < p).ne']
      <;> ring
    · simp [coefficient, prime]
  have abel := sum_mul_eq_sub_sub_integral_mul coefficient (f := weight)
    cutoffPositive.le ordered (fun x _ => (derivative x).differentiableAt) integrable
  simp only [prefixSum] at abel
  rw [show weight radius = 0 by unfold weight; rw [div_self radiusPositive.ne', sub_self],
    zero_mul, zero_sub,
    show deriv weight = (fun _ => -(1 / radius)) from funext fun x => (derivative x).deriv,
    ← intervalIntegral.integral_of_le ordered, intervalIntegral.integral_const_mul] at abel
  rw [weighted, abel]
  have harmonicContinuous := centralOrdinaryHarmonicPrefix_monotone.intervalIntegrable (μ := volume)
    (a := cutoff) (b := radius)
  have split :
      (∫ x in cutoff..radius, reciprocalPrimeMass cutoff x) =
        (∫ x in cutoff..radius, centralHarmonicPrefix x) - (radius - cutoff) * centralHarmonicPrefix cutoff := by
    calc
      _ = ∫ x in cutoff..radius, (centralHarmonicPrefix x - centralHarmonicPrefix cutoff) := by
        apply intervalIntegral.integral_congr
        intro x member
        rw [uIcc_of_le ordered] at member
        linarith only [centralHarmonicPrefix_add_mass member.1]
      _ = _ := by rw [intervalIntegral.integral_sub harmonicContinuous intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
  rw [split]
  unfold weight
  field_simp [radiusPositive.ne']
  <;> ring

/-- Integrating the true reciprocal-prime window counts the
physical Selberg subtraction at every omitted prime. -/
theorem centralOrdinary_cutoffRamp_le {cutoff radius fee : ℝ}
    (cutoffLarge : 1 < cutoff) (ordered : cutoff ≤ radius)
    (harmonic : ∀ x ∈ Set.Icc cutoff radius,
      reciprocalPrimeMass cutoff x ≤ log (log x) - log (log cutoff) + fee) :
    (∑ p ∈ (Finset.Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime, (1 / (p : ℝ) - 1 / radius)) ≤
      (log radius - log cutoff - 1 + cutoff / radius) / log cutoff + fee * (1 - cutoff / radius) := by
  have cutoffPositive : 0 < cutoff := zero_lt_one.trans cutoffLarge
  have radiusPositive := cutoffPositive.trans_le ordered
  have logPositive := log_pos cutoffLarge
  let cap (x : ℝ) := (log x - log cutoff) / log cutoff + fee
  have massMonotone : Monotone (reciprocalPrimeMass cutoff) := by
    intro left right order
    unfold reciprocalPrimeMass
    apply sum_le_sum_of_subset_of_nonneg
    · intro p member
      obtain ⟨inside, prime⟩ := mem_filter.mp member
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp inside).1,
        (mem_Ioc.mp inside).2.trans (Nat.floor_mono order)⟩, prime⟩
    · intro p _ _
      positivity
  have differenceContinuous : IntervalIntegrable (reciprocalPrimeMass cutoff) volume cutoff radius :=
    massMonotone.intervalIntegrable
  have capContinuous : ContinuousOn cap (Set.Icc cutoff radius) := by
    unfold cap
    have c := continuousOn_log.mono
      (show Set.Icc cutoff radius ⊆ ({0}ᶜ : Set ℝ) from fun x member =>
        (cutoffPositive.trans_le member.1).ne')
    exact ((c.sub continuousOn_const).div_const _).add continuousOn_const
  have upper (x : ℝ) (member : x ∈ Set.Icc cutoff radius) : reciprocalPrimeMass cutoff x ≤ cap x := by
    have logX := logPositive.trans_le (log_le_log cutoffPositive member.1)
    have comparison := log_le_sub_one_of_pos (div_pos logX logPositive)
    rw [log_div logX.ne' logPositive.ne'] at comparison
    unfold cap
    rw [sub_div, div_self logPositive.ne']
    linarith only [harmonic x member, comparison]
  have compared := intervalIntegral.integral_mono_on ordered differenceContinuous
    (capContinuous.intervalIntegrable_of_Icc ordered (μ := volume)) upper
  let primitive (x : ℝ) := (x * log x - x - x * log cutoff) / log cutoff + fee * x
  have derivative (x : ℝ) (member : x ∈ uIcc cutoff radius) : HasDerivAt primitive (cap x) x := by
    rw [uIcc_of_le ordered] at member
    have positive := cutoffPositive.trans_le member.1
    have identity := hasDerivAt_id' x
    have logarithm := Real.hasDerivAt_log positive.ne'
    have deriv := ((((identity.mul logarithm).sub identity).sub (identity.mul_const (log cutoff))).div_const
      (log cutoff)).add (identity.const_mul fee)
    convert deriv using 1
    unfold cap
    field_simp [positive.ne', logPositive.ne']
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative
    (capContinuous.intervalIntegrable_of_Icc ordered (μ := volume))] at compared
  rw [centralOrdinary_cutoffRamp_identity cutoffPositive ordered]
  refine (div_le_div_of_nonneg_right compared radiusPositive.le).trans_eq ?_
  unfold primitive
  field_simp [radiusPositive.ne', logPositive.ne']
  <;> ring

#print axioms centralOrdinary_cutoffRamp_le

end
end UnifiedSievePilot
