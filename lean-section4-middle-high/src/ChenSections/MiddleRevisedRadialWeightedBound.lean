import ChenSections.MiddleRevisedRadialMass
import ChenSections.MiddleRevisedRadialMoments
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Real Set

namespace ChenSections.MiddleRevised

noncomputable section

private def baseRadialDensity (v : ℝ) : ℝ := exp (-2 * v) - exp (-3 * v)

private def quarticRadialFactor (L v : ℝ) : ℝ :=
  1 - (exp (-v) + exp (-2 * v) / 2 + exp (-3 * v) / 3 + exp (-4 * v) / 4) / L

private theorem quarticRadialDensity_eq_mul (L v : ℝ) :
    quarticRadialDensity L v = baseRadialDensity v * quarticRadialFactor L v := rfl

private theorem baseRadialDensity_nonneg {v : ℝ} (vNonneg : 0 ≤ v) :
    0 ≤ baseRadialDensity v :=
  sub_nonneg.mpr (exp_le_exp.mpr (by linarith))

private theorem baseRadialDensity_integrable : IntegrableOn baseRadialDensity (Ioi (0 : ℝ)) :=
  (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).sub
    (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0)

private theorem baseRadialDensity_mass : (∫ v in Ioi (0 : ℝ), baseRadialDensity v) = 1 / 6 := by
  unfold baseRadialDensity
  rw [integral_sub (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0)
      (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0),
    integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0),
    integral_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0)]
  norm_num

private theorem baseRadialDensity_truncated_integrable {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) :
    IntegrableOn (fun v => baseRadialDensity v * min v cutoff) (Ioi (0 : ℝ)) := by
  simp only [baseRadialDensity, sub_mul]
  exact (exponential_truncated_integrable (by norm_num : (0 : ℝ) < 2) cutoffNonneg).sub
    (exponential_truncated_integrable (by norm_num : (0 : ℝ) < 3) cutoffNonneg)

private theorem quarticRadialFactor_nonneg {L v : ℝ} (lengthLower : 25 / 12 ≤ L)
    (vNonneg : 0 ≤ v) : 0 ≤ quarticRadialFactor L v := by
  have expLeOne (rate : ℝ) (rateNonneg : 0 ≤ rate) : exp (-rate * v) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr rateNonneg) vNonneg)
  have first : exp (-v) ≤ 1 := by simpa only [neg_one_mul] using expLeOne 1 zero_le_one
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (show 0 < L by linarith)).2
  linarith only [lengthLower, first, expLeOne 2 (by norm_num), expLeOne 3 (by norm_num),
    expLeOne 4 (by norm_num)]

private theorem quarticRadialFactor_le_one {L v : ℝ} (lengthPos : 0 < L) :
    quarticRadialFactor L v ≤ 1 := sub_le_self _ (div_nonneg (by positivity) lengthPos.le)

private theorem quarticRadialFactor_monotone {L : ℝ} (lengthPos : 0 < L) :
    Monotone (quarticRadialFactor L) := by
  intro u v ordered
  unfold quarticRadialFactor
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ lengthPos.le
  have expOrder (rate : ℝ) (rateNonneg : 0 ≤ rate) : exp (-rate * v) ≤ exp (-rate * u) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left ordered (neg_nonpos.mpr rateNonneg))
  have first : exp (-v) ≤ exp (-u) := by simpa only [neg_one_mul] using expOrder 1 zero_le_one
  linarith only [first, expOrder 2 (by norm_num), expOrder 3 (by norm_num), expOrder 4 (by norm_num)]

theorem quarticRadialDensity_nonneg {L v : ℝ} (lengthLower : 25 / 12 ≤ L) (vNonneg : 0 ≤ v) :
    0 ≤ quarticRadialDensity L v := by
  rw [quarticRadialDensity_eq_mul]
  exact mul_nonneg (baseRadialDensity_nonneg vNonneg) (quarticRadialFactor_nonneg lengthLower vNonneg)

private theorem quarticRadialDensity_le_base {L v : ℝ} (lengthPos : 0 < L) (vNonneg : 0 ≤ v) :
    quarticRadialDensity L v ≤ baseRadialDensity v := by
  rw [quarticRadialDensity_eq_mul]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (quarticRadialFactor_le_one (v := v) lengthPos) (baseRadialDensity_nonneg vNonneg)

theorem quarticRadialDensity_integrable {L : ℝ} (lengthLower : 25 / 12 ≤ L) :
    IntegrableOn (quarticRadialDensity L) (Ioi (0 : ℝ)) := by
  have densityContinuous : Continuous (quarticRadialDensity L) := by
    unfold quarticRadialDensity
    fun_prop
  refine baseRadialDensity_integrable.mono' densityContinuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (quarticRadialDensity_nonneg lengthLower hv.le)]
  exact quarticRadialDensity_le_base (by linarith) hv.le

theorem quarticRadialDensity_truncated_integrable {L cutoff : ℝ}
    (lengthLower : 25 / 12 ≤ L) (cutoffNonneg : 0 ≤ cutoff) :
    IntegrableOn (fun v => quarticRadialDensity L v * min v cutoff) (Ioi (0 : ℝ)) := by
  have densityContinuous : Continuous (quarticRadialDensity L) := by
    unfold quarticRadialDensity
    fun_prop
  have productContinuous : Continuous (fun v => quarticRadialDensity L v * min v cutoff) := by fun_prop
  refine (baseRadialDensity_truncated_integrable cutoffNonneg).mono' productContinuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
  have clipNonneg := le_min hv.le cutoffNonneg
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (quarticRadialDensity_nonneg lengthLower hv.le) clipNonneg)]
  exact mul_le_mul_of_nonneg_right (quarticRadialDensity_le_base (by linarith) hv.le) clipNonneg

/-- The normalized quartic first moment is bounded below by the mass times the base first moment. -/
theorem quarticRadialDensity_truncated_lower {L cutoff : ℝ}
    (lengthLower : 25 / 12 ≤ L) (cutoffNonneg : 0 ≤ cutoff) :
    (1 - 79 / (105 * L)) * (5 / 6 - 3 * exp (-2 * cutoff) / 2 + 2 * exp (-3 * cutoff) / 3) ≤
      6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity L v * min v cutoff) := by
  let mean := 6 * (∫ v in Ioi (0 : ℝ), baseRadialDensity v * min v cutoff)
  have meanValue : mean = 5 / 6 - 3 * exp (-2 * cutoff) / 2 + 2 * exp (-3 * cutoff) / 3 :=
    radial_base_truncated cutoff cutoffNonneg
  have meanLeCutoff : mean ≤ cutoff := by
    have comparison := setIntegral_mono_on (baseRadialDensity_truncated_integrable cutoffNonneg)
      (baseRadialDensity_integrable.const_mul cutoff) measurableSet_Ioi (fun v hv => by
        calc
          _ ≤ baseRadialDensity v * cutoff :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (baseRadialDensity_nonneg hv.le)
          _ = _ := mul_comm _ _)
    rw [integral_const_mul, baseRadialDensity_mass] at comparison
    dsimp [mean]
    linarith only [comparison]
  have centeredNonneg : 0 ≤ ∫ v in Ioi (0 : ℝ),
      (quarticRadialDensity L v * min v cutoff - mean * quarticRadialDensity L v) -
      quarticRadialFactor L mean * (baseRadialDensity v * min v cutoff - mean * baseRadialDensity v) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
    have monotone := quarticRadialFactor_monotone (show 0 < L by linarith)
    have comparison : 0 ≤ (quarticRadialFactor L v - quarticRadialFactor L mean) * (min v cutoff - mean) := by
      rcases le_total v mean with below | above
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (monotone below))
          (sub_nonpos.mpr ((min_le_left _ _).trans below))
      · exact mul_nonneg (sub_nonneg.mpr (monotone above)) (sub_nonneg.mpr (le_min above meanLeCutoff))
    calc
      _ ≤ baseRadialDensity v * ((quarticRadialFactor L v - quarticRadialFactor L mean) *
          (min v cutoff - mean)) := mul_nonneg (baseRadialDensity_nonneg hv.le) comparison
      _ = _ := by rw [quarticRadialDensity_eq_mul]; ring
  have quarticIntegral := quarticRadialDensity_integrable lengthLower
  have quarticTruncated := quarticRadialDensity_truncated_integrable lengthLower cutoffNonneg
  have baseTruncated := baseRadialDensity_truncated_integrable cutoffNonneg
  change 0 ≤ ∫ v in Ioi (0 : ℝ),
    ((fun x => quarticRadialDensity L x * min x cutoff) - fun x => mean * quarticRadialDensity L x) v -
      quarticRadialFactor L mean *
        ((fun x => baseRadialDensity x * min x cutoff) - fun x => mean * baseRadialDensity x) v at centeredNonneg
  rw [integral_sub (quarticTruncated.sub (quarticIntegral.const_mul mean))
    ((baseTruncated.sub (baseRadialDensity_integrable.const_mul mean)).const_mul _)] at centeredNonneg
  simp only [Pi.sub_apply] at centeredNonneg
  rw [integral_sub quarticTruncated (quarticIntegral.const_mul mean), integral_const_mul mean,
    integral_const_mul (quarticRadialFactor L mean),
    integral_sub baseTruncated (baseRadialDensity_integrable.const_mul mean), integral_const_mul mean,
    baseRadialDensity_mass] at centeredNonneg
  have cancel : (∫ v in Ioi (0 : ℝ), baseRadialDensity v * min v cutoff) - mean * (1 / 6) = 0 := by
    dsimp [mean]
    ring
  rw [cancel, mul_zero, sub_zero] at centeredNonneg
  rw [← quarticRadialDensity_mass L, ← meanValue]
  linarith only [centeredNonneg]

private theorem exp_neg_upperSwitch_cutoff_le {L : ℝ} (lengthLower : 90 ≤ L) :
    exp (-2 * (L * 0.04)) ≤ 1 / 800 := by
  have expOne : (8 / 3 : ℝ) ≤ exp 1 := by
    have series := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at series
    linarith only [series]
  have expSeven : (800 : ℝ) ≤ exp 7 := by
    calc
      _ ≤ (8 / 3 : ℝ) ^ 7 := by norm_num
      _ ≤ (exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) expOne 7
      _ = _ := by rw [← exp_nat_mul]; norm_num
  have expCutoff := expSeven.trans (exp_le_exp.mpr (show (7 : ℝ) ≤ 2 * (L * 0.04) by linarith))
  rw [neg_mul, exp_neg]
  simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 800) expCutoff

private theorem upperSwitch_quartic_mass_lower {L : ℝ} (lengthLower : 90 ≤ L) :
    0.991 ≤ 1 - 79 / (105 * L) := by
  have fractionBound : (79 : ℝ) / (105 * L) ≤ 79 / (105 * 90) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left lengthLower (by norm_num))
  linarith only [fractionBound]

theorem upperSwitch_quartic_truncated_lower {L : ℝ} (lengthLower : 90 ≤ L) :
    0.823521 ≤ 6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity L v * min v (L * 0.04)) := by
  have massLower := upperSwitch_quartic_mass_lower lengthLower
  have momentLower : (0.831 : ℝ) ≤ 5 / 6 - 3 * exp (-2 * (L * 0.04)) / 2 +
      2 * exp (-3 * (L * 0.04)) / 3 := by
    linarith only [exp_neg_upperSwitch_cutoff_le lengthLower, (exp_pos (-3 * (L * 0.04))).le]
  calc
    _ = (0.991 : ℝ) * 0.831 := by norm_num
    _ ≤ _ := mul_le_mul massLower momentLower (by norm_num) (by linarith only [massLower])
    _ ≤ _ := quarticRadialDensity_truncated_lower (by linarith) (by linarith)

private theorem min_div_cutoff {L : ℝ} (lengthPos : 0 < L) (v cutoff : ℝ) :
    min (v / L) cutoff = min v (L * cutoff) / L := by
  rcases le_total v (L * cutoff) with below | above
  · have clipped : v / L ≤ cutoff := (div_le_iff₀ lengthPos).2 (by simpa only [mul_comm L] using below)
    rw [min_eq_left clipped, min_eq_left below]
  · have clipped : cutoff ≤ v / L := (le_div_iff₀ lengthPos).2 (by simpa only [mul_comm L] using above)
    rw [min_eq_right clipped, min_eq_right above]
    field_simp [lengthPos.ne']

/-- The linear upper-switch chord integrates to the explicit continuous upper bound. -/
theorem upperSwitch_radial_integral_le {B : ℝ → ℝ} {b₀ A L : ℝ}
    (lengthLower : 90 ≤ L) (baselineUpper : b₀ ≤ 0.276287) (decayLower : 1.403303 ≤ A)
    (pointwise : ∀ v ∈ Ioi (0 : ℝ), B (1 - v / L) ≤ b₀ - A * min (v / L) 0.04)
    (weightedIntegrable : IntegrableOn (fun v => quarticRadialDensity L v * B (1 - v / L)) (Ioi (0 : ℝ))) :
    6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity L v * B (1 - v / L)) ≤ 0.276287 - 1.36325 / L := by
  have lengthPos : 0 < L := by linarith
  have lengthQuartic : 25 / 12 ≤ L := by linarith
  have quarticIntegral := (quarticRadialDensity_integrable lengthQuartic).const_mul b₀
  have quarticTruncated := (quarticRadialDensity_truncated_integrable lengthQuartic
    (show 0 ≤ L * 0.04 by positivity)).const_mul (A / L)
  have comparison := setIntegral_mono_on weightedIntegrable (quarticIntegral.sub quarticTruncated)
    measurableSet_Ioi (fun v hv => by
      calc
        _ ≤ quarticRadialDensity L v * (b₀ - A * min (v / L) 0.04) :=
          mul_le_mul_of_nonneg_left (pointwise v hv) (quarticRadialDensity_nonneg lengthQuartic hv.le)
        _ = _ := by
          rw [min_div_cutoff lengthPos]
          simp only [Pi.sub_apply]
          ring)
  simp only [Pi.sub_apply] at comparison
  rw [integral_sub quarticIntegral quarticTruncated, integral_const_mul, integral_const_mul] at comparison
  have firstBound := mul_le_mul_of_nonneg_left comparison (by norm_num : (0 : ℝ) ≤ 6)
  have baselineBound := mul_le_mul_of_nonneg_right baselineUpper
    ((by norm_num : (0 : ℝ) ≤ 0.991).trans (upperSwitch_quartic_mass_lower lengthLower))
  have momentBound := mul_le_mul decayLower (upperSwitch_quartic_truncated_lower lengthLower)
    (by norm_num : (0 : ℝ) ≤ 0.823521) (show 0 ≤ A by linarith)
  have linearBound : (1.403303 : ℝ) * 0.823521 / L ≤
      (A / L) * (6 * ∫ v in Ioi (0 : ℝ), quarticRadialDensity L v * min v (L * 0.04)) := by
    simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right momentBound lengthPos.le
  calc
    _ ≤ b₀ * (1 - 79 / (105 * L)) -
        (A / L) * (6 * ∫ v in Ioi (0 : ℝ), quarticRadialDensity L v * min v (L * 0.04)) := by
      rw [← quarticRadialDensity_mass L]
      linarith only [firstBound]
    _ ≤ 0.276287 * (1 - 79 / (105 * L)) - 1.403303 * 0.823521 / L :=
      sub_le_sub baselineBound linearBound
    _ = 0.276287 - (0.276287 * (79 / 105) + 1.403303 * 0.823521) / L := by
      field_simp [lengthPos.ne']
      ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) lengthPos.le) _

#print axioms quarticRadialDensity_truncated_lower
#print axioms upperSwitch_quartic_truncated_lower
#print axioms upperSwitch_radial_integral_le

end

end ChenSections.MiddleRevised
