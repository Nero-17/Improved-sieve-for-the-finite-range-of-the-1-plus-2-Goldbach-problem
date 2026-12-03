import ChenSections.LowerSwitchedProofFourierPieces
import ChenSections.LowerSwitchedProofEnvelopeIntegrals

namespace ChenSections.LowerSwitchedProofFourierMass
open LowerSwitchedProof LowerSwitchedProofFourier LowerSwitchedProofFourierShape
open LowerSwitchedProofFourierPieces LowerSwitchedProofLongNumerics LowerSwitchedProofEnvelopeIntegrals
open MeasureTheory Set Complex
open scoped Interval
noncomputable section

private theorem ramp_areas (a b : ℝ) :
    (∫ t in a..b, t-a) = (b-a)^2/2 ∧ (∫ t in a..b, b-t) = (b-a)^2/2 := by
  constructor
  · have hd (t : ℝ) (_ : t ∈ Set.uIcc a b) : HasDerivAt (fun u : ℝ => (u-a)^2/2) (t-a) t := by
      convert (((hasDerivAt_id t).sub_const a).pow 2).div_const 2 using 1 <;> first | rfl | simp | ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable a b)]
    ring
  · have hd (t : ℝ) (_ : t ∈ Set.uIcc a b) : HasDerivAt (fun u : ℝ => -(b-u)^2/2) (b-t) t := by
      convert ((((hasDerivAt_id t).const_sub b).pow 2).neg.div_const 2) using 1 <;> first | rfl | simp | ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable a b)]
    ring

theorem transform_mass {l : ℝ} (hB : 243/16 ≤ plateauEnd l) (w : ℝ) :
    ‖transform l w‖ ≤ massCap l := by
  let a : ℝ := 15.0875
  let A : ℝ := 243/16
  let B := plateauEnd l
  have ha : 0 < a := by norm_num [a]
  have haA : a ≤ A := by norm_num [a,A]
  have hA : 0 < A := ha.trans_le haA
  have hB' : 0 < B := hA.trans_le hB
  have hAB : A ≤ B := hB
  have hbB : B ≤ B+1 := by linarith
  have hc := weight_continuous l
  have he : transform l w = ∫ t in a..(B+1), (weight l t:ℂ)*phase w t := by
    rw [intervalIntegral.integral_of_le (haA.trans (hAB.trans hbB))]
    unfold transform
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    change ¬ (a < t ∧ t ≤ B+1) at ht
    rcases not_and_or.mp ht with h | h
    · simp [weight,below (le_of_not_gt h)]
    · simp [weight,above (le_of_not_ge h)]
  rw [he]
  have hmag := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=fun t : ℝ => (weight l t:ℂ)*phase w t)
    (g:=weight l) (haA.trans (hAB.trans hbB)) (Filter.Eventually.of_forall fun t ht => by
      have hw : 0 ≤ weight l t := div_nonneg (le_max_left _ _) (ha.trans ht.1).le
      rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw])
    (hc.intervalIntegrable a (B+1))
  refine hmag.trans ?_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a B) (hc.intervalIntegrable B (B+1)),
    ←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a A) (hc.intervalIntegrable A B)]
  have hr (t) (ht : t ∈ Icc a A) : weight l t ≤ (10/a)*(t-a) := by
    have ht0 := ha.trans_le ht.1
    rw [rising hB ht]
    have he : (10:ℝ)-10*15.0875/t = (10*(t-a))/t := by dsimp [a]; field_simp [ht0.ne'] <;> ring
    rw [he]
    exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1)) ha ht.1).trans_eq (by ring)
  have hf (t) (ht : t ∈ Icc B (B+1)) : weight l t ≤ (1/B)*(B+1-t) := by
    have ht0 := hB'.trans_le ht.1
    rw [falling hB ht]
    have he : (plateauEnd l+1)/t-1 = (B+1-t)/t := by dsimp [B]; field_simp [ht0.ne'] <;> ring
    rw [he]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2) hB' ht.1).trans_eq (by ring)
  have hleft := intervalIntegral.integral_mono_on (μ:=volume) (f:=weight l) (g:=fun t : ℝ => (10/a)*(t-a)) haA
    (hc.intervalIntegrable a A) ((show Continuous (fun t : ℝ => (10/a)*(t-a)) by fun_prop).intervalIntegrable a A) hr
  have hright := intervalIntegral.integral_mono_on (μ:=volume) (f:=weight l) (g:=fun t : ℝ => (1/B)*(B+1-t)) hbB
    (hc.intervalIntegrable B (B+1)) ((show Continuous (fun t : ℝ => (1/B)*(B+1-t)) by fun_prop).intervalIntegrable B (B+1)) hf
  rw [intervalIntegral.integral_const_mul,(ramp_areas a A).1] at hleft
  rw [intervalIntegral.integral_const_mul,(ramp_areas B (B+1)).2] at hright
  have hmid : (∫ t in A..B, weight l t) = Real.log (B/A) :=
    (intervalIntegral.integral_congr (fun t ht => flat (Set.uIcc_of_le hAB ▸ ht))).trans (four_integrals hA hA hAB).1
  rw [hmid]
  have h := add_le_add (add_le_add hleft (le_refl (Real.log (B/A)))) hright
  refine h.trans_eq ?_
  dsimp [a,A,B,massCap]
  ring

theorem integral_weight {l : ℝ} (hB : 243/16 ≤ plateauEnd l) :
    (∫ t : ℝ, weight l t) ≤ massCap l := by
  have h := transform_mass hB 0
  simp only [transform,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,
    integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

end
end ChenSections.LowerSwitchedProofFourierMass
