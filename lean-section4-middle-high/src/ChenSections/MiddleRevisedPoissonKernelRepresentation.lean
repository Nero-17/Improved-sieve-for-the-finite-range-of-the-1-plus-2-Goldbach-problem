import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace ChenSections.MiddleRevised

noncomputable section

/-- The normalized Poisson density on the real line at a positive width. -/
def normalizedPoissonDensity (width y : ℝ) : ℝ := width / (π * (y ^ 2 + width ^ 2))

private def poissonReciprocal (width y : ℝ) : ℝ := (y ^ 2 + width ^ 2)⁻¹

private theorem poisson_quadratic_pos {width : ℝ} (widthPos : 0 < width) (y : ℝ) :
    0 < y ^ 2 + width ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos widthPos)

theorem normalizedPoissonDensity_eq_cauchy {width : ℝ} (widthPos : 0 < width) (y : ℝ) :
    normalizedPoissonDensity width y = ProbabilityTheory.cauchyPDFReal 0 ⟨width, widthPos.le⟩ y := by
  change width / (π * (y ^ 2 + width ^ 2)) = π⁻¹ * width * ((y - 0) ^ 2 + width ^ 2)⁻¹
  simp only [sub_zero, div_eq_mul_inv, mul_inv_rev]
  ring

theorem normalizedPoissonDensity_integral {width : ℝ} (widthPos : 0 < width) :
    ∫ y : ℝ, normalizedPoissonDensity width y = 1 := by
  have scaleNonzero : (⟨width, widthPos.le⟩ : ℝ≥0) ≠ 0 := by
    intro equal
    exact widthPos.ne' (congrArg (fun r : ℝ≥0 => (r : ℝ)) equal)
  simp_rw [normalizedPoissonDensity_eq_cauchy widthPos]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 scaleNonzero

theorem normalizedPoissonDensity_integrable {width : ℝ} (widthPos : 0 < width) :
    Integrable (normalizedPoissonDensity width) := by
  apply Integrable.of_integral_ne_zero
  rw [normalizedPoissonDensity_integral widthPos]
  exact one_ne_zero

private theorem poissonReciprocal_integral {width : ℝ} (widthPos : 0 < width) :
    ∫ y : ℝ, poissonReciprocal width y = π / width := by
  have factored (y : ℝ) : poissonReciprocal width y = (π / width) * normalizedPoissonDensity width y := by
    unfold poissonReciprocal normalizedPoissonDensity
    field_simp [widthPos.ne', pi_ne_zero, (poisson_quadratic_pos widthPos y).ne']
  simp_rw [factored, integral_const_mul, normalizedPoissonDensity_integral widthPos, mul_one]

private theorem poissonReciprocal_integrable {width : ℝ} (widthPos : 0 < width) :
    Integrable (poissonReciprocal width) := by
  apply Integrable.of_integral_ne_zero
  rw [poissonReciprocal_integral widthPos]
  exact (div_pos pi_pos widthPos).ne'

private theorem poissonReciprocal_pair_integrable {a b : ℝ} (aPos : 0 < a) (bPos : 0 < b) (x : ℝ) :
    Integrable (fun u => poissonReciprocal a u * poissonReciprocal b (x - u)) := by
  have reciprocalContinuous (width : ℝ) (widthPos : 0 < width) : Continuous (poissonReciprocal width) := by
    unfold poissonReciprocal
    exact (by fun_prop : Continuous (fun y : ℝ => y ^ 2 + width ^ 2)).inv₀
      (fun y => (poisson_quadratic_pos widthPos y).ne')
  have shiftedContinuous : Continuous (fun u : ℝ => x - u) := by fun_prop
  have productContinuous := (reciprocalContinuous a aPos).mul ((reciprocalContinuous b bPos).comp shiftedContinuous)
  refine ((poissonReciprocal_integrable aPos).const_mul (b ^ 2)⁻¹).mono'
    productContinuous.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have aNonneg : 0 ≤ poissonReciprocal a u := inv_nonneg.mpr (poisson_quadratic_pos aPos u).le
  have bNonneg : 0 ≤ poissonReciprocal b (x - u) := inv_nonneg.mpr (poisson_quadratic_pos bPos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg aNonneg bNonneg)]
  calc
    _ ≤ poissonReciprocal a u * (b ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos bPos) (le_add_of_nonneg_left (sq_nonneg _))) aNonneg
    _ = _ := mul_comm _ _

private theorem poisson_ratio_tendsto_one {l : Filter ℝ} {a b x : ℝ} (bPos : 0 < b)
    (invLimit : Tendsto (fun u : ℝ => u⁻¹) l (𝓝 0)) (eventualNonzero : ∀ᶠ u in l, u ≠ 0) :
    Tendsto (fun u => (u ^ 2 + a ^ 2) / ((x - u) ^ 2 + b ^ 2)) l (𝓝 1) := by
  have numerator : Tendsto (fun u : ℝ => 1 + (a * u⁻¹) ^ 2) l (𝓝 1) := by
    simpa using ((invLimit.const_mul a).pow 2).const_add 1
  have denominator : Tendsto (fun u : ℝ => (x * u⁻¹ - 1) ^ 2 + (b * u⁻¹) ^ 2) l (𝓝 1) := by
    simpa using (((invLimit.const_mul x).sub_const 1).pow 2).add ((invLimit.const_mul b).pow 2)
  have ratio : Tendsto (fun u : ℝ => (1 + (a * u⁻¹) ^ 2) /
      ((x * u⁻¹ - 1) ^ 2 + (b * u⁻¹) ^ 2)) l (𝓝 1) := by
    have limit := numerator.div denominator one_ne_zero
    rw [div_one] at limit
    exact limit.congr' (Eventually.of_forall fun _ => rfl)
  refine ratio.congr' (eventualNonzero.mono fun u hu => ?_)
  have denominatorPos : 0 < (x * u⁻¹ - 1) ^ 2 + (b * u⁻¹) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero bPos.ne' (inv_ne_zero hu)))
  dsimp only
  field_simp [hu, denominatorPos.ne', (poisson_quadratic_pos bPos (x - u)).ne']

private theorem poisson_log_primitive_tendsto_zero {l : Filter ℝ} {a b x : ℝ}
    (aPos : 0 < a) (bPos : 0 < b)
    (invLimit : Tendsto (fun u : ℝ => u⁻¹) l (𝓝 0)) (eventualNonzero : ∀ᶠ u in l, u ≠ 0) :
    Tendsto (fun u => x * (log (u ^ 2 + a ^ 2) - log ((x - u) ^ 2 + b ^ 2))) l (𝓝 0) := by
  have ratio := poisson_ratio_tendsto_one (a := a) (x := x) bPos invLimit eventualNonzero
  have logLimit := (continuousAt_log one_ne_zero).tendsto.comp ratio
  have times := logLimit.const_mul x
  simpa only [Function.comp_def, log_one, mul_zero, Real.log_div
    (poisson_quadratic_pos aPos _).ne' (poisson_quadratic_pos bPos _).ne'] using times

private theorem poisson_log_primitive_hasDerivAt {a b : ℝ} (aPos : 0 < a) (bPos : 0 < b) (x u : ℝ) :
    HasDerivAt (fun v => x * (log (v ^ 2 + a ^ 2) - log ((x - v) ^ 2 + b ^ 2)))
      (2 * x * (u * poissonReciprocal a u + (x - u) * poissonReciprocal b (x - u))) u := by
  have left := (((hasDerivAt_id' u).pow 2).add_const (a ^ 2)).log (poisson_quadratic_pos aPos u).ne'
  have right := ((((hasDerivAt_id' u).const_sub x).pow 2).add_const (b ^ 2)).log
    (poisson_quadratic_pos bPos (x - u)).ne'
  convert (left.fun_sub right).const_mul x using 1
  norm_num [poissonReciprocal, div_eq_mul_inv]
  ring

private theorem poisson_odd_integral_eq_zero {a b x : ℝ} (aPos : 0 < a) (bPos : 0 < b)
    (integrable : Integrable (fun u =>
      2 * x * (u * poissonReciprocal a u + (x - u) * poissonReciprocal b (x - u)))) :
    (∫ u : ℝ, 2 * x * (u * poissonReciprocal a u + (x - u) * poissonReciprocal b (x - u))) = 0 := by
  have bottom : ∀ᶠ u : ℝ in atBot, u ≠ 0 := (eventually_lt_atBot (0 : ℝ)).mono fun _ hu => hu.ne
  have top : ∀ᶠ u : ℝ in atTop, u ≠ 0 := (eventually_gt_atTop (0 : ℝ)).mono fun _ hu => hu.ne'
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto (poisson_log_primitive_hasDerivAt aPos bPos x)
    integrable (poisson_log_primitive_tendsto_zero aPos bPos tendsto_inv_atBot_zero bottom)
    (poisson_log_primitive_tendsto_zero aPos bPos tendsto_inv_atTop_zero top)

private theorem poisson_square_primitive_tendsto_zero {l : Filter ℝ} {a : ℝ} (aPos : 0 < a)
    (invLimit : Tendsto (fun u : ℝ => u⁻¹) l (𝓝 0)) (eventualNonzero : ∀ᶠ u in l, u ≠ 0) :
    Tendsto (fun u => u / (u ^ 2 + a ^ 2)) l (𝓝 0) := by
  have denominator : Tendsto (fun u : ℝ => 1 + (a * u⁻¹) ^ 2) l (𝓝 1) := by
    simpa using ((invLimit.const_mul a).pow 2).const_add 1
  have ratio : Tendsto (fun u : ℝ => u⁻¹ / (1 + (a * u⁻¹) ^ 2)) l (𝓝 0) := by
    have limit := invLimit.div denominator one_ne_zero
    rw [zero_div] at limit
    exact limit.congr' (Eventually.of_forall fun _ => rfl)
  refine ratio.congr' (eventualNonzero.mono fun u hu => ?_)
  dsimp only
  field_simp [hu, (poisson_quadratic_pos aPos u).ne', (by positivity : 0 < 1 + (a * u⁻¹) ^ 2).ne']

private theorem poissonReciprocal_square_integral {a : ℝ} (aPos : 0 < a) :
    (∫ u : ℝ, poissonReciprocal a u * poissonReciprocal a u) = π / (2 * a ^ 3) := by
  have integrable : Integrable (fun u => poissonReciprocal a u * poissonReciprocal a u) := by
    simpa only [zero_sub, poissonReciprocal, neg_sq] using poissonReciprocal_pair_integrable aPos aPos 0
  have derivativeIntegrable : Integrable (fun u =>
      2 * a ^ 2 * (poissonReciprocal a u * poissonReciprocal a u) - poissonReciprocal a u) :=
    ((integrable.const_mul (2 * a ^ 2)).sub (poissonReciprocal_integrable aPos)).congr
      (Eventually.of_forall fun _ => rfl)
  have derivative (u : ℝ) : HasDerivAt (fun v : ℝ => v / (v ^ 2 + a ^ 2))
      (2 * a ^ 2 * (poissonReciprocal a u * poissonReciprocal a u) - poissonReciprocal a u) u := by
    convert (hasDerivAt_id' u).div (((hasDerivAt_id' u).pow 2).add_const (a ^ 2))
      (poisson_quadratic_pos aPos u).ne' using 1
    norm_num [poissonReciprocal]
    field_simp [(poisson_quadratic_pos aPos u).ne']
    ring
  have bottom : ∀ᶠ u : ℝ in atBot, u ≠ 0 := (eventually_lt_atBot (0 : ℝ)).mono fun _ hu => hu.ne
  have top : ∀ᶠ u : ℝ in atTop, u ≠ 0 := (eventually_gt_atTop (0 : ℝ)).mono fun _ hu => hu.ne'
  have zero := integral_of_hasDerivAt_of_tendsto derivative derivativeIntegrable
    (poisson_square_primitive_tendsto_zero aPos tendsto_inv_atBot_zero bottom)
    (poisson_square_primitive_tendsto_zero aPos tendsto_inv_atTop_zero top)
  rw [integral_sub (integrable.const_mul _) (poissonReciprocal_integrable aPos),
    integral_const_mul, poissonReciprocal_integral aPos, sub_zero] at zero
  apply (eq_div_iff (by positivity : (2 * a ^ 3) ≠ 0)).2
  have weighted := congrArg (fun r : ℝ => a * r) (sub_eq_zero.mp zero)
  have cancel : a * (π / a) = π := by field_simp [aPos.ne']
  rw [cancel] at weighted
  linarith only [weighted]

private theorem poissonReciprocal_pair_integral {a b : ℝ} (aPos : 0 < a) (bPos : 0 < b) (x : ℝ) :
    (∫ u : ℝ, poissonReciprocal a u * poissonReciprocal b (x - u)) =
      π * (a + b) / (a * b * (x ^ 2 + (a + b) ^ 2)) := by
  by_cases degenerate : x = 0 ∧ a = b
  · obtain ⟨rfl, rfl⟩ := degenerate
    simp only [zero_sub, poissonReciprocal, neg_sq]
    change (∫ u : ℝ, poissonReciprocal a u * poissonReciprocal a u) = _
    rw [poissonReciprocal_square_integral aPos]
    field_simp [aPos.ne']
    ring
  let Δ := (x ^ 2 + (a + b) ^ 2) * (x ^ 2 + (a - b) ^ 2)
  let left := x ^ 2 + b ^ 2 - a ^ 2
  let right := x ^ 2 + a ^ 2 - b ^ 2
  have sumPos : 0 < x ^ 2 + (a + b) ^ 2 := poisson_quadratic_pos (add_pos aPos bPos) x
  have diffPos : 0 < x ^ 2 + (a - b) ^ 2 := by
    by_cases xZero : x = 0
    · rw [xZero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun eq => degenerate ⟨xZero, eq⟩)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero xZero) (sq_nonneg _)
  have deltaNonzero : Δ ≠ 0 := (mul_pos sumPos diffPos).ne'
  have decomposition (u : ℝ) :
      Δ * (poissonReciprocal a u * poissonReciprocal b (x - u)) =
        left * poissonReciprocal a u + right * poissonReciprocal b (x - u) +
          2 * x * (u * poissonReciprocal a u + (x - u) * poissonReciprocal b (x - u)) := by
    dsimp [Δ, left, right, poissonReciprocal]
    field_simp [(poisson_quadratic_pos aPos u).ne', (poisson_quadratic_pos bPos (x - u)).ne']
    ring
  have pair := poissonReciprocal_pair_integrable aPos bPos x
  have leftIntegral := (poissonReciprocal_integrable aPos).const_mul left
  have rightIntegral := ((poissonReciprocal_integrable bPos).comp_sub_left (g := x)).const_mul right
  have oddIntegral : Integrable (fun u =>
      2 * x * (u * poissonReciprocal a u + (x - u) * poissonReciprocal b (x - u))) := by
    refine ((pair.const_mul Δ).sub (leftIntegral.add rightIntegral)).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [decomposition u]
  have integrated : Δ * (∫ u : ℝ, poissonReciprocal a u * poissonReciprocal b (x - u)) =
      left * (π / a) + right * (π / b) := by
    calc
      _ = ∫ u : ℝ, Δ * (poissonReciprocal a u * poissonReciprocal b (x - u)) := by rw [integral_const_mul]
      _ = ∫ u : ℝ, ((fun v => left * poissonReciprocal a v) + (fun v => right * poissonReciprocal b (x - v))) u +
          2 * x * (u * poissonReciprocal a u + (x - u) * poissonReciprocal b (x - u)) :=
        integral_congr_ae (Eventually.of_forall decomposition)
      _ = _ := by
        rw [integral_add (leftIntegral.add rightIntegral) oddIntegral]
        simp only [Pi.add_apply]
        rw [integral_add leftIntegral rightIntegral, integral_const_mul left, integral_const_mul right,
          poissonReciprocal_integral aPos, integral_sub_left_eq_self (poissonReciprocal b) volume x,
          poissonReciprocal_integral bPos, poisson_odd_integral_eq_zero aPos bPos oddIntegral, add_zero]
  apply mul_left_cancel₀ deltaNonzero
  rw [integrated]
  dsimp [Δ, left, right]
  field_simp [aPos.ne', bPos.ne', sumPos.ne']
  ring

/-- Normalized Poisson densities on the real line convolve by adding their widths. -/
theorem normalizedPoissonDensity_convolution {a b : ℝ} (aPos : 0 < a) (bPos : 0 < b) (x : ℝ) :
    (∫ u : ℝ, normalizedPoissonDensity a u * normalizedPoissonDensity b (x - u)) =
      normalizedPoissonDensity (a + b) x := by
  have factored (width y : ℝ) : normalizedPoissonDensity width y = (width / π) * poissonReciprocal width y := by
    unfold normalizedPoissonDensity poissonReciprocal
    rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
    ring
  calc
    _ = ∫ u : ℝ, ((a / π) * (b / π)) * (poissonReciprocal a u * poissonReciprocal b (x - u)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun u => by simp only [factored]; ring
    _ = _ := by
      rw [integral_const_mul, poissonReciprocal_pair_integral aPos bPos, normalizedPoissonDensity]
      field_simp [aPos.ne', bPos.ne', pi_ne_zero, (poisson_quadratic_pos (add_pos aPos bPos) x).ne']

/-- The logarithmic rescaling of one Mellin denominator. -/
def poissonLogWidth (width y : ℝ) : ℝ := (1 / 2) * log (1 + y ^ 2 / width ^ 2)

/-- The continuous width weight in the Mellin majorant with measure `dy/(2π)`. -/
def poissonWidthWeight (d t w : ℝ) : ℝ := t * (w / d) ^ t / (2 * w ^ 2)

private theorem poissonWidthWeight_eq_power {d w : ℝ} (dPos : 0 < d) (wPos : 0 < w) (t : ℝ) :
    poissonWidthWeight d t w = (t / (2 * d ^ t)) * w ^ (t - 2) := by
  rw [poissonWidthWeight, Real.div_rpow wPos.le dPos.le, Real.rpow_sub wPos, Real.rpow_two]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem poissonWidthWeight_integrable {d t : ℝ} (dPos : 0 < d) (tLtOne : t < 1) :
    IntegrableOn (poissonWidthWeight d t) (Ioi d) := by
  have powerIntegrable : IntegrableOn (fun w => (t / (2 * d ^ t)) * w ^ (t - 2)) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : t - 2 < -1) dPos).const_mul _
  exact powerIntegrable.congr_fun
    (fun w hw => (poissonWidthWeight_eq_power dPos (dPos.trans hw) t).symm) measurableSet_Ioi

theorem poissonWidthWeight_integral {d t : ℝ} (dPos : 0 < d) (tLtOne : t < 1) :
    (∫ w in Ioi d, poissonWidthWeight d t w) = t / (2 * d * (1 - t)) := by
  calc
    _ = ∫ w in Ioi d, (t / (2 * d ^ t)) * w ^ (t - 2) :=
      setIntegral_congr_fun measurableSet_Ioi (fun w hw => poissonWidthWeight_eq_power dPos (dPos.trans hw) t)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : t - 2 < -1) dPos,
        show t - 2 + 1 = t - 1 by ring, Real.rpow_sub_one dPos.ne']
      field_simp [dPos.ne', (Real.rpow_pos_of_pos dPos t).ne', show t - 1 ≠ 0 by linarith,
        show 1 - t ≠ 0 by linarith]
      ring

/-- Sum of the atom at `d` and the continuous width mass. -/
theorem poissonWidthWeight_total_mass {d t : ℝ} (dPos : 0 < d) (tLtOne : t < 1) :
    1 / (2 * d) + (∫ w in Ioi d, poissonWidthWeight d t w) = 1 / (2 * d * (1 - t)) := by
  rw [poissonWidthWeight_integral dPos tLtOne]
  field_simp [dPos.ne', show 1 - t ≠ 0 by linarith]
  ring

/-- The logarithmic width moment of the continuous part of the Mellin majorant. -/
theorem poissonWidthWeight_log_integral {d t : ℝ} (dPos : 0 < d) (tLtOne : t < 1) :
    (∫ w in Ioi d, poissonWidthWeight d t w * log (w / d)) = t / (2 * d * (1 - t) ^ 2) := by
  let substitution (w : ℝ) := log (w / d)
  let integrand (u : ℝ) := (t / (2 * d)) * (u * exp (-(1 - t) * u))
  have image : substitution '' Ioi d = Ioi (0 : ℝ) := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact Real.log_pos ((lt_div_iff₀ dPos).2 (by simpa only [one_mul] using mem_Ioi.mp hw))
    · intro hu
      refine ⟨d * exp u, ?_, ?_⟩
      · have expLower : 1 < exp u := one_lt_exp_iff.mpr hu
        exact mem_Ioi.mpr (by simpa only [mul_one] using mul_lt_mul_of_pos_left expLower dPos)
      · unfold substitution
        rw [mul_comm d, mul_div_cancel_right₀ _ dPos.ne', log_exp]
  have strictMono : StrictMonoOn substitution (Ioi d) := by
    intro w hw v _ ordered
    exact Real.log_lt_log (div_pos (dPos.trans hw) dPos) (div_lt_div_of_pos_right ordered dPos)
  have derivative (w : ℝ) (hw : w ∈ Ioi d) : HasDerivWithinAt substitution w⁻¹ (Ioi d) w := by
    have wPos : 0 < w := dPos.trans hw
    have differentiated := ((hasDerivAt_id' w).div_const d).log (div_pos wPos dPos).ne'
    have value : (1 / d) / (w / d) = w⁻¹ := by field_simp [dPos.ne', wPos.ne']
    rw [value] at differentiated
    exact differentiated.hasDerivWithinAt
  have changeVariables := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi derivative
    strictMono.injOn integrand
  rw [image] at changeVariables
  have firstMoment : (∫ u in Ioi (0 : ℝ), u * exp (-(1 - t) * u)) = 1 / (1 - t) ^ 2 := by
    have value := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1 - t) (by norm_num)
      (sub_pos.mpr tLtOne)
    norm_num [Real.Gamma_add_one, neg_mul] at value
    simpa only [one_div, neg_mul] using value
  calc
    _ = ∫ w in Ioi d, |w⁻¹| • integrand (substitution w) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro w hw
      have wPos : 0 < w := dPos.trans hw
      have ratioPos := div_pos wPos dPos
      have exponent : exp (-(1 - t) * log (w / d)) = (w / d) ^ t / (w / d) := by
        rw [show -(1 - t) = t - 1 by ring, mul_comm (t - 1), ← Real.rpow_def_of_pos ratioPos,
          Real.rpow_sub_one ratioPos.ne']
      simp only [poissonWidthWeight, integrand, substitution, smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr wPos.le), exponent]
      field_simp [dPos.ne', wPos.ne']
    _ = ∫ u in Ioi (0 : ℝ), integrand u := changeVariables.symm
    _ = _ := by
      rw [show (∫ u in Ioi (0 : ℝ), integrand u) =
        (t / (2 * d)) * (∫ u in Ioi (0 : ℝ), u * exp (-(1 - t) * u)) by
          exact integral_const_mul _ _, firstMoment]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

theorem poissonWidthWeight_log_integrable {d t : ℝ} (dPos : 0 < d) (tLtOne : t < 1) :
    IntegrableOn (fun w => poissonWidthWeight d t w * log (w / d)) (Ioi d) := by
  by_cases tZero : t = 0
  · simp [tZero, poissonWidthWeight]
  · apply Integrable.of_integral_ne_zero
    rw [poissonWidthWeight_log_integral dPos tLtOne]
    exact div_ne_zero tZero (by positivity : 2 * d * (1 - t) ^ 2 ≠ 0)

private theorem poissonLogWidth_eq_log_sub {w : ℝ} (wPos : 0 < w) (y : ℝ) :
    poissonLogWidth w y = log (y ^ 2 + w ^ 2) / 2 - log w := by
  have ratio : 1 + y ^ 2 / w ^ 2 = (y ^ 2 + w ^ 2) / w ^ 2 := by
    field_simp [wPos.ne']
    ring
  rw [poissonLogWidth, ratio, Real.log_div (poisson_quadratic_pos wPos y).ne' (sq_pos_of_pos wPos).ne',
    Real.log_pow]
  norm_num
  ring

private theorem poissonLogWidth_hasDerivAt {w : ℝ} (wPos : 0 < w) (y : ℝ) :
    HasDerivAt (fun v => poissonLogWidth v y) (-(y ^ 2) / (w * (y ^ 2 + w ^ 2))) w := by
  have positive : 0 < y ^ 2 + w ^ 2 := poisson_quadratic_pos wPos y
  have quadratic := (((hasDerivAt_id' w).pow 2).const_add (y ^ 2)).log
    (show y ^ 2 + ((fun x : ℝ => x) ^ 2) w ≠ 0 from positive.ne')
  have logDerivative : HasDerivAt (fun v => log (y ^ 2 + v ^ 2) / 2 - log v)
      (-(y ^ 2) / (w * (y ^ 2 + w ^ 2))) w := by
    have combined := (quadratic.div_const 2).fun_sub (Real.hasDerivAt_log wPos.ne')
    convert combined using 1
    norm_num [Pi.pow_apply]
    field_simp [wPos.ne', positive.ne']
    ring
  apply logDerivative.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds wPos] with v hv
  exact poissonLogWidth_eq_log_sub hv y

private theorem poissonLogWidth_tendsto_zero (y : ℝ) :
    Tendsto (fun w => poissonLogWidth w y) atTop (𝓝 0) := by
  have inverse : Tendsto (fun w : ℝ => w⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have argument : Tendsto (fun w : ℝ => 1 + y ^ 2 / w ^ 2) atTop (𝓝 1) := by
    have limit : Tendsto (fun w : ℝ => 1 + (y * w⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using ((inverse.const_mul y).pow 2).const_add 1
    refine limit.congr' (Eventually.of_forall fun w => ?_)
    simp only [mul_pow, inv_pow, div_eq_mul_inv]
  have transformed := ((continuousAt_log one_ne_zero).tendsto.comp argument).const_mul (1 / 2 : ℝ)
  simpa only [Function.comp_def, log_one, mul_zero, poissonLogWidth] using transformed

private theorem poissonLogWidth_sub_le_log_div {d w : ℝ} (dPos : 0 < d) (ordered : d ≤ w) (y : ℝ) :
    poissonLogWidth d y - poissonLogWidth w y ≤ log (w / d) := by
  have wPos := dPos.trans_le ordered
  have logOrder : log (y ^ 2 + d ^ 2) ≤ log (y ^ 2 + w ^ 2) :=
    Real.log_le_log (poisson_quadratic_pos dPos y)
      (add_le_add le_rfl (pow_le_pow_left₀ dPos.le ordered 2))
  rw [poissonLogWidth_eq_log_sub dPos, poissonLogWidth_eq_log_sub wPos, Real.log_div wPos.ne' dPos.ne']
  linarith only [logOrder]

private theorem poissonWidthWeight_mul_density_integrable {d t : ℝ} (dPos : 0 < d)
    (tNonneg : 0 ≤ t) (tLtOne : t < 1) (y : ℝ) :
    IntegrableOn (fun w => poissonWidthWeight d t w * normalizedPoissonDensity w y) (Ioi d) := by
  have productMeasurable : Measurable (fun w => poissonWidthWeight d t w * normalizedPoissonDensity w y) := by
    unfold poissonWidthWeight normalizedPoissonDensity
    fun_prop
  refine ((poissonWidthWeight_integrable dPos tLtOne).const_mul (1 / (π * d))).mono'
    productMeasurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
  have wPos : 0 < w := dPos.trans hw
  have weightNonneg : 0 ≤ poissonWidthWeight d t w := by
    unfold poissonWidthWeight
    exact div_nonneg (mul_nonneg tNonneg (Real.rpow_nonneg (by positivity) _)) (by positivity)
  have densityNonneg : 0 ≤ normalizedPoissonDensity w y := by unfold normalizedPoissonDensity; positivity
  have densityBound : normalizedPoissonDensity w y ≤ 1 / (π * d) := by
    unfold normalizedPoissonDensity
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_nonneg pi_pos.le (mul_nonneg wPos.le (sub_nonneg.mpr hw.le)),
      mul_nonneg pi_pos.le (sq_nonneg y)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg weightNonneg densityNonneg)]
  exact (mul_le_mul_of_nonneg_left densityBound weightNonneg).trans_eq (mul_comm _ _)

/-- A Mellin denominator multiplied by its fractional weight is bounded by a
fixed Poisson kernel and a nonnegative mixture over larger widths. -/
theorem mellin_weight_le_poisson_width_integral {d t : ℝ} (dPos : 0 < d)
    (tNonneg : 0 ≤ t) (tLtOne : t < 1) (y : ℝ) :
    exp (t * poissonLogWidth d y) / (2 * π * (y ^ 2 + d ^ 2)) ≤
      normalizedPoissonDensity d y / (2 * d) +
        ∫ w in Ioi d, poissonWidthWeight d t w * normalizedPoissonDensity w y := by
  let primitive (w : ℝ) := exp (t * (poissonLogWidth d y - poissonLogWidth w y)) /
    (2 * π * (y ^ 2 + d ^ 2))
  let derivative (w : ℝ) := t * exp (t * (poissonLogWidth d y - poissonLogWidth w y)) *
    (y ^ 2 / (y ^ 2 + d ^ 2)) / (2 * π * w * (y ^ 2 + w ^ 2))
  have derivativeFormula (w : ℝ) (hw : w ∈ Ici d) : HasDerivAt primitive (derivative w) w := by
    have wPos : 0 < w := dPos.trans_le hw
    have exponential := (((poissonLogWidth_hasDerivAt wPos y).const_sub (poissonLogWidth d y)).const_mul t).exp
    convert exponential.div_const (2 * π * (y ^ 2 + d ^ 2)) using 1
    dsimp [derivative]
    field_simp [wPos.ne', pi_ne_zero, (poisson_quadratic_pos dPos y).ne', (poisson_quadratic_pos wPos y).ne']
  have derivativeNonneg (w : ℝ) (hw : w ∈ Ioi d) : 0 ≤ derivative w := by
    have wPos : 0 < w := dPos.trans hw
    unfold derivative
    positivity
  have lower (w : ℝ) (hw : w ∈ Ioi d) :
      derivative w ≤ poissonWidthWeight d t w * normalizedPoissonDensity w y := by
    have wPos : 0 < w := dPos.trans hw
    have exponentialBound : exp (t * (poissonLogWidth d y - poissonLogWidth w y)) ≤ (w / d) ^ t := by
      rw [Real.rpow_def_of_pos (div_pos wPos dPos), mul_comm (log (w / d)) t]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (poissonLogWidth_sub_le_log_div dPos hw.le y) tNonneg)
    have fractionBound : y ^ 2 / (y ^ 2 + d ^ 2) ≤ 1 := by
      apply (div_le_iff₀ (poisson_quadratic_pos dPos y)).2
      nlinarith only [sq_nonneg d]
    calc
      _ ≤ t * (w / d) ^ t / (2 * π * w * (y ^ 2 + w ^ 2)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (mul_le_of_le_one_right (mul_nonneg tNonneg (exp_pos _).le) fractionBound).trans
          (mul_le_mul_of_nonneg_left exponentialBound tNonneg)
      _ = _ := by
        unfold poissonWidthWeight normalizedPoissonDensity
        field_simp [wPos.ne', pi_ne_zero, (poisson_quadratic_pos wPos y).ne']
  have kernelIntegrable := poissonWidthWeight_mul_density_integrable dPos tNonneg tLtOne y
  have derivativeIntegrable : IntegrableOn derivative (Ioi d) := by
    have measurableDerivative : Measurable derivative := by
      unfold derivative poissonLogWidth
      fun_prop
    refine kernelIntegrable.mono' measurableDerivative.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (derivativeNonneg w hw)]
    exact lower w hw
  have atInfinity : Tendsto primitive atTop
      (𝓝 (exp (t * poissonLogWidth d y) / (2 * π * (y ^ 2 + d ^ 2)))) := by
    have exponent : Tendsto (fun w => t * (poissonLogWidth d y - poissonLogWidth w y)) atTop
        (𝓝 (t * poissonLogWidth d y)) := by
      simpa only [sub_zero] using ((poissonLogWidth_tendsto_zero y).const_sub (poissonLogWidth d y)).const_mul t
    exact (Real.continuous_exp.continuousAt.tendsto.comp exponent).div_const _
  have atCutoff : primitive d = normalizedPoissonDensity d y / (2 * d) := by
    simp only [primitive, sub_self, mul_zero, exp_zero, normalizedPoissonDensity]
    field_simp [dPos.ne', pi_ne_zero, (poisson_quadratic_pos dPos y).ne']
  have primitiveIntegral := integral_Ioi_of_hasDerivAt_of_tendsto' derivativeFormula derivativeIntegrable atInfinity
  have comparison := setIntegral_mono_on derivativeIntegrable kernelIntegrable measurableSet_Ioi lower
  rw [primitiveIntegral, atCutoff] at comparison
  linarith only [comparison]

/-- The two positive denominators majorize the modulus of the base Mellin denominator. -/
theorem r009_mellin_base_denominator_le (y : ℝ) :
    1 / sqrt ((y ^ 2 + 9 / 4) * (y ^ 2 + 25 / 4)) ≤
      (8 / 13) / (y ^ 2 + 3) + (5 / 13) / (y ^ 2 + 25 / 4) := by
  let Y := y ^ 2
  change 1 / sqrt ((Y + 9 / 4) * (Y + 25 / 4)) ≤
    (8 / 13) / (Y + 3) + (5 / 13) / (Y + 25 / 4)
  have nonneg : 0 ≤ Y := sq_nonneg y
  have rootPos : 0 < sqrt ((Y + 9 / 4) * (Y + 25 / 4)) := Real.sqrt_pos.2 (by positivity)
  have squareComparison : (Y + 3) ^ 2 * (Y + 25 / 4) ≤ (Y + 5) ^ 2 * (Y + 9 / 4) := by
    linarith only [nonneg]
  have scaledComparison : ((Y + 3) * (Y + 25 / 4)) ^ 2 ≤
      ((Y + 5) * sqrt ((Y + 9 / 4) * (Y + 25 / 4))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right squareComparison (show 0 ≤ Y + 25 / 4 by positivity)]
  have productComparison : (Y + 3) * (Y + 25 / 4) ≤
      (Y + 5) * sqrt ((Y + 9 / 4) * (Y + 25 / 4)) := by
    by_contra contrary
    have strict := pow_lt_pow_left₀ (lt_of_not_ge contrary)
      (show 0 ≤ (Y + 5) * sqrt ((Y + 9 / 4) * (Y + 25 / 4)) by positivity) (by norm_num : 2 ≠ 0)
    exact (not_lt_of_ge scaledComparison) strict
  calc
    _ ≤ (Y + 5) / ((Y + 3) * (Y + 25 / 4)) := by
      apply (div_le_div_iff₀ rootPos (by positivity)).2
      simpa only [one_mul] using productComparison
    _ = _ := by
      field_simp [show Y + 3 ≠ 0 by positivity, show Y + 25 / 4 ≠ 0 by positivity]
      ring

/-- The exact total width mass for the two coefficients of the R009 Mellin majorant. -/
theorem r009_mellin_two_width_mass {t : ℝ} (tLtOne : t < 1) :
    (8 / 13) * (1 / (2 * sqrt 3) + (∫ w in Ioi (sqrt 3), poissonWidthWeight (sqrt 3) t w)) +
      (5 / 13) * (1 / (2 * (5 / 2 : ℝ)) + (∫ w in Ioi (5 / 2 : ℝ), poissonWidthWeight (5 / 2) t w)) =
      ((1 + 4 / sqrt 3) / 13) / (1 - t) := by
  have rootPos : 0 < sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [poissonWidthWeight_total_mass rootPos tLtOne,
    poissonWidthWeight_total_mass (show (0 : ℝ) < 5 / 2 by norm_num) tLtOne]
  field_simp [rootPos.ne', show 1 - t ≠ 0 by linarith]
  ring

theorem r009_mellin_base_mass_lt : (1 + 4 / sqrt (3 : ℝ)) / 13 < 0.25457 := by
  have rootLower : (1.73205 : ℝ) < sqrt 3 := by
    by_contra contrary
    have squareOrder := pow_le_pow_left₀ (Real.sqrt_nonneg 3) (le_of_not_gt contrary) 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at squareOrder
    norm_num at squareOrder
  have ratioBound : (4 : ℝ) / sqrt 3 ≤ 4 / 1.73205 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) rootLower.le
  linarith only [ratioBound]

#print axioms normalizedPoissonDensity_integral
#print axioms normalizedPoissonDensity_convolution
#print axioms poissonWidthWeight_total_mass
#print axioms poissonWidthWeight_log_integral
#print axioms mellin_weight_le_poisson_width_integral
#print axioms r009_mellin_base_denominator_le
#print axioms r009_mellin_two_width_mass
#print axioms r009_mellin_base_mass_lt

end

end ChenSections.MiddleRevised
