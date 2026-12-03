import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace UnifiedSievePilot

noncomputable section

/-- The logarithmic height above a Poisson width. -/
def pilotPoissonLogHeight (width height : ℝ) : ℝ :=
  (1 / 2) * log (1 + height ^ 2 / width ^ 2)

/-- The unnormalized Poisson denominator with the Mellin integral normalization. -/
def pilotPoissonDenominator (width height : ℝ) : ℝ :=
  1 / (2 * π * (height ^ 2 + width ^ 2))

private theorem pilotPoissonQuadraticPos {width : ℝ} (positive : 0 < width) (height : ℝ) :
    0 < height ^ 2 + width ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos positive)

private theorem logHeight_eq_sub {width : ℝ} (positive : 0 < width) (height : ℝ) :
    pilotPoissonLogHeight width height = log (height ^ 2 + width ^ 2) / 2 - log width := by
  have ratio : 1 + height ^ 2 / width ^ 2 = (height ^ 2 + width ^ 2) / width ^ 2 := by
    field_simp [positive.ne']
    ring
  rw [pilotPoissonLogHeight, ratio,
    Real.log_div (pilotPoissonQuadraticPos positive height).ne' (sq_pos_of_pos positive).ne',
    Real.log_pow]
  norm_num
  ring

private theorem logHeight_hasDerivAt {width : ℝ} (positive : 0 < width) (height : ℝ) :
    HasDerivAt (fun w => pilotPoissonLogHeight w height)
      (-(height ^ 2) / (width * (height ^ 2 + width ^ 2))) width := by
  have quadraticPos := pilotPoissonQuadraticPos positive height
  have quadratic := (((hasDerivAt_id' width).pow 2).const_add (height ^ 2)).log
    (show height ^ 2 + ((fun x : ℝ => x) ^ 2) width ≠ 0 from quadraticPos.ne')
  have formula : HasDerivAt (fun w => log (height ^ 2 + w ^ 2) / 2 - log w)
      (-(height ^ 2) / (width * (height ^ 2 + width ^ 2))) width := by
    have combined := (quadratic.div_const 2).fun_sub (Real.hasDerivAt_log positive.ne')
    convert combined using 1
    norm_num [Pi.pow_apply]
    field_simp [positive.ne', quadraticPos.ne']
    ring
  apply formula.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds positive] with w hw
  exact logHeight_eq_sub hw height

private theorem logHeight_tendsto_zero (height : ℝ) :
    Tendsto (fun width => pilotPoissonLogHeight width height) atTop (𝓝 0) := by
  have inverse : Tendsto (fun width : ℝ => width⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have argument : Tendsto (fun width : ℝ => 1 + height ^ 2 / width ^ 2) atTop (𝓝 1) := by
    have limit : Tendsto (fun width : ℝ => 1 + (height * width⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using ((inverse.const_mul height).pow 2).const_add 1
    refine limit.congr' (Eventually.of_forall fun width => ?_)
    simp only [mul_pow, inv_pow, div_eq_mul_inv]
  have transformed := ((continuousAt_log one_ne_zero).tendsto.comp argument).const_mul (1 / 2 : ℝ)
  simpa only [Function.comp_def, log_one, mul_zero, pilotPoissonLogHeight] using transformed

private theorem logHeight_antitone {base width : ℝ} (basePos : 0 < base) (ordered : base ≤ width)
    (height : ℝ) : pilotPoissonLogHeight width height ≤ pilotPoissonLogHeight base height := by
  unfold pilotPoissonLogHeight
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
  exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg height)
    (sq_pos_of_pos basePos) (pow_le_pow_left₀ basePos.le ordered 2)) 1

private theorem logHeight_sub_le_log_div {base width : ℝ} (basePos : 0 < base) (ordered : base ≤ width)
    (height : ℝ) : pilotPoissonLogHeight base height - pilotPoissonLogHeight width height ≤
      log (width / base) := by
  have widthPos := basePos.trans_le ordered
  have logOrder : log (height ^ 2 + base ^ 2) ≤ log (height ^ 2 + width ^ 2) :=
    Real.log_le_log (pilotPoissonQuadraticPos basePos height)
      (add_le_add le_rfl (pow_le_pow_left₀ basePos.le ordered 2))
  rw [logHeight_eq_sub basePos, logHeight_eq_sub widthPos, Real.log_div widthPos.ne' basePos.ne']
  linarith only [logOrder]

private theorem integral_natPow_mul_exp_neg (power : ℕ) :
    (∫ u in Ioi (0 : ℝ), u ^ power * exp (-u)) = (power.factorial : ℝ) := by
  have value := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (power : ℝ) + 1) (r := 1)
    (by positivity : (0 : ℝ) < (power : ℝ) + 1) zero_lt_one
  simp only [add_sub_cancel_right, Real.rpow_natCast] at value
  simpa [Real.Gamma_nat_eq_factorial] using value

private theorem integrable_natPow_mul_exp_neg (power : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ power * exp (-u)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_natPow_mul_exp_neg]
  exact_mod_cast (Nat.factorial_pos power).ne'

/-- A positive power of the log height is majorized by a mixture of wider
Poisson denominators. The integration variable is the logarithm of the width ratio. -/
theorem pilotPoissonLogMoment_pointwise {base : ℝ} (basePos : 0 < base)
    (power : ℕ) (height : ℝ) :
    pilotPoissonLogHeight base height ^ (power + 1) * pilotPoissonDenominator base height ≤
      ∫ u in Ioi (0 : ℝ), (↑(power + 1) : ℝ) * u ^ power *
        pilotPoissonDenominator (base * exp u) height := by
  let wider (u : ℝ) := base * exp u
  let difference (u : ℝ) :=
    pilotPoissonLogHeight base height - pilotPoissonLogHeight (wider u) height
  let primitive (u : ℝ) :=
    (difference u) ^ (power + 1) * pilotPoissonDenominator base height
  let derivative (u : ℝ) := (↑(power + 1) : ℝ) * (difference u) ^ power *
    (height ^ 2 / (height ^ 2 + base ^ 2)) * pilotPoissonDenominator (wider u) height
  let density (u : ℝ) :=
    (↑(power + 1) : ℝ) * u ^ power * pilotPoissonDenominator (wider u) height
  have widerPos (u : ℝ) : 0 < wider u := by unfold wider; positivity
  have widerOrdered (u : ℝ) (hu : 0 ≤ u) : base ≤ wider u := by
    unfold wider
    simpa [Real.exp_zero] using
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) basePos.le)
  have differenceNonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ difference u :=
    sub_nonneg.mpr (logHeight_antitone basePos (widerOrdered u hu) height)
  have difference_le (u : ℝ) (hu : 0 ≤ u) : difference u ≤ u := by
    unfold difference
    have bound := logHeight_sub_le_log_div basePos (widerOrdered u hu) height
    rw [show wider u / base = exp u by unfold wider; field_simp [basePos.ne'], Real.log_exp] at bound
    exact bound
  have derivativeFormula (u : ℝ) (_ : u ∈ Ici (0 : ℝ)) :
      HasDerivAt primitive (derivative u) u := by
    have widenDerivative : HasDerivAt wider (wider u) u := by
      unfold wider
      exact (Real.hasDerivAt_exp u).const_mul base
    have diffDerivative := ((logHeight_hasDerivAt (widerPos u) height).comp u
      widenDerivative).const_sub (pilotPoissonLogHeight base height)
    convert (diffDerivative.pow (power + 1)).mul_const (pilotPoissonDenominator base height) using 1
    · rfl
    · dsimp [derivative, pilotPoissonDenominator]
      unfold difference
      field_simp [(widerPos u).ne', Real.pi_ne_zero,
        (pilotPoissonQuadraticPos basePos height).ne', (pilotPoissonQuadraticPos (widerPos u) height).ne']
  have derivativeNonneg (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ derivative u := by
    have := differenceNonneg u hu.le
    unfold derivative pilotPoissonDenominator
    positivity
  have lower (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : derivative u ≤ density u := by
    have fractionBound : height ^ 2 / (height ^ 2 + base ^ 2) ≤ 1 := by
      apply (div_le_iff₀ (pilotPoissonQuadraticPos basePos height)).2
      nlinarith only [sq_nonneg base]
    have powerBound := pow_le_pow_left₀ (differenceNonneg u hu.le) (difference_le u hu.le) power
    have := differenceNonneg u hu.le
    unfold derivative density
    refine mul_le_mul_of_nonneg_right ?_ (by unfold pilotPoissonDenominator; positivity)
    exact (mul_le_of_le_one_right (by positivity) fractionBound).trans
      (mul_le_mul_of_nonneg_left powerBound (by positivity))
  have densityNonneg (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ density u := by
    have : 0 ≤ u := hu.le
    unfold density pilotPoissonDenominator
    positivity
  have densityIntegrable : IntegrableOn density (Ioi (0 : ℝ)) := by
    have measurableDensity : Measurable density := by
      unfold density wider pilotPoissonDenominator
      fun_prop
    refine ((integrable_natPow_mul_exp_neg power).const_mul
      ((↑(power + 1) : ℝ) / (2 * π * base ^ 2))).mono' measurableDensity.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (densityNonneg u hu)]
    have denominatorBound :
        pilotPoissonDenominator (wider u) height ≤ exp (-u) / (2 * π * base ^ 2) := by
      have squareBound : base ^ 2 * exp u ≤ height ^ 2 + (wider u) ^ 2 := by
        have exponentialGe : 1 ≤ exp u := by simpa using Real.exp_le_exp.mpr hu.le
        have exponentialSquare : exp u ≤ exp u ^ 2 := by
          rw [pow_two]
          exact le_mul_of_one_le_right (exp_pos u).le exponentialGe
        unfold wider
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left exponentialSquare (sq_nonneg base)).trans
          (le_add_of_nonneg_left (sq_nonneg height))
      unfold pilotPoissonDenominator
      rw [Real.exp_neg]
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * π * (height ^ 2 + (wider u) ^ 2))
        (by positivity : 0 < 2 * π * base ^ 2)).2
      calc
        1 * (2 * π * base ^ 2) = 2 * π * (base ^ 2 * exp u * (exp u)⁻¹) := by
          field_simp [(exp_pos u).ne']
        _ ≤ (exp u)⁻¹ * (2 * π * (height ^ 2 + (wider u) ^ 2)) := by
          rw [show (exp u)⁻¹ * (2 * π * (height ^ 2 + wider u ^ 2)) =
            2 * π * ((height ^ 2 + wider u ^ 2) * (exp u)⁻¹) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right squareBound (by positivity)) (by positivity)
    have : 0 ≤ u := hu.le
    calc
      density u ≤ (↑(power + 1) : ℝ) * u ^ power * (exp (-u) / (2 * π * base ^ 2)) :=
        mul_le_mul_of_nonneg_left denominatorBound (by positivity)
      _ = _ := by ring
  have derivativeIntegrable : IntegrableOn derivative (Ioi (0 : ℝ)) := by
    have measurableDerivative : Measurable derivative := by
      unfold derivative difference wider pilotPoissonDenominator pilotPoissonLogHeight
      fun_prop
    refine densityIntegrable.mono' measurableDerivative.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (derivativeNonneg u hu)]
    exact lower u hu
  have atInfinity : Tendsto primitive atTop
      (𝓝 (pilotPoissonLogHeight base height ^ (power + 1) * pilotPoissonDenominator base height)) := by
    have widerLimit : Tendsto wider atTop atTop := by
      unfold wider
      exact Real.tendsto_exp_atTop.const_mul_atTop basePos
    have limit := ((logHeight_tendsto_zero height).comp widerLimit).const_sub
      (pilotPoissonLogHeight base height)
    simpa only [primitive, difference, sub_zero, Function.comp_def] using
      (limit.pow (power + 1)).mul_const (pilotPoissonDenominator base height)
  have atBase : primitive 0 = 0 := by
    simp [primitive, difference, wider]
  have derivativeIntegral :=
    integral_Ioi_of_hasDerivAt_of_tendsto' derivativeFormula derivativeIntegrable atInfinity
  have comparison := setIntegral_mono_on derivativeIntegrable densityIntegrable measurableSet_Ioi lower
  rw [derivativeIntegral, atBase, sub_zero] at comparison
  exact comparison

private theorem factorialDensity_integral (power : ℕ) {base constant growth : ℝ}
    (basePos : 0 < base) (constantNonneg : 0 ≤ constant) (growthNonneg : 0 ≤ growth) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((↑(power + 1) : ℝ) * u ^ power) *
      ENNReal.ofReal ((constant + growth * u) * exp (-u) / (2 * base))) =
      ENNReal.ofReal ((↑(power + 1).factorial : ℝ) * (constant + ↑(power + 1) * growth) /
        (2 * base)) := by
  let density (u : ℝ) := ((↑(power + 1) : ℝ) * u ^ power) *
    ((constant + growth * u) * exp (-u) / (2 * base))
  let first := (↑(power + 1) : ℝ) * constant / (2 * base)
  let second := (↑(power + 1) : ℝ) * growth / (2 * base)
  have split (u : ℝ) : density u =
      first * (u ^ power * exp (-u)) + second * (u ^ (power + 1) * exp (-u)) := by
    unfold density first second
    rw [pow_succ]
    ring
  have integrable : IntegrableOn density (Ioi (0 : ℝ)) := by
    refine (((integrable_natPow_mul_exp_neg power).const_mul first).add
      ((integrable_natPow_mul_exp_neg (power + 1)).const_mul second)).congr ?_
    exact Eventually.of_forall fun u => (split u).symm
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] density := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have : 0 ≤ u := hu.le
    unfold density
    positivity
  calc
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (density u) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have : 0 ≤ u := hu.le
      unfold density
      rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ ↑(power + 1) * u ^ power by positivity)]
    _ = ENNReal.ofReal (∫ u in Ioi (0 : ℝ), density u) :=
      (ofReal_integral_eq_lintegral_ofReal integrable nonneg).symm
    _ = _ := by
      simp_rw [split]
      rw [integral_add ((integrable_natPow_mul_exp_neg power).const_mul first)
        ((integrable_natPow_mul_exp_neg (power + 1)).const_mul second),
        integral_const_mul, integral_const_mul,
        integral_natPow_mul_exp_neg, integral_natPow_mul_exp_neg]
      congr 1
      unfold first second
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring

/-- An affine cap for every normalized wider Poisson column controls all its
logarithmic moments at the base width. The hypothesis is written after dividing
the normalized Poisson density by twice the wider width. -/
theorem pilotPoissonLogMoment_lintegral_le {base constant growth : ℝ}
    (basePos : 0 < base) (constantNonneg : 0 ≤ constant) (growthNonneg : 0 ≤ growth)
    {column : ℝ → ℝ≥0∞} (columnMeasurable : Measurable column)
    (widthBound : ∀ u : ℝ, 0 ≤ u →
      (∫⁻ height : ℝ, ENNReal.ofReal (pilotPoissonDenominator (base * exp u) height) *
        column height) ≤ ENNReal.ofReal ((constant + growth * u) * exp (-u) / (2 * base)))
    (power : ℕ) :
    (∫⁻ height : ℝ, ENNReal.ofReal (pilotPoissonLogHeight base height ^ (power + 1) *
      pilotPoissonDenominator base height) * column height) ≤
      ENNReal.ofReal ((↑(power + 1).factorial : ℝ) *
        (constant + ↑(power + 1) * growth) / (2 * base)) := by
  let factor (u : ℝ) := ENNReal.ofReal ((↑(power + 1) : ℝ) * u ^ power)
  let kernel (u height : ℝ) := ENNReal.ofReal (pilotPoissonDenominator (base * exp u) height)
  let mixture (height u : ℝ) := factor u * (kernel u height * column height)
  have kernelMeasurable (u : ℝ) : Measurable (kernel u) := by
    unfold kernel pilotPoissonDenominator
    fun_prop
  have uMeasurable (height : ℝ) : Measurable (fun u => factor u * kernel u height) := by
    unfold factor kernel pilotPoissonDenominator
    fun_prop
  have jointMeasurable : Measurable (Function.uncurry mixture) := by
    unfold Function.uncurry mixture factor kernel pilotPoissonDenominator
    fun_prop
  have pointwise (height : ℝ) :
      ENNReal.ofReal (pilotPoissonLogHeight base height ^ (power + 1) *
        pilotPoissonDenominator base height) ≤
        ∫⁻ u in Ioi (0 : ℝ), factor u * kernel u height := by
    let integrand (u : ℝ) := (↑(power + 1) : ℝ) * u ^ power *
      pilotPoissonDenominator (base * exp u) height
    have measurableIntegrand : Measurable integrand := by
      unfold integrand pilotPoissonDenominator
      fun_prop
    have nonnegativeIntegrand : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] integrand := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have : 0 ≤ u := hu.le
      unfold integrand pilotPoissonDenominator
      positivity
    calc
      _ ≤ ENNReal.ofReal (∫ u in Ioi (0 : ℝ), integrand u) :=
        ENNReal.ofReal_le_ofReal (pilotPoissonLogMoment_pointwise basePos power height)
      _ ≤ _ := by
        rw [integral_eq_lintegral_of_nonneg_ae nonnegativeIntegrand
          measurableIntegrand.aestronglyMeasurable]
        apply ENNReal.ofReal_toReal_le.trans_eq
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        have : 0 ≤ u := hu.le
        unfold integrand factor kernel
        rw [ENNReal.ofReal_mul (by positivity)]
  calc
    _ ≤ ∫⁻ height : ℝ, (∫⁻ u in Ioi (0 : ℝ), factor u * kernel u height) * column height :=
      lintegral_mono fun height => mul_le_mul_of_nonneg_right (pointwise height) zero_le
    _ = ∫⁻ height : ℝ, ∫⁻ u in Ioi (0 : ℝ), mixture height u := by
      apply lintegral_congr
      intro height
      rw [← lintegral_mul_const (column height) (uMeasurable height)]
      apply lintegral_congr
      intro u
      exact mul_assoc _ _ _
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ height : ℝ, mixture height u :=
      lintegral_lintegral_swap jointMeasurable.aemeasurable
    _ = ∫⁻ u in Ioi (0 : ℝ), factor u * (∫⁻ height : ℝ, kernel u height * column height) := by
      apply lintegral_congr
      intro u
      exact lintegral_const_mul _ ((kernelMeasurable u).mul columnMeasurable)
    _ ≤ ∫⁻ u in Ioi (0 : ℝ), factor u *
        ENNReal.ofReal ((constant + growth * u) * exp (-u) / (2 * base)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact mul_le_mul_of_nonneg_left (widthBound u hu.le) zero_le
    _ = _ := factorialDensity_integral power basePos constantNonneg growthNonneg

/-- The normalized Poisson density written as a scalar times the Mellin denominator. -/
def pilotPoissonNormalized (width height : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * width) * ENNReal.ofReal (pilotPoissonDenominator width height)

theorem pilotPoissonWidthBound_of_normalized {base constant growth : ℝ}
    (basePos : 0 < base)
    {column : ℝ → ℝ≥0∞} (columnMeasurable : Measurable column)
    (normalizedBound : ∀ width, base ≤ width →
      (∫⁻ height : ℝ, pilotPoissonNormalized width height * column height) ≤
        ENNReal.ofReal (constant + growth * log (width / base)))
    (u : ℝ) (uNonneg : 0 ≤ u) :
    (∫⁻ height : ℝ, ENNReal.ofReal (pilotPoissonDenominator (base * exp u) height) *
      column height) ≤ ENNReal.ofReal ((constant + growth * u) * exp (-u) / (2 * base)) := by
  let width := base * exp u
  have widthPos : 0 < width := by unfold width; positivity
  have ordered : base ≤ width := by
    unfold width
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr uNonneg) basePos.le
  have kernelMeasurable : Measurable (fun height =>
      ENNReal.ofReal (pilotPoissonDenominator width height) * column height) := by
    unfold pilotPoissonDenominator
    fun_prop
  have invert : ENNReal.ofReal (1 / (2 * width)) * ENNReal.ofReal (2 * width) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity), ENNReal.ofReal_one]
  have logarithm : log (width / base) = u := by
    rw [show width / base = exp u by unfold width; field_simp [basePos.ne'], Real.log_exp]
  calc
    _ = ∫⁻ height : ℝ, ENNReal.ofReal (1 / (2 * width)) *
        (pilotPoissonNormalized width height * column height) := by
      apply lintegral_congr
      intro height
      unfold pilotPoissonNormalized
      rw [mul_assoc, ← mul_assoc (ENNReal.ofReal (1 / (2 * width))), invert, one_mul]
    _ = ENNReal.ofReal (1 / (2 * width)) *
        ∫⁻ height : ℝ, pilotPoissonNormalized width height * column height := by
      rw [lintegral_const_mul]
      unfold pilotPoissonNormalized pilotPoissonDenominator
      fun_prop
    _ ≤ ENNReal.ofReal (1 / (2 * width)) * ENNReal.ofReal (constant + growth * u) := by
      rw [← logarithm]
      exact mul_le_mul_of_nonneg_left (normalizedBound width ordered) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold width
      rw [Real.exp_neg]
      ring

/-- The exact cubic budget for the shifted log height in the switched fourth-moment charge. -/
def pilotPoissonCubicBudget (offset constant growth : ℝ) : ℝ :=
  constant * (offset ^ 3 + 3 * offset ^ 2 + 6 * offset + 6) +
    growth * (3 * offset ^ 2 + 12 * offset + 18)

theorem pilotPoissonCubic_lintegral_le {base offset constant growth : ℝ}
    (basePos : 0 < base) (offsetNonneg : 0 ≤ offset)
    (constantNonneg : 0 ≤ constant) (growthNonneg : 0 ≤ growth)
    {column : ℝ → ℝ≥0∞} (columnMeasurable : Measurable column)
    (normalizedBound : ∀ width, base ≤ width →
      (∫⁻ height : ℝ, pilotPoissonNormalized width height * column height) ≤
        ENNReal.ofReal (constant + growth * log (width / base))) :
    (∫⁻ height : ℝ, ENNReal.ofReal ((offset + pilotPoissonLogHeight base height) ^ 3 *
        pilotPoissonDenominator base height) * column height) ≤
      ENNReal.ofReal (pilotPoissonCubicBudget offset constant growth / (2 * base)) := by
  have widthBound := pilotPoissonWidthBound_of_normalized basePos columnMeasurable normalizedBound
  let moment (power : ℕ) (height : ℝ) := ENNReal.ofReal
    (pilotPoissonLogHeight base height ^ power * pilotPoissonDenominator base height) * column height
  have momentMeasurable (power : ℕ) : Measurable (moment power) := by
    unfold moment pilotPoissonLogHeight pilotPoissonDenominator
    fun_prop
  have atZero : (∫⁻ height : ℝ, moment 0 height) ≤ ENNReal.ofReal (constant / (2 * base)) := by
    have bound := widthBound 0 le_rfl
    simpa [moment] using bound
  have atOne : (∫⁻ height : ℝ, moment 1 height) ≤
      ENNReal.ofReal ((constant + growth) / (2 * base)) := by
    simpa [moment] using
      (pilotPoissonLogMoment_lintegral_le basePos constantNonneg growthNonneg columnMeasurable
        widthBound 0)
  have atTwo : (∫⁻ height : ℝ, moment 2 height) ≤
      ENNReal.ofReal (2 * (constant + 2 * growth) / (2 * base)) := by
    norm_num [moment] at *
    exact pilotPoissonLogMoment_lintegral_le basePos constantNonneg growthNonneg columnMeasurable
      widthBound 1
  have atThree : (∫⁻ height : ℝ, moment 3 height) ≤
      ENNReal.ofReal (6 * (constant + 3 * growth) / (2 * base)) := by
    have bound := pilotPoissonLogMoment_lintegral_le basePos constantNonneg growthNonneg
      columnMeasurable widthBound 2
    norm_num [moment] at *
    exact bound
  let term₀ := ENNReal.ofReal (offset ^ 3)
  let term₁ := ENNReal.ofReal (3 * offset ^ 2)
  let term₂ := ENNReal.ofReal (3 * offset)
  have linearize (height : ℝ) :
      ENNReal.ofReal ((offset + pilotPoissonLogHeight base height) ^ 3 *
        pilotPoissonDenominator base height) * column height =
      term₀ * moment 0 height + term₁ * moment 1 height +
        term₂ * moment 2 height + moment 3 height := by
    have heightNonneg : 0 ≤ pilotPoissonLogHeight base height := by
      unfold pilotPoissonLogHeight
      apply mul_nonneg (by norm_num)
      exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have kernelNonneg : 0 ≤ pilotPoissonDenominator base height := by
      unfold pilotPoissonDenominator
      positivity
    rw [show ((offset + pilotPoissonLogHeight base height) ^ 3 *
        pilotPoissonDenominator base height) =
      offset ^ 3 * (pilotPoissonLogHeight base height ^ 0 * pilotPoissonDenominator base height) +
      (3 * offset ^ 2) * (pilotPoissonLogHeight base height ^ 1 * pilotPoissonDenominator base height) +
      (3 * offset) * (pilotPoissonLogHeight base height ^ 2 * pilotPoissonDenominator base height) +
      (pilotPoissonLogHeight base height ^ 3 * pilotPoissonDenominator base height) by ring]
    unfold term₀ term₁ term₂ moment
    repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [ENNReal.ofReal_mul (by positivity)]
    rw [add_mul, add_mul, add_mul]
    simp only [mul_assoc]
  have measure₀ : Measurable (fun height => term₀ * moment 0 height) :=
    measurable_const.mul (momentMeasurable 0)
  have measure₁ : Measurable (fun height => term₁ * moment 1 height) :=
    measurable_const.mul (momentMeasurable 1)
  have measure₂ : Measurable (fun height => term₂ * moment 2 height) :=
    measurable_const.mul (momentMeasurable 2)
  have measure₀₁ : Measurable (fun height => term₀ * moment 0 height + term₁ * moment 1 height) :=
    measure₀.add measure₁
  have measure₀₁₂ : Measurable (fun height => term₀ * moment 0 height + term₁ * moment 1 height +
      term₂ * moment 2 height) := measure₀₁.add measure₂
  calc
    _ = term₀ * (∫⁻ height : ℝ, moment 0 height) + term₁ * (∫⁻ height : ℝ, moment 1 height) +
        term₂ * (∫⁻ height : ℝ, moment 2 height) + ∫⁻ height : ℝ, moment 3 height := by
      simp_rw [linearize]
      rw [lintegral_add_left measure₀₁₂,
        lintegral_add_left measure₀₁, lintegral_add_left measure₀,
        lintegral_const_mul _ (momentMeasurable 0), lintegral_const_mul _ (momentMeasurable 1),
        lintegral_const_mul _ (momentMeasurable 2)]
    _ ≤ term₀ * ENNReal.ofReal (constant / (2 * base)) +
        term₁ * ENNReal.ofReal ((constant + growth) / (2 * base)) +
        term₂ * ENNReal.ofReal (2 * (constant + 2 * growth) / (2 * base)) +
        ENNReal.ofReal (6 * (constant + 3 * growth) / (2 * base)) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left atZero zero_le)
        (mul_le_mul_of_nonneg_left atOne zero_le)) (mul_le_mul_of_nonneg_left atTwo zero_le))
        atThree
    _ = _ := by
      unfold term₀ term₁ term₂
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      unfold pilotPoissonCubicBudget
      ring

/-- The height logarithm's real argument has the uniform factor used for both R009 widths. -/
theorem pilotPoissonLogHeight_height_le {d : ℝ} (dPos : 0 < d) (dUpper : d ≤ 5 / 2) (y : ℝ) :
    4 + |y| ≤ 4.72 * exp (pilotPoissonLogHeight d y) := by
  have insidePos : 0 < 1 + y ^ 2 / d ^ 2 := by positivity
  have exponentSquare : (exp (pilotPoissonLogHeight d y)) ^ 2 = 1 + y ^ 2 / d ^ 2 := by
    rw [← exp_nat_mul, show (2 : ℕ) * pilotPoissonLogHeight d y = log (1 + y ^ 2 / d ^ 2) by
      unfold pilotPoissonLogHeight
      norm_num
      ring, exp_log insidePos]
  have difference : (16 + d ^ 2) * (1 + y ^ 2 / d ^ 2) - (4 + |y|) ^ 2 =
      (d - 4 * |y| / d) ^ 2 := by
    rw [← sq_abs y]
    field_simp [dPos.ne']
    ring
  have first : (4 + |y|) ^ 2 ≤ (16 + d ^ 2) * (1 + y ^ 2 / d ^ 2) := by
    linarith only [difference, sq_nonneg (d - 4 * |y| / d)]
  have coefficient : 16 + d ^ 2 ≤ (4.72 : ℝ) ^ 2 := by
    linarith only [pow_le_pow_left₀ dPos.le dUpper 2]
  have squareBound : (4 + |y|) ^ 2 ≤ (4.72 * exp (pilotPoissonLogHeight d y)) ^ 2 := by
    rw [mul_pow, exponentSquare]
    exact first.trans (mul_le_mul_of_nonneg_right coefficient insidePos.le)
  by_contra contrary
  have strict := pow_lt_pow_left₀ (lt_of_not_ge contrary)
    (show 0 ≤ 4.72 * exp (pilotPoissonLogHeight d y) by positivity) (by norm_num : 2 ≠ 0)
  exact (not_lt_of_ge squareBound) strict

/-- The one-width fourth-moment estimate used in the switched range. -/
theorem pilotPoissonFactorialFourth_oneWidth {base charge growth h q ell : ℝ}
    (basePos : 0 < base) (baseUpper : base ≤ 5 / 2)
    (chargeNonneg : 0 ≤ charge) (growthNonneg : 0 ≤ growth) (hNonneg : 0 ≤ h)
    (qPos : 0 < q) (ellNonneg : 0 ≤ ell)
    {column : ℝ → ℝ} (columnMeasurable : Measurable column)
    (columnNonneg : ∀ height, 0 ≤ column height)
    (columnLinear : ∀ height, column height ≤ h + q * (ell + log (4 + |height|)))
    (normalizedBound : ∀ width, base ≤ width →
      (∫⁻ height : ℝ, pilotPoissonNormalized width height * ENNReal.ofReal (column height)) ≤
        ENNReal.ofReal (charge + growth * log (width / base))) :
    Integrable (fun height => pilotPoissonDenominator base height * column height ^ 4) ∧
      (∫ height : ℝ, pilotPoissonDenominator base height * column height ^ 4) ≤
        q ^ 3 * pilotPoissonCubicBudget (h / q + log 4.72 + ell) charge growth / (2 * base) := by
  let offset := h / q + log 4.72 + ell
  have offsetNonneg : 0 ≤ offset := by unfold offset; positivity
  have momentBound := pilotPoissonCubic_lintegral_le basePos offsetNonneg chargeNonneg growthNonneg
    (ENNReal.measurable_ofReal.comp columnMeasurable) normalizedBound
  let integrand (height : ℝ) := pilotPoissonDenominator base height * column height ^ 4
  have integrandMeasurable : Measurable integrand := by
    unfold integrand pilotPoissonDenominator
    fun_prop
  have integrandNonneg (height : ℝ) : 0 ≤ integrand height := by
    unfold integrand pilotPoissonDenominator
    positivity
  have bound (height : ℝ) : ENNReal.ofReal (integrand height) ≤
      ENNReal.ofReal (q ^ 3) *
        (ENNReal.ofReal ((offset + pilotPoissonLogHeight base height) ^ 3 *
          pilotPoissonDenominator base height) * ENNReal.ofReal (column height)) := by
    have logarithm := Real.log_le_log (by positivity : 0 < 4 + |height|)
      (pilotPoissonLogHeight_height_le basePos baseUpper height)
    rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at logarithm
    have cancel : q * (h / q) = h := by field_simp [qPos.ne']
    have linearized : column height ≤ q * (offset + pilotPoissonLogHeight base height) := by
      unfold offset
      rw [mul_add, mul_add, mul_add, cancel]
      linarith only [columnLinear height, mul_le_mul_of_nonneg_left logarithm qPos.le]
    have cubic := pow_le_pow_left₀ (columnNonneg height) linearized 3
    rw [mul_pow] at cubic
    have densityNonneg : 0 ≤ pilotPoissonDenominator base height := by
      unfold pilotPoissonDenominator
      positivity
    have offsetHeightNonneg : 0 ≤ offset + pilotPoissonLogHeight base height := by
      have := (columnNonneg height).trans linearized
      exact nonneg_of_mul_nonneg_right this qPos
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg offsetHeightNonneg 3) densityNonneg),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ q ^ 3)]
    apply ENNReal.ofReal_le_ofReal
    have weighted := mul_le_mul_of_nonneg_right cubic (mul_nonneg densityNonneg (columnNonneg height))
    unfold integrand
    convert weighted using 1 <;> ring
  have measuredMajorant : Measurable (fun height =>
      ENNReal.ofReal ((offset + pilotPoissonLogHeight base height) ^ 3 *
        pilotPoissonDenominator base height) * ENNReal.ofReal (column height)) := by
    unfold pilotPoissonLogHeight pilotPoissonDenominator
    fun_prop
  have integralBound : (∫⁻ height : ℝ, ENNReal.ofReal (integrand height)) ≤
      ENNReal.ofReal (q ^ 3 * pilotPoissonCubicBudget offset charge growth / (2 * base)) := by
    calc
      _ ≤ ∫⁻ height : ℝ, ENNReal.ofReal (q ^ 3) *
        (ENNReal.ofReal ((offset + pilotPoissonLogHeight base height) ^ 3 *
          pilotPoissonDenominator base height) * ENNReal.ofReal (column height)) :=
        lintegral_mono bound
      _ ≤ _ := by
        rw [lintegral_const_mul _ measuredMajorant]
        refine (mul_le_mul_of_nonneg_left momentBound zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have integrable : Integrable integrand :=
    ⟨integrandMeasurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall integrandNonneg)).2
        (integralBound.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal integrable (Eventually.of_forall integrandNonneg)]
    at integralBound
  refine ⟨integrable, ?_⟩
  have budgetNonneg : 0 ≤ pilotPoissonCubicBudget offset charge growth := by
    unfold pilotPoissonCubicBudget
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp integralBound

/-- Two Poisson widths majorize the switched Mellin factor at height `height`. -/
def pilotPoissonFourthDensity (height : ℝ) : ℝ :=
  (8 / 13) * pilotPoissonDenominator (sqrt 3) height +
    (5 / 13) * pilotPoissonDenominator (5 / 2) height

/-- The manuscript's exact two-width factorial estimate for a nonnegative column. -/
theorem pilotPoissonFactorialFourth_le {charge growth h q ell : ℝ}
    (chargeNonneg : 0 ≤ charge) (growthNonneg : 0 ≤ growth) (hNonneg : 0 ≤ h)
    (qPos : 0 < q) (ellNonneg : 0 ≤ ell)
    {column : ℝ → ℝ} (columnMeasurable : Measurable column)
    (columnNonneg : ∀ height, 0 ≤ column height)
    (columnLinear : ∀ height, column height ≤ h + q * (ell + log (4 + |height|)))
    (normalizedBound : ∀ base ∈ ({sqrt 3, 5 / 2} : Set ℝ), ∀ width, base ≤ width →
      (∫⁻ height : ℝ, pilotPoissonNormalized width height * ENNReal.ofReal (column height)) ≤
        ENNReal.ofReal (charge + growth * log (width / base))) :
    Integrable (fun height => pilotPoissonFourthDensity height * column height ^ 4) ∧
      (∫ height : ℝ, pilotPoissonFourthDensity height * column height ^ 4) ≤
        ((1 + 4 / sqrt 3) / 13) * q ^ 3 * pilotPoissonCubicBudget
          (h / q + log 4.72 + ell) charge growth := by
  have rootPos : 0 < sqrt (3 : ℝ) := sqrt_pos.2 (by norm_num)
  have rootUpper : sqrt (3 : ℝ) ≤ 5 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have left := pilotPoissonFactorialFourth_oneWidth rootPos rootUpper
    chargeNonneg growthNonneg hNonneg qPos ellNonneg columnMeasurable columnNonneg columnLinear
    (normalizedBound (sqrt 3) (by simp))
  have right := pilotPoissonFactorialFourth_oneWidth (by norm_num : (0 : ℝ) < 5 / 2) le_rfl
    chargeNonneg growthNonneg hNonneg qPos ellNonneg columnMeasurable columnNonneg columnLinear
    (normalizedBound (5 / 2) (by simp))
  simp_rw [pilotPoissonFourthDensity, add_mul, mul_assoc]
  refine ⟨(left.1.const_mul (8 / 13)).add (right.1.const_mul (5 / 13)), ?_⟩
  rw [integral_add (left.1.const_mul (8 / 13)) (right.1.const_mul (5 / 13)),
    integral_const_mul, integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left left.2 (by norm_num))
    (mul_le_mul_of_nonneg_left right.2 (by norm_num))).trans_eq
  field_simp [rootPos.ne']
  ring

#print axioms pilotPoissonLogMoment_pointwise
#print axioms pilotPoissonLogMoment_lintegral_le
#print axioms pilotPoissonCubic_lintegral_le
#print axioms pilotPoissonFactorialFourth_le

end

end UnifiedSievePilot

