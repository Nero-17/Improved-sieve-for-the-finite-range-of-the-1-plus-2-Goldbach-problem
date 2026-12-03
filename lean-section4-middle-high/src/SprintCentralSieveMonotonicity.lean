import SprintCentralSieve
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace UnifiedSievePilot

open Polynomial Set

noncomputable section

private def cubicAt (rate : ℝ) : Polynomial ℝ :=
  C 1 + C rate * X + C (rate ^ 2 / 2) * X ^ 2 + C (rate ^ 3 / 6) * X ^ 3

private def distributionDenominator : Polynomial ℝ :=
  (X + C 24) * (C 7 * X ^ 2 + C 9874 * X + C 900000)

private def radialDenominator : Polynomial ℝ :=
  C 0.999778 * (C 19.91 + C 0.2375 * X)

private def longWindowDenominator : Polynomial ℝ :=
  (C 90 + X) * cubicAt (3 / 64)

private def narrowFrequencyDenominator : Polynomial ℝ :=
  cubicAt 0.0141

private def wideFrequencyDenominator : Polynomial ℝ :=
  cubicAt 0.105

private def requiredDenominator : Polynomial ℝ :=
  distributionDenominator * radialDenominator * longWindowDenominator *
    narrowFrequencyDenominator * wideFrequencyDenominator

private def requiredNumerator : Polynomial ℝ :=
  (C 153480 + C 18470 * X) * radialDenominator * longWindowDenominator *
      narrowFrequencyDenominator * wideFrequencyDenominator +
    C (1.78108 * (3 / 32)) * (C 23.5211 + C 0.27629 * X) *
      distributionDenominator * longWindowDenominator *
      narrowFrequencyDenominator * wideFrequencyDenominator +
    C 0.10737 * distributionDenominator * radialDenominator *
      narrowFrequencyDenominator * wideFrequencyDenominator +
    C 0.004671 * distributionDenominator * radialDenominator *
      longWindowDenominator * wideFrequencyDenominator +
    C 0.005212 * distributionDenominator * radialDenominator *
      longWindowDenominator * narrowFrequencyDenominator

private theorem distributionDenominator_pos {shift : ℝ} (nonnegative : 0 ≤ shift) :
    0 < distributionDenominator.eval shift := by
  simp only [distributionDenominator, eval_mul, eval_add, eval_C, eval_X, eval_pow]
  positivity

private theorem radialDenominator_pos {shift : ℝ} (nonnegative : 0 ≤ shift) :
    0 < radialDenominator.eval shift := by
  simp only [radialDenominator, eval_mul, eval_add, eval_C, eval_X]
  positivity

private theorem eval_cubicAt_pos {shift rate : ℝ} (nonnegative : 0 ≤ shift) (rateNonnegative : 0 ≤ rate) :
    0 < (cubicAt rate).eval shift := by
  simp only [cubicAt, eval_mul, eval_add, eval_C, eval_X, eval_pow]
  positivity

private theorem longWindowDenominator_pos {shift : ℝ} (nonnegative : 0 ≤ shift) :
    0 < longWindowDenominator.eval shift := by
  simp only [longWindowDenominator, eval_mul, eval_add, eval_C, eval_X]
  exact mul_pos (by positivity) (eval_cubicAt_pos nonnegative (by norm_num))

private theorem narrowFrequencyDenominator_pos {shift : ℝ} (nonnegative : 0 ≤ shift) :
    0 < narrowFrequencyDenominator.eval shift :=
  eval_cubicAt_pos nonnegative (by norm_num)

private theorem wideFrequencyDenominator_pos {shift : ℝ} (nonnegative : 0 ≤ shift) :
    0 < wideFrequencyDenominator.eval shift :=
  eval_cubicAt_pos nonnegative (by norm_num)

private theorem requiredDenominator_pos {shift : ℝ} (nonnegative : 0 ≤ shift) :
    0 < requiredDenominator.eval shift := by
  simp only [requiredDenominator, eval_mul]
  exact mul_pos (mul_pos (mul_pos (mul_pos (distributionDenominator_pos nonnegative)
    (radialDenominator_pos nonnegative)) (longWindowDenominator_pos nonnegative))
    (narrowFrequencyDenominator_pos nonnegative)) (wideFrequencyDenominator_pos nonnegative)

private theorem eval_cubicAt (shift rate : ℝ) :
    (cubicAt rate).eval shift = centralCubicTaylor (rate * shift) := by
  simp only [cubicAt, centralCubicTaylor, eval_mul, eval_add, eval_C, eval_X, eval_pow]
  ring

private theorem centralRequiredPrice_shift (shift : ℝ) (nonnegative : 0 ≤ shift) :
    centralRequiredPrice (shift + 90) =
      (0.207559680 + 0.000046382) + requiredNumerator.eval shift / requiredDenominator.eval shift := by
  have distribution :
      centralDistributionPrice (shift + 90) =
        (153480 + 18470 * shift) / distributionDenominator.eval shift := by
    simp only [centralDistributionPrice, distributionDenominator, eval_mul, eval_add,
      eval_C, eval_X, eval_pow]
    rw [show shift + 90 - 66 = shift + 24 by ring,
      show shift + 90 + 0.0007 * (shift + 90 - 90) * (shift + 90 - 108) =
        (7 * shift ^ 2 + 9874 * shift + 900000) / 10000 by ring]
    have positiveFirst : 0 < shift + 24 := by positivity
    have positiveSecond : 0 < 7 * shift ^ 2 + 9874 * shift + 900000 := by positivity
    field_simp [ne_of_gt positiveFirst, ne_of_gt positiveSecond]
    <;> ring
  have switched :
      centralSwitchedPrice (shift + 90) =
        (1.78108 * (3 / 32)) * (23.5211 + 0.27629 * shift) / radialDenominator.eval shift +
        0.000046382 + 0.10737 / longWindowDenominator.eval shift +
        0.004671 / narrowFrequencyDenominator.eval shift +
        0.005212 / wideFrequencyDenominator.eval shift := by
    simp only [centralSwitchedPrice, radialDenominator, longWindowDenominator,
      narrowFrequencyDenominator, wideFrequencyDenominator, eval_mul, eval_add, eval_C,
      eval_X, eval_cubicAt, add_sub_cancel_right]
    rw [show 3 * shift / 64 = (3 / 64) * shift by ring,
      show 0.27629 * (shift + 90) - 1.345 = 23.5211 + 0.27629 * shift by ring,
      show (1 - 0.000222 : ℝ) = 0.999778 by norm_num,
      show 0.2375 * (shift + 90) - 1.465 = 19.91 + 0.2375 * shift by ring,
      show 90 + shift = shift + 90 by ring]
    have lengthNonzero : shift + 90 ≠ 0 := by positivity
    have taylorNonzero : centralCubicTaylor (3 / 64 * shift) ≠ 0 := by
      rw [← eval_cubicAt]
      exact ne_of_gt (eval_cubicAt_pos nonnegative (by norm_num))
    have longWindow :
        0.001193 * (90 / (shift + 90)) / centralCubicTaylor (3 / 64 * shift) =
          0.10737 / ((shift + 90) * centralCubicTaylor (3 / 64 * shift)) := by
      field_simp [lengthNonzero, taylorNonzero]
      <;> ring
    rw [longWindow]
  rw [centralRequiredPrice, distribution, switched]
  simp only [requiredNumerator, requiredDenominator, eval_add, eval_mul, eval_C, eval_X]
  field_simp [ne_of_gt (distributionDenominator_pos nonnegative),
    ne_of_gt (radialDenominator_pos nonnegative), ne_of_gt (longWindowDenominator_pos nonnegative),
    ne_of_gt (narrowFrequencyDenominator_pos nonnegative),
    ne_of_gt (wideFrequencyDenominator_pos nonnegative)]
  <;> ring

/-- Exact coefficients of the negative derivative numerator after shifting
the interval start to zero. The following identity is verified by ring normalization. -/
private def requiredNegativeDerivativeNumerator (shift : ℝ) : ℝ :=
    (554924291709363347565791323911 / 1562500000000 : ℝ)
      + (50759247401769670165368499841214309 / 312500000000000000 : ℝ) * shift ^ 1
      + (4408507595643155097004561400459732401443 / 125000000000000000000000 : ℝ) * shift ^ 2
      + (1499127106265553385680431856313873623876777 / 312500000000000000000000000 : ℝ) * shift ^ 3
      + (47118264902729706860811224735390652828713898617 / 100000000000000000000000000000000 : ℝ) * shift ^ 4
      + (2929003558213981719867670306031664316525414064407 / 80000000000000000000000000000000000 : ℝ) * shift ^ 5
      + (15230288133955021825524946910125555338215824059691501 / 6400000000000000000000000000000000000000 : ℝ) * shift ^ 6
      + (8504602491496993751807211376076007485131188582153688621 / 64000000000000000000000000000000000000000000 : ℝ) * shift ^ 7
      + (8197717035559243123901900762318824160191700995334082914997 / 1280000000000000000000000000000000000000000000000 : ℝ) * shift ^ 8
      + (33903475312722522568358583789490153881399776208066421580511 / 128000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 9
      + (478056841049748804203960011383869293421058553146970748713581 / 51200000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 10
      + (2287512475774251994235812896117790015689196923469594659017139 / 8192000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 11
      + (46272253505152312629289428833784266159371517326510373346165213 / 6553600000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 12
      + (24645820327286958573065587688237208835910438226270869604295881 / 163840000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 13
      + (352407999275208498550903851705173707719542809667776519217865759 / 131072000000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 14
      + (21018720890023214068894431474139383841672003260868442458949493 / 524288000000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 15
      + (6649174605132798418824982049874215156032224299137998597353199 / 13421772800000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 16
      + (338080448274249226927408948526323744709385258007249466458023 / 67108864000000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 17
      + (22464665006295838843963290991837132370512649554455098813733 / 536870912000000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 18
      + (966760962979647497074164537297610678821160735535065445463 / 3435973836800000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 19
      + (20797696482595857657074732912198848870232186872156251123 / 13743895347200000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 20
      + (3513726899231885916363586630205747713190468116272220443 / 549755813888000000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 21
      + (72298289598857085678252685646219367872453303597343567 / 3518437208883200000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 22
      + (8311212240902405420002120091702124803232277087869 / 175921860444160000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 23
      + (18981650121059807061648749675555246418031547913 / 281474976710656000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 24
      + (1154721627614055176476553153060143218350343 / 28147497671065600000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 25
      + (3763249812050431760805283712254894244247 / 2251799813685248000000000000000000000000000000000000000000000000000000 : ℝ) * shift ^ 26

set_option maxHeartbeats 3000000 in
private theorem requiredNegativeDerivativeNumerator_eq (shift : ℝ) :
    requiredNumerator.eval shift * requiredDenominator.derivative.eval shift -
        requiredNumerator.derivative.eval shift * requiredDenominator.eval shift =
      requiredNegativeDerivativeNumerator shift := by
  simp only [requiredNegativeDerivativeNumerator, requiredNumerator, requiredDenominator,
    distributionDenominator, radialDenominator, longWindowDenominator, narrowFrequencyDenominator,
    wideFrequencyDenominator, cubicAt, derivative_add, derivative_mul, derivative_pow,
    derivative_C, derivative_X, eval_zero, eval_one, eval_add, eval_mul, eval_pow, eval_C,
    eval_X, eval_natCast, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
  ring

private theorem requiredQuotient_antitone :
    AntitoneOn (fun shift : ℝ => requiredNumerator.eval shift / requiredDenominator.eval shift) (Ici 0) := by
  have derivativeAt (shift : ℝ) (member : shift ∈ Ici (0 : ℝ)) :=
    (requiredNumerator.hasDerivAt shift).div (requiredDenominator.hasDerivAt shift)
      (ne_of_gt (requiredDenominator_pos member))
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
  · intro shift member
    exact (derivativeAt shift member).continuousAt.continuousWithinAt
  · intro shift member
    exact (derivativeAt shift (interior_subset member)).differentiableAt.differentiableWithinAt
  · intro shift member
    have nonnegative : 0 ≤ shift := interior_subset member
    have hasDeriv : HasDerivAt
        (fun value : ℝ => requiredNumerator.eval value / requiredDenominator.eval value)
        ((requiredNumerator.derivative.eval shift * requiredDenominator.eval shift -
          requiredNumerator.eval shift * requiredDenominator.derivative.eval shift) /
          requiredDenominator.eval shift ^ 2) shift :=
      derivativeAt shift (interior_subset member)
    rw [hasDeriv.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have coefficientSum : 0 ≤ requiredNegativeDerivativeNumerator shift := by
      unfold requiredNegativeDerivativeNumerator
      positivity
    rw [← requiredNegativeDerivativeNumerator_eq] at coefficientSum
    linarith only [coefficientSum]

/-- The price paid in the central comparison decreases from its left endpoint. -/
theorem central_required_price_antitone :
    AntitoneOn centralRequiredPrice (Ici (90 : ℝ)) := by
  intro first firstMem second secondMem order
  have firstShift : 0 ≤ first - 90 := sub_nonneg.mpr firstMem
  have secondShift : 0 ≤ second - 90 := sub_nonneg.mpr secondMem
  have quotientOrder := requiredQuotient_antitone firstShift secondShift (sub_le_sub_right order 90)
  have firstFormula := centralRequiredPrice_shift (first - 90) firstShift
  have secondFormula := centralRequiredPrice_shift (second - 90) secondShift
  rw [sub_add_cancel] at firstFormula secondFormula
  rw [firstFormula, secondFormula]
  exact add_le_add le_rfl quotientOrder

theorem central_required_price_antitoneOn :
    AntitoneOn centralRequiredPrice (Icc (90 : ℝ) 285) := by
  intro first firstMem second secondMem order
  exact central_required_price_antitone firstMem.1 secondMem.1 order

#print axioms central_required_price_antitone

end

end UnifiedSievePilot

