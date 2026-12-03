import ChenSections.MiddleRevisedPoissonSlopeCore
import ChenSections.MiddleRevisedLongWindowFreeze
import ChenSections.Section4SpectralCover

namespace ChenSections.MiddleRevised

open Real Section4Spectrum

noncomputable section

theorem threeDecayEnvelope_le_sharp_poisson {area linear quadratic width : ℝ}
    (areaPositive : 0 < area) (linearPositive : 0 < linear) (quadraticPositive : 0 < quadratic)
    (widthPositive : 0 < width) (height : ℝ) :
    (if height = 0 then area else min area (min (linear / |height|) (quadratic / height ^ 2))) ≤
      2 * threeDecayPoissonSlope area linear quadratic width * Section4Spectrum.poissonKernel width height := by
  simpa only [Section4Spectrum.poissonKernel] using
    threeDecayEnvelope_le_poisson_fraction areaPositive linearPositive quadraticPositive widthPositive height

/-- The coefficient of the conductor logarithm in the pointwise column bound. -/
def longWindowSharpPoissonSlope (window : Window) (width : ℝ) : ℝ :=
  threeDecayPoissonSlope (longWindowAreaCap window) (2 / window.first) (longWindowSecondDecayCap window) width

/-- The three-branch Mellin envelope is bounded by the Poisson kernel with
the coefficient from R009's two transition heights. -/
theorem longWindowTransformEnvelope_le_sharp_poisson (window : Window) {width : ℝ}
    (widthPositive : 0 < width) (height : ℝ) :
    longWindowTransformEnvelope window height ≤
      2 * longWindowSharpPoissonSlope window width * Section4Spectrum.poissonKernel width height := by
  have firstPositive := window.positive.trans window.lower
  have lastPositive := firstPositive.trans_le window.plateau
  have areaPositive : 0 < longWindowAreaCap window := by
    unfold longWindowAreaCap
    have plateau : 0 ≤ log (window.last / window.first) :=
      log_nonneg ((one_le_div firstPositive).mpr window.plateau)
    have rising : 0 < (window.first - window.left) / (2 * window.left) :=
      div_pos (sub_pos.mpr window.lower) (by linarith [window.positive])
    have falling : 0 ≤ (window.right - window.last) / (2 * window.last) :=
      div_nonneg (sub_nonneg.mpr window.upper.le) (by positivity)
    linarith only [plateau, rising, falling]
  have quadraticPositive : 0 < longWindowSecondDecayCap window := by
    unfold longWindowSecondDecayCap
    have rising := sub_pos.mpr window.lower
    have falling := sub_pos.mpr window.upper
    have leftPositive := window.positive
    positivity
  exact threeDecayEnvelope_le_sharp_poisson areaPositive (div_pos (by norm_num) firstPositive)
    quadraticPositive widthPositive height

#print axioms threeDecayEnvelope_le_sharp_poisson
#print axioms longWindowTransformEnvelope_le_sharp_poisson

end

end ChenSections.MiddleRevised
