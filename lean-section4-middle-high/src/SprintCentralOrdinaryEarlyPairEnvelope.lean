import SprintCentralOrdinaryEarlyNewMass
import SprintCentralOrdinaryEarlyConvex
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Set Real ChenSections.LowerRowProof

noncomputable section

open private centralLateAPLogRatio from SprintCentralOrdinaryLateEnvelopeArithmetic

/-- Combined normalized charge for old–old, old–new and new–new marked pairs. -/
def centralEarlyPairEnvelope (length : ℝ) : ℝ :=
  0.004256 * (90 / length) + 0.011185 * centralEarlyNewMassEnvelope length +
    0.014007 * centralEarlyNewMassEnvelope length ^ 2

theorem centralEarlyPairEnvelope_convex :
    ConvexOn ℝ (Icc (90 : ℝ) 108) centralEarlyPairEnvelope := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b aNN bNN weights
  have inverse := centralEarly_inverse_convex.2 hx hy aNN bNN weights
  simp only [smul_eq_mul] at inverse ⊢
  have blend :
      centralEarlyNewMassEnvelope (a * x + b * y) =
        a * centralEarlyNewMassEnvelope x + b * centralEarlyNewMassEnvelope y := by
    unfold centralEarlyNewMassEnvelope centralEarlyHarmonicEnvelope
    linear_combination -(Real.log ((3 / 32 : ℝ) * 94) - 1 + 0.261512 + 0.003489 -
      ChenSections.SectionFour.shortReciprocalPrefix 4603) * weights
  have squared :
      a * centralEarlyNewMassEnvelope x ^ 2 + b * centralEarlyNewMassEnvelope y ^ 2 -
        (a * centralEarlyNewMassEnvelope x + b * centralEarlyNewMassEnvelope y) ^ 2 =
        a * b * (centralEarlyNewMassEnvelope x - centralEarlyNewMassEnvelope y)^2 := by
    linear_combination -(a * centralEarlyNewMassEnvelope x ^ 2 +
      b * centralEarlyNewMassEnvelope y ^ 2) * weights
  have squares := mul_nonneg (mul_nonneg aNN bNN)
    (sq_nonneg (centralEarlyNewMassEnvelope x - centralEarlyNewMassEnvelope y))
  unfold centralEarlyPairEnvelope
  rw [blend]
  nlinarith only [inverse, squared, squares]

def centralEarlyHarmonicEnvelopeBound {length : ℝ} (height : Bound length) :
    Bound (centralEarlyHarmonicEnvelope length) :=
  let log94 := (centralLateAPLogRatio 141 16).transport
    (by congr 1 <;> norm_num : log ((141 : ℝ) / 16) = log ((3 / 32 : ℝ) * 94))
  let linear := (height.sub (Bound.exact 94)).divPos (Bound.exact 94)
  (((log94.add linear).add (Bound.exact 0.261512)).add (Bound.exact 0.003489)).round.transport
    (by unfold centralEarlyHarmonicEnvelope; norm_num)

def centralEarlyNewMassEnvelopeBound {length : ℝ} (height : Bound length) :
    Bound (centralEarlyNewMassEnvelope length) :=
  ((centralEarlyHarmonicEnvelopeBound height).sub centralEarlyFrozenPrefixBound).round

def centralEarlyPairEnvelopeBound {length : ℝ} (height : Bound length) :
    Bound (centralEarlyPairEnvelope length) :=
  let ratio := (Bound.exact 90).divPos height
  let added := centralEarlyNewMassEnvelopeBound height
  let old := (Bound.exact 0.004256).mul ratio
  let cross := (Bound.exact 0.011185).mul added
  let newPair := (Bound.exact 0.014007).mul (centralLateAPPow added 2)
  ((old.add cross).add newPair).round.transport (by unfold centralEarlyPairEnvelope; norm_num)

private theorem centralEarlyPairEnvelope_checked {length : ℝ} {height : Bound length}
    {limit : ℚ} (valid : (centralEarlyPairEnvelopeBound height).valid = true)
    (below : (centralEarlyPairEnvelopeBound height).hi ≤ limit) :
    centralEarlyPairEnvelope length ≤ (limit : ℝ) :=
  ((centralEarlyPairEnvelopeBound height).sound valid).2.trans ((Rat.cast_le (K := ℝ)).mpr below)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem centralEarlyPairEnvelope_at90 : centralEarlyPairEnvelope 90 ≤ 0.004290 := by
  simpa only [Rat.cast_ofScientific] using
    (centralEarlyPairEnvelope_checked (limit := 0.004290)
      (height := (Bound.exact 90).transport (by norm_num)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem centralEarlyPairEnvelope_at108 : centralEarlyPairEnvelope 108 ≤ 0.006253 := by
  simpa only [Rat.cast_ofScientific] using
    (centralEarlyPairEnvelope_checked (limit := 0.006253)
      (height := (Bound.exact 108).transport (by norm_num)) (by decide +kernel) (by decide +kernel))

#print axioms centralEarlyPairEnvelope_convex
#print axioms centralEarlyPairEnvelope_at90
#print axioms centralEarlyPairEnvelope_at108

end
end UnifiedSievePilot
