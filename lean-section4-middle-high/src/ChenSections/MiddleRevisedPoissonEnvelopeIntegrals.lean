import ChenSections.MiddleRevisedPoissonFourthPower
import ChenSections.MiddleRevisedLongWindowFreeze
import ChenSections.MiddleRevisedPoissonEnvelopeCore

namespace ChenSections.MiddleRevised

open Filter MeasureTheory Real Set Section4Spectrum
open LowerSwitchedProofEnvelopeIntegrals
open scoped Interval Topology

noncomputable section

theorem longWindowTransformEnvelope_eq_threeBranch (W : Window) :
    longWindowTransformEnvelope W =
      poissonThreeBranchEnvelope (longWindowAreaCap W) (2 / W.first) (longWindowSecondDecayCap W) := by
  funext x
  rw [poissonThreeBranchEnvelope_eq]
  rfl

/-- The second-decay coefficient used in the frozen R009 calculation, including `2/B²`. -/
def r009FrozenPoissonDecay (W : Window) : ℝ := longWindowSecondDecayCap W + 2 / W.last ^ 2

/-- The envelope actually charged in the first frozen R009 range. -/
def r009FrozenPoissonEnvelope (W : Window) : ℝ → ℝ :=
  poissonThreeBranchEnvelope (longWindowAreaCap W) (2 / W.first) (r009FrozenPoissonDecay W)

theorem longWindowTransformEnvelope_le_r009FrozenPoissonEnvelope (W : Window) (x : ℝ) :
    longWindowTransformEnvelope W x ≤ r009FrozenPoissonEnvelope W x := by
  rw [longWindowTransformEnvelope_eq_threeBranch, r009FrozenPoissonEnvelope,
    poissonThreeBranchEnvelope_eq, poissonThreeBranchEnvelope_eq]
  by_cases xZero : x = 0
  · simp only [ite_eq_left xZero, le_refl]
  simp only [ite_eq_right xZero]
  refine min_le_min le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right ?_ (sq_nonneg _)))
  unfold r009FrozenPoissonDecay
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (sq_nonneg _))

/-- The first-range frozen envelope coefficients lie in the three-branch regime. -/
theorem r009FrozenPoissonEnvelope_first_parameters {start : ℝ}
    (startLower : 4.45 / 52 ≤ start) (startUpper : start ≤ 0.3) :
    let W := r009FirstLongWindow 42.83 start le_rfl startUpper
    0 < longWindowAreaCap W ∧ 0 < 2 / W.first ∧ 0 < r009FrozenPoissonDecay W ∧
      (2 / W.first) ^ 2 ≤ longWindowAreaCap W * r009FrozenPoissonDecay W := by
  let W := r009FirstLongWindow 42.83 start le_rfl startUpper
  have leftPositive := W.positive
  have firstPositive := leftPositive.trans W.lower
  have lastPositive := firstPositive.trans_le W.plateau
  have firstLower : 14.9 ≤ W.first := by change (14.9 : ℝ) ≤ 0.35 * 42.83; norm_num
  have leftUpper : W.left ≤ 15 := by change (0.35 : ℝ) * 42.83 - 0.1 ≤ 15; norm_num
  have lastUpper : W.last ≤ 25 := by
    change (1 - 0.35 - start) * 42.83 + 0.1 ≤ 25
    linarith only [startLower]
  have lowerRamp : W.first - W.left = 0.1 := by
    change (0.35 : ℝ) * 42.83 - (0.35 * 42.83 - 0.1) = 0.1
    ring
  have upperRamp : W.right - W.last = 1 := by
    change (1 - 0.35 - start) * 42.83 + 0.1 + 1 - ((1 - 0.35 - start) * 42.83 + 0.1) = 1
    ring
  have areaLower : (1 / 50 : ℝ) ≤ longWindowAreaCap W := by
    have logNonneg : 0 ≤ log (W.last / W.first) := Real.log_nonneg ((one_le_div firstPositive).2 W.plateau)
    have lastTerm : (1 / 50 : ℝ) ≤ 1 / (2 * W.last) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have firstTerm : (0 : ℝ) ≤ (0.1 : ℝ) / (2 * W.left) := by positivity
    unfold longWindowAreaCap
    rw [lowerRamp, upperRamp]
    linarith only [logNonneg, lastTerm, firstTerm]
  have decayLower : (4 / 3 : ℝ) ≤ r009FrozenPoissonDecay W := by
    have leftTerm : (4 / 3 : ℝ) ≤ 2 / (0.1 * W.left) := by
      calc
        _ = (2 : ℝ) / (0.1 * 15) := by norm_num
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    unfold r009FrozenPoissonDecay longWindowSecondDecayCap
    rw [lowerRamp, upperRamp]
    linarith only [leftTerm, show (0 : ℝ) ≤ 2 / W.first ^ 2 by positivity,
      show (0 : ℝ) ≤ 2 / (1 * W.last) by positivity, show (0 : ℝ) ≤ 2 / W.last ^ 2 by positivity]
  have areaPositive : 0 < longWindowAreaCap W := by linarith only [areaLower]
  have decayPositive : 0 < r009FrozenPoissonDecay W := by linarith only [decayLower]
  have linearPositive : 0 < 2 / W.first := by positivity
  have linearUpper := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 14.9) firstLower
  have squaredUpper := pow_le_pow_left₀ linearPositive.le linearUpper 2
  have productLower := mul_le_mul areaLower decayLower (by norm_num : (0 : ℝ) ≤ 4 / 3) areaPositive.le
  refine ⟨areaPositive, linearPositive, decayPositive, ?_⟩
  change (2 / W.first) ^ 2 ≤ longWindowAreaCap W * r009FrozenPoissonDecay W
  exact squaredUpper.trans ((show (2 / 14.9 : ℝ) ^ 2 ≤ (1 / 50) * (4 / 3) by norm_num).trans productLower)

/-- The frozen first-range envelope supplies all analytic envelope inputs to the fourth-moment bound. -/
theorem r009FrozenPoissonEnvelope_first_integrals {start : ℝ}
    (startLower : 4.45 / 52 ≤ start) (startUpper : start ≤ 0.3) :
    let W := r009FirstLongWindow 42.83 start le_rfl startUpper
    let E := r009FrozenPoissonEnvelope W
    Measurable E ∧ (∀ x, 0 ≤ E x) ∧ Integrable E ∧
    Integrable (fun x => E x * (0.2 + log (4 + |x|))) ∧
    poissonEnvelopeMass E = (2 * (2 / W.first) +
      (2 / W.first) * log (longWindowAreaCap W * r009FrozenPoissonDecay W / (2 / W.first) ^ 2)) / π ∧
    0 < poissonEnvelopeMass E ∧
    poissonEnvelopeCharge E 0 (longWindowFrozenCharge W) ≤ longWindowFrozenCharge W +
      poissonEnvelopeMass E * (0.2 + log (4 + r009FrozenPoissonDecay W / (2 / W.first))) + (2 / W.first) / π := by
  let W := r009FirstLongWindow 42.83 start le_rfl startUpper
  obtain ⟨area, linear, quadratic, separated⟩ := r009FrozenPoissonEnvelope_first_parameters startLower startUpper
  exact ⟨poissonThreeBranchEnvelope_measurable _ _ _,
    poissonThreeBranchEnvelope_nonneg area.le linear.le quadratic.le,
    poissonThreeBranchEnvelope_integrals area linear quadratic separated (longWindowFrozenCharge W)⟩

/-- The actual first-range column satisfies the pointwise input of the fourth-moment theorem. -/
theorem ofReal_prime_bound_first_r009_frozen_envelope [GeneralizedRiemannHypothesis] {f N : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {length start : ℝ} (lower : 42.83 ≤ length) (startLower : 4.45 / 52 ≤ start)
    (startUpper : start ≤ 0.3) (cutoffPositive : 0 < N) (cutoff : length ≤ log N) (height : ℝ) :
    let frozen := r009FirstLongWindow 42.83 start le_rfl startUpper
    let actual := r009FirstLongWindow length start lower startUpper
    ENNReal.ofReal ‖actual.primeColumn χ N height‖ ≤ ENNReal.ofReal (longWindowFrozenCharge frozen) +
      dirichletZeroEnvelope conductor primitive (r009FrozenPoissonEnvelope frozen) height := by
  let frozen := r009FirstLongWindow 42.83 start le_rfl startUpper
  have physical := prime_bound_first_r009_physical χ conductor primitive lower startLower startUpper
    cutoffPositive cutoff height
  have bounded := ofReal_le_dirichlet_zeroColumn conductor primitive
    (longWindowTransformEnvelope_nonneg frozen) (longWindowFrozenCharge_nonneg frozen) physical
  refine bounded.trans (add_le_add le_rfl ?_)
  change dirichletZeroEnvelope conductor primitive (longWindowTransformEnvelope frozen) height ≤
    dirichletZeroEnvelope conductor primitive (r009FrozenPoissonEnvelope frozen) height
  unfold dirichletZeroEnvelope
  refine ENNReal.tsum_le_tsum fun ρ => mul_le_mul_of_nonneg_left ?_ zero_le
  exact ENNReal.ofReal_le_ofReal (longWindowTransformEnvelope_le_r009FrozenPoissonEnvelope frozen _)

#print axioms poissonThreeBranchEnvelope_integrals
#print axioms longWindowTransformEnvelope_le_r009FrozenPoissonEnvelope
#print axioms r009FrozenPoissonEnvelope_first_parameters
#print axioms r009FrozenPoissonEnvelope_first_integrals
#print axioms ofReal_prime_bound_first_r009_frozen_envelope

end

end ChenSections.MiddleRevised
