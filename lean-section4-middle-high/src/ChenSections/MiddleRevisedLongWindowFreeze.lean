import ChenSections.MiddleRevisedLongWindowFees
import ChenSections.MiddleRevisedPoissonHeight

namespace ChenSections.MiddleRevised

open Real MeasureTheory Section4Spectrum Section4Spectrum.Window Zeta23 Zeta23.ThmE

noncomputable section

private theorem endpointError_le_of_le {c left right : ℝ} (coefficient : 0 ≤ c)
    (positive : 0 < left) (ordered : left ≤ right) :
    Section4Windows.endpointError c right ≤ Section4Windows.endpointError c left := by
  unfold Section4Windows.endpointError
  apply div_le_div₀ (by positivity) _ positive ordered
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) coefficient)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))

private theorem exponentFee_le_of_le {frozen actual : ℝ} (ordered : frozen ≤ actual)
    {k : ℕ} (degree : 3 ≤ k) : exponentFee actual k ≤ exponentFee frozen k := by
  have degreeReal : (3 : ℝ) ≤ k := by exact_mod_cast degree
  have startOrdered : max (frozen / (k : ℝ)) (log 2) ≤ max (actual / (k : ℝ)) (log 2) :=
    max_le_max (div_le_div_of_nonneg_right ordered (Nat.cast_nonneg _)) le_rfl
  unfold exponentFee
  dsimp only
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by linarith))
  · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left startOrdered (by linarith))
  · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left startOrdered (by linarith))

theorem primePowerFee_le_frozen {frozen actual : Window}
    (leftOrdered : frozen.left ≤ actual.left) (rightOrdered : frozen.right ≤ actual.right)
    (ratio : actual.right / actual.left ≤ frozen.right / frozen.left) :
    actual.primePowerFee ≤ frozen.primePowerFee := by
  have actualRightPositive := actual.positive.trans
    (actual.lower.trans_le (actual.plateau.trans actual.upper.le))
  have logarithm := log_le_log (div_pos actualRightPositive actual.positive) ratio
  have leftFee := endpointError_le_of_le (by norm_num : (0 : ℝ) ≤ 0.44)
    (by linarith [frozen.positive] : 0 < frozen.left / 2) (by linarith : frozen.left / 2 ≤ actual.left / 2)
  have rightFee := endpointError_le_of_le (by norm_num : (0 : ℝ) ≤ 0.48)
    (by linarith [frozen.positive, frozen.lower, frozen.plateau, frozen.upper] : 0 < frozen.right / 2)
    (by linarith : frozen.right / 2 ≤ actual.right / 2)
  unfold primePowerFee
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right
    (add_le_add (add_le_add logarithm leftFee) rightFee) (by norm_num))
    (Finset.sum_le_sum fun j _ => exponentFee_le_of_le leftOrdered (show 3 ≤ j + 3 by omega))) le_rfl

def longWindowSecondDecayCap (W : Window) : ℝ :=
  2 / ((W.first - W.left) * W.left) + 2 / W.first^2 + 2 / ((W.right - W.last) * W.last)

theorem longWindowCaps_le_frozen {frozen actual : Window}
    (leftOrdered : frozen.left ≤ actual.left) (lastOrdered : frozen.last ≤ actual.last)
    (lowerRamp : actual.first - actual.left = frozen.first - frozen.left)
    (upperRamp : actual.right - actual.last = frozen.right - frozen.last)
    (plateauRatio : actual.last / actual.first ≤ frozen.last / frozen.first) :
    longWindowAreaCap actual ≤ longWindowAreaCap frozen ∧
      2 / actual.first ≤ 2 / frozen.first ∧
      longWindowSecondDecayCap actual ≤ longWindowSecondDecayCap frozen := by
  have firstOrdered : frozen.first ≤ actual.first := by linarith only [leftOrdered, lowerRamp]
  have frozenFirstPositive := frozen.positive.trans frozen.lower
  have actualFirstPositive := actual.positive.trans actual.lower
  have frozenLastPositive := frozenFirstPositive.trans_le frozen.plateau
  have actualLastPositive := actualFirstPositive.trans_le actual.plateau
  have lowerPositive := sub_pos.mpr frozen.lower
  have upperPositive := sub_pos.mpr frozen.upper
  refine ⟨?_, div_le_div_of_nonneg_left (by norm_num) frozenFirstPositive firstOrdered, ?_⟩
  · unfold longWindowAreaCap
    rw [lowerRamp, upperRamp]
    exact add_le_add (add_le_add (log_le_log (div_pos actualLastPositive actualFirstPositive) plateauRatio)
      (div_le_div_of_nonneg_left lowerPositive.le (mul_pos (by norm_num) frozen.positive)
        (mul_le_mul_of_nonneg_left leftOrdered (by norm_num))))
      (div_le_div_of_nonneg_left upperPositive.le (mul_pos (by norm_num) frozenLastPositive)
        (mul_le_mul_of_nonneg_left lastOrdered (by norm_num)))
  · unfold longWindowSecondDecayCap
    rw [lowerRamp, upperRamp]
    exact add_le_add (add_le_add
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos lowerPositive frozen.positive)
        (mul_le_mul_of_nonneg_left leftOrdered lowerPositive.le))
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos frozenFirstPositive)
        (pow_le_pow_left₀ frozenFirstPositive.le firstOrdered 2)))
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos upperPositive frozenLastPositive)
        (mul_le_mul_of_nonneg_left lastOrdered upperPositive.le))

theorem longWindowTransformEnvelope_le_frozen {frozen actual : Window}
    (leftOrdered : frozen.left ≤ actual.left) (lastOrdered : frozen.last ≤ actual.last)
    (lowerRamp : actual.first - actual.left = frozen.first - frozen.left)
    (upperRamp : actual.right - actual.last = frozen.right - frozen.last)
    (plateauRatio : actual.last / actual.first ≤ frozen.last / frozen.first) (height : ℝ) :
    longWindowTransformEnvelope actual height ≤ longWindowTransformEnvelope frozen height := by
  obtain ⟨area, first, second⟩ := longWindowCaps_le_frozen leftOrdered lastOrdered lowerRamp upperRamp plateauRatio
  by_cases zero : height = 0
  · simpa only [longWindowTransformEnvelope, ite_eq_left zero] using area
  simp only [longWindowTransformEnvelope, ite_eq_right zero]
  exact min_le_min area (min_le_min
    (div_le_div_of_nonneg_right first (abs_nonneg _)) (div_le_div_of_nonneg_right second (sq_nonneg _)))

theorem longWindowTransformEnvelope_nonneg (W : Window) (height : ℝ) :
    0 ≤ longWindowTransformEnvelope W height :=
  (norm_nonneg _).trans (transform_le_longWindowTransformEnvelope W height)

theorem longWindowTransformEnvelope_even (W : Window) : Function.Even (longWindowTransformEnvelope W) := by
  intro height
  simp [longWindowTransformEnvelope]

theorem longWindowTransformEnvelope_measurable (W : Window) : Measurable (longWindowTransformEnvelope W) := by
  have atZero : MeasurableSet {height : ℝ | height = 0} := measurableSet_singleton 0
  unfold longWindowTransformEnvelope
  exact Measurable.ite atZero measurable_const (by fun_prop)

private theorem longWindowAreaCap_nonneg (W : Window) : 0 ≤ longWindowAreaCap W :=
  (norm_nonneg (W.transform 0)).trans ((W.transform_area 0).trans (area_le_longWindowAreaCap W))

private theorem longWindowSecondDecayCap_nonneg (W : Window) : 0 ≤ longWindowSecondDecayCap W := by
  have firstPositive := W.positive.trans W.lower
  have lastPositive := firstPositive.trans_le W.plateau
  have lowerPositive := sub_pos.mpr W.lower
  have upperPositive := sub_pos.mpr W.upper
  unfold longWindowSecondDecayCap
  exact add_nonneg (add_nonneg (div_nonneg (by norm_num) (mul_nonneg lowerPositive.le W.positive.le))
    (div_nonneg (by norm_num) (sq_nonneg _)))
    (div_nonneg (by norm_num) (mul_nonneg upperPositive.le lastPositive.le))

private theorem longWindowEnvelope_le_poisson (W : Window) {width : ℝ} (widthPositive : 0 < width)
    (height : ℝ) : longWindowTransformEnvelope W height ≤
    ((width^2 * longWindowAreaCap W + longWindowSecondDecayCap W) / width) *
      (width / (width^2 + height^2)) := by
  have area : longWindowTransformEnvelope W height ≤ longWindowAreaCap W := by
    by_cases zero : height = 0
    · simp [longWindowTransformEnvelope, zero]
    · simp only [longWindowTransformEnvelope, ite_eq_right zero]
      exact min_le_left _ _
  have quadratic : longWindowTransformEnvelope W height * height^2 ≤ longWindowSecondDecayCap W := by
    by_cases zero : height = 0
    · simpa only [zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using longWindowSecondDecayCap_nonneg W
    · apply (le_div_iff₀ (sq_pos_of_ne_zero zero)).mp
      simp only [longWindowTransformEnvelope, ite_eq_right zero, longWindowSecondDecayCap]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have denominatorPositive : 0 < width^2 + height^2 := by positivity
  calc
    _ ≤ (width^2 * longWindowAreaCap W + longWindowSecondDecayCap W) / (width^2 + height^2) := by
      apply (le_div_iff₀ denominatorPositive).mpr
      rw [mul_add, mul_comm (longWindowTransformEnvelope W height) (width^2)]
      exact add_le_add (mul_le_mul_of_nonneg_left area (sq_nonneg _)) quadratic
    _ = _ := by
      field_simp [widthPositive.ne', denominatorPositive.ne']

theorem longWindowEnvelope_summable [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive) (W : Window) (height : ℝ) :
    let zeros := LZeros (LSeam_of conductor primitive)
    Summable (fun ρ : zeros.carrier => (zeros.mult ρ : ℝ) * longWindowTransformEnvelope W (height - ρ.val.im)) := by
  let zeros := LZeros (LSeam_of conductor primitive)
  let scale : ℝ := (((5 / 4 : ℝ)^2) * longWindowAreaCap W + longWindowSecondDecayCap W) / (5 / 4)
  have poisson := (poisson_height_bound χ conductor primitive (le_rfl : (5 / 4 : ℝ) ≤ 5 / 4) height).1
  apply Summable.of_nonneg_of_le (fun ρ : zeros.carrier =>
    mul_nonneg (Nat.cast_nonneg _) (longWindowTransformEnvelope_nonneg W _)) _ (poisson.mul_left scale)
  intro ρ
  have bound := longWindowEnvelope_le_poisson W (by norm_num : 0 < (5 / 4 : ℝ)) (height - ρ.val.im)
  rw [show (height - ρ.val.im)^2 = (ρ.val.im - height)^2 by ring] at bound
  exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans_eq (by dsimp only [scale]; ring)

def longWindowFrozenCharge (W : Window) : ℝ :=
  longWindowAreaCap W * exp (-W.left / 2) / (1 - exp (-2 * W.left)) + longWindowPrimePowerCap W

theorem longWindowFrozenCharge_nonneg (W : Window) : 0 ≤ longWindowFrozenCharge W := by
  have leftPositive := W.positive
  have ordered := W.lower.le.trans (W.plateau.trans W.upper.le)
  have rightPositive := leftPositive.trans_le ordered
  have logarithm : 0 ≤ log (W.right / W.left) := log_nonneg ((one_le_div leftPositive).mpr ordered)
  have denominator : 0 < 1 - exp (-2 * W.left) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have area := longWindowAreaCap_nonneg W
  unfold longWindowFrozenCharge longWindowPrimePowerCap
  positivity

private theorem arch_fee_le_frozen {frozen actual : Window} (leftOrdered : frozen.left ≤ actual.left)
    (area : longWindowAreaCap actual ≤ longWindowAreaCap frozen) :
    longWindowAreaCap actual * exp (-actual.left / 2) / (1 - exp (-2 * actual.left)) ≤
      longWindowAreaCap frozen * exp (-frozen.left / 2) / (1 - exp (-2 * frozen.left)) := by
  have areaNonneg := longWindowAreaCap_nonneg frozen
  have exponential : exp (-actual.left / 2) ≤ exp (-frozen.left / 2) := exp_le_exp.mpr (by linarith)
  have denominator : 0 < 1 - exp (-2 * frozen.left) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [frozen.positive]))
  have denominatorOrdered : 1 - exp (-2 * frozen.left) ≤ 1 - exp (-2 * actual.left) :=
    sub_le_sub_left (exp_le_exp.mpr (by linarith)) 1
  exact div_le_div₀ (by positivity) (mul_le_mul area exponential (exp_pos _).le areaNonneg)
    denominator denominatorOrdered

theorem prime_bound_of_frozen_window [GeneralizedRiemannHypothesis] {q N : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive) {frozen actual : Window}
    (height : ℝ) (cutoffPositive : 0 < N) (cutoff : actual.right ≤ log N)
    (leftOrdered : frozen.left ≤ actual.left) (lastOrdered : frozen.last ≤ actual.last)
    (lowerRamp : actual.first - actual.left = frozen.first - frozen.left)
    (upperRamp : actual.right - actual.last = frozen.right - frozen.last)
    (plateauRatio : actual.last / actual.first ≤ frozen.last / frozen.first)
    (supportRatio : actual.right / actual.left ≤ frozen.right / frozen.left)
    (lower : 14.8 ≤ frozen.left) (upper : frozen.left ≤ 15) (rightUpper : frozen.right ≤ 26) :
    let zeros := LZeros (LSeam_of conductor primitive)
    ‖actual.primeColumn χ N height‖ ≤ longWindowFrozenCharge frozen +
      ∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * longWindowTransformEnvelope frozen (height - ρ.val.im) := by
  let zeros := LZeros (LSeam_of conductor primitive)
  have rightOrdered : frozen.right ≤ actual.right := by linarith only [lastOrdered, upperRamp]
  have differences := (actual.prime_difference χ N height).trans (actual.prime_power_fee N (by linarith))
  rw [norm_sub_rev] at differences
  have powers := (primePowerFee_le_frozen leftOrdered rightOrdered supportRatio).trans
    (primePowerFee_le_first_r009_box frozen lower upper rightUpper)
  have main := mangoldt_bound_longWindowAreaCap actual χ conductor primitive height cutoffPositive cutoff
  have arch := arch_fee_le_frozen leftOrdered
    (longWindowCaps_le_frozen leftOrdered lastOrdered lowerRamp upperRamp plateauRatio).1
  let actualTerm (ρ : zeros.carrier) := (zeros.mult ρ : ℝ) * ‖actual.transform (ρ.val.im - height)‖
  let frozenTerm (ρ : zeros.carrier) := (zeros.mult ρ : ℝ) * longWindowTransformEnvelope frozen (height - ρ.val.im)
  have frozenSum : Summable frozenTerm := longWindowEnvelope_summable χ conductor primitive frozen height
  have term (ρ : zeros.carrier) : actualTerm ρ ≤ frozenTerm ρ := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (transform_le_longWindowTransformEnvelope actual _).trans
      ((longWindowTransformEnvelope_le_frozen leftOrdered lastOrdered lowerRamp upperRamp plateauRatio _).trans_eq ?_)
    rw [← neg_sub, longWindowTransformEnvelope_even frozen]
  have actualSum : Summable actualTerm := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) term frozenSum
  have zerosBound := actualSum.tsum_le_tsum term frozenSum
  change ‖actual.primeColumn χ N height‖ ≤ _ + ∑' ρ, frozenTerm ρ
  calc
    _ = ‖actual.mangoldtColumn χ N height + (actual.primeColumn χ N height - actual.mangoldtColumn χ N height)‖ := by
      congr 1
      ring
    _ ≤ (∑' ρ, actualTerm ρ) +
        longWindowAreaCap actual * exp (-actual.left / 2) / (1 - exp (-2 * actual.left)) +
        longWindowPrimePowerCap frozen := (norm_add_le _ _).trans (add_le_add main (differences.trans powers))
    _ ≤ _ := by
      unfold longWindowFrozenCharge
      linarith only [zerosBound, arch]

/-- The first-row window for a short-prime band with lower logarithmic fraction `start`. -/
def r009FirstLongWindow (length start : ℝ) (lower : 42.83 ≤ length) (startUpper : start ≤ 0.3) : Window where
  left := 0.35 * length - 0.1
  first := 0.35 * length
  last := (1 - 0.35 - start) * length + 0.1
  right := (1 - 0.35 - start) * length + 0.1 + 1
  positive := by linarith
  lower := by linarith
  plateau := by
    have product := mul_nonneg (sub_nonneg.mpr startUpper) (by linarith : 0 ≤ length)
    nlinarith only [product]
  upper := by linarith

theorem prime_bound_first_r009_physical [GeneralizedRiemannHypothesis] {q N : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    {length start : ℝ} (lower : 42.83 ≤ length) (startLower : 4.45 / 52 ≤ start)
    (startUpper : start ≤ 0.3) (cutoffPositive : 0 < N) (cutoff : length ≤ log N) (height : ℝ) :
    let frozen := r009FirstLongWindow 42.83 start le_rfl startUpper
    let actual := r009FirstLongWindow length start lower startUpper
    let zeros := LZeros (LSeam_of conductor primitive)
    ‖actual.primeColumn χ N height‖ ≤ longWindowFrozenCharge frozen +
      ∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * longWindowTransformEnvelope frozen (height - ρ.val.im) := by
  let frozen := r009FirstLongWindow 42.83 start le_rfl startUpper
  let actual := r009FirstLongWindow length start lower startUpper
  have slope : 0 ≤ 1 - 0.35 - start := by linarith
  have leftOrdered : frozen.left ≤ actual.left := by
    change (0.35 : ℝ) * 42.83 - 0.1 ≤ 0.35 * length - 0.1
    linarith
  have lastOrdered : frozen.last ≤ actual.last := by
    change (1 - 0.35 - start) * 42.83 + 0.1 ≤ (1 - 0.35 - start) * length + 0.1
    exact add_le_add (mul_le_mul_of_nonneg_left lower slope) le_rfl
  have lowerRamp : actual.first - actual.left = frozen.first - frozen.left := by
    change (0.35 : ℝ) * length - (0.35 * length - 0.1) = 0.35 * 42.83 - (0.35 * 42.83 - 0.1)
    ring
  have upperRamp : actual.right - actual.last = frozen.right - frozen.last := by
    change (1 - 0.35 - start) * length + 0.1 + 1 - ((1 - 0.35 - start) * length + 0.1) =
      (1 - 0.35 - start) * 42.83 + 0.1 + 1 - ((1 - 0.35 - start) * 42.83 + 0.1)
    ring
  have plateauRatio : actual.last / actual.first ≤ frozen.last / frozen.first := by
    apply (div_le_div_iff₀ (actual.positive.trans actual.lower) (frozen.positive.trans frozen.lower)).mpr
    change ((1 - 0.35 - start) * length + 0.1) * (0.35 * 42.83) ≤
      ((1 - 0.35 - start) * 42.83 + 0.1) * (0.35 * length)
    nlinarith only [lower]
  have supportRatio : actual.right / actual.left ≤ frozen.right / frozen.left := by
    apply (div_le_div_iff₀ actual.positive frozen.positive).mpr
    change ((1 - 0.35 - start) * length + 0.1 + 1) * (0.35 * 42.83 - 0.1) ≤
      ((1 - 0.35 - start) * 42.83 + 0.1 + 1) * (0.35 * length - 0.1)
    have product := mul_nonneg (sub_nonneg.mpr lower) slope
    nlinarith only [lower, product]
  have actualCutoff : actual.right ≤ length := by
    change (1 - 0.35 - start) * length + 0.1 + 1 ≤ length
    have product := mul_nonneg (by linarith : 0 ≤ start) (by linarith : 0 ≤ length)
    nlinarith only [lower, product]
  have frozenLower : 14.8 ≤ frozen.left := by
    change (14.8 : ℝ) ≤ 0.35 * 42.83 - 0.1
    norm_num
  have frozenUpper : frozen.left ≤ 15 := by
    change (0.35 : ℝ) * 42.83 - 0.1 ≤ 15
    norm_num
  have frozenRight : frozen.right ≤ 26 := by
    change (1 - 0.35 - start) * 42.83 + 0.1 + 1 ≤ 26
    linarith only [startLower]
  exact prime_bound_of_frozen_window χ conductor primitive height cutoffPositive (actualCutoff.trans cutoff)
    leftOrdered lastOrdered lowerRamp upperRamp plateauRatio supportRatio frozenLower frozenUpper frozenRight

#print axioms primePowerFee_le_frozen
#print axioms longWindowCaps_le_frozen
#print axioms longWindowTransformEnvelope_le_frozen
#print axioms longWindowTransformEnvelope_nonneg
#print axioms longWindowTransformEnvelope_even
#print axioms longWindowTransformEnvelope_measurable
#print axioms longWindowEnvelope_summable
#print axioms longWindowFrozenCharge_nonneg
#print axioms prime_bound_of_frozen_window
#print axioms prime_bound_first_r009_physical

end

end ChenSections.MiddleRevised
