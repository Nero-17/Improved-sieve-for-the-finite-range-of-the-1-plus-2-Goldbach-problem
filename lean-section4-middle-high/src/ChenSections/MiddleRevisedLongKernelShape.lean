import ChenSections.MiddleRevisedRadialMass
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology

namespace ChenSections.MiddleRevised

open Real Set

noncomputable section

private def quarticCorrection (length x : ℝ) : ℝ :=
  1 - (exp x + exp (2 * x) / 2 + exp (3 * x) / 3 + exp (4 * x) / 4) / length

private theorem quarticRadialDensity_reflected (length x : ℝ) :
    quarticRadialDensity length (-x) = exp (2 * x) * (1 - exp x) * quarticCorrection length x := by
  simp only [quarticRadialDensity, quarticCorrection, neg_mul_neg, neg_neg]
  have exponentialProduct : exp (2 * x) * exp x = exp (3 * x) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← exponentialProduct]
  ring

private theorem quarticCorrection_pos_and_le {length x : ℝ}
    (lengthLarge : 25 / 12 < length) (nonpositive : x ≤ 0) :
    0 < quarticCorrection length x ∧ quarticCorrection length x ≤ 1 := by
  have lengthPositive : 0 < length := by linarith
  have exponential_le (rate : ℝ) (rateNonnegative : 0 ≤ rate) : exp (rate * x) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos rateNonnegative nonpositive)
  have correctionNumerator :
      exp x + exp (2 * x) / 2 + exp (3 * x) / 3 + exp (4 * x) / 4 ≤ 25 / 12 := by
    linarith only [exp_le_one_iff.mpr nonpositive, exponential_le 2 (by norm_num),
      exponential_le 3 (by norm_num), exponential_le 4 (by norm_num)]
  unfold quarticCorrection
  exact ⟨sub_pos.mpr ((div_lt_one lengthPositive).mpr (correctionNumerator.trans_lt lengthLarge)),
    sub_le_self _ (by positivity)⟩

private theorem cubic_radial_bound {x : ℝ} (nonnegative : 0 ≤ x) :
    x ^ 2 * (1 - x) ≤ 4 / 27 := by
  have identity : 4 / 27 - x ^ 2 * (1 - x) = (x - 2 / 3) ^ 2 * (x + 1 / 3) := by ring
  have remainder : 0 ≤ (x - 2 / 3) ^ 2 * (x + 1 / 3) := by positivity
  exact sub_nonneg.mp (identity.symm ▸ remainder)

/-- The R009 radial weight at a fixed value of the remaining logarithmic coordinates. -/
def longColumnQuarticWeight (length center position : ℝ) : ℝ :=
  quarticRadialDensity length (max 0 (center - position))

theorem longColumnQuarticWeight_continuous (length center : ℝ) :
    Continuous (longColumnQuarticWeight length center) := by
  unfold longColumnQuarticWeight quarticRadialDensity
  fun_prop

theorem longColumnQuarticWeight_bounds {length center : ℝ} (lengthLarge : 25 / 12 < length)
    (position : ℝ) :
    0 ≤ longColumnQuarticWeight length center position ∧
      longColumnQuarticWeight length center position ≤ 4 / 27 := by
  let x : ℝ := -(max 0 (center - position))
  have nonpositive : x ≤ 0 := neg_nonpos.mpr (le_max_left _ _)
  have weight_eq : longColumnQuarticWeight length center position =
      exp (2 * x) * (1 - exp x) * quarticCorrection length x := by
    simpa only [x, neg_neg, longColumnQuarticWeight] using quarticRadialDensity_reflected length x
  rw [weight_eq]
  have baseNonnegative : 0 ≤ exp (2 * x) * (1 - exp x) :=
    mul_nonneg (exp_pos _).le (sub_nonneg.mpr (exp_le_one_iff.mpr nonpositive))
  have correction := quarticCorrection_pos_and_le lengthLarge nonpositive
  refine ⟨mul_nonneg baseNonnegative correction.1.le, ?_⟩
  have exponentialSquare : exp (2 * x) = exp x ^ 2 := by
    rw [pow_two, ← exp_add, two_mul]
  calc
    _ ≤ exp (2 * x) * (1 - exp x) := mul_le_of_le_one_right baseNonnegative correction.2
    _ = exp x ^ 2 * (1 - exp x) := by rw [exponentialSquare]
    _ ≤ _ := cubic_radial_bound (exp_pos _).le

private theorem convexOn_exp_mul (rate : ℝ) :
    ConvexOn ℝ (Iio (0 : ℝ)) (fun x => exp (rate * x)) := by
  refine ⟨convex_Iio _, ?_⟩
  intro x _ y _ a b aNonnegative bNonnegative sum
  change exp (rate * (a * x + b * y)) ≤ a * exp (rate * x) + b * exp (rate * y)
  rw [show rate * (a * x + b * y) = a * (rate * x) + b * (rate * y) by ring]
  exact convexOn_exp.2 (mem_univ (rate * x)) (mem_univ (rate * y)) aNonnegative bNonnegative sum

private theorem quarticCorrection_concaveOn {length : ℝ} (lengthPositive : 0 < length) :
    ConcaveOn ℝ (Iio (0 : ℝ)) (quarticCorrection length) := by
  have convexExponential : ConvexOn ℝ (Iio (0 : ℝ)) exp :=
    convexOn_exp.subset (subset_univ _) (convex_Iio _)
  have convexTerm (rate divisor : ℝ) (divisorNonnegative : 0 ≤ divisor) :
      ConvexOn ℝ (Iio (0 : ℝ)) (fun x => exp (rate * x) / divisor) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      ConvexOn.smul (inv_nonneg.mpr divisorNonnegative) (convexOn_exp_mul rate)
  have sum := ((convexExponential.add (convexTerm 2 2 (by norm_num))).add
    (convexTerm 3 3 (by norm_num))).add (convexTerm 4 4 (by norm_num))
  have scaled := ConvexOn.smul (inv_nonneg.mpr lengthPositive.le) sum
  convert (concaveOn_const (1 : ℝ) (convex_Iio (0 : ℝ))).sub scaled using 1
  funext x
  simp only [quarticCorrection, Pi.add_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem log_concaveOn_of_positive {f : ℝ → ℝ}
    (concave : ConcaveOn ℝ (Iio 0) f) (positive : ∀ x ∈ Iio 0, 0 < f x) :
    ConcaveOn ℝ (Iio 0) (fun x => log (f x)) := by
  refine ⟨concave.1, ?_⟩
  intro x xMember y yMember a b aNonnegative bNonnegative sum
  have positiveCombination : a • f x + b • f y ∈ Ioi (0 : ℝ) :=
    (convex_Ioi (0 : ℝ)) (positive x xMember) (positive y yMember) aNonnegative bNonnegative sum
  have pointMember := concave.1 xMember yMember aNonnegative bNonnegative sum
  exact (strictConcaveOn_log_Ioi.concaveOn.2 (positive x xMember) (positive y yMember)
    aNonnegative bNonnegative sum).trans (strictMonoOn_log.monotoneOn positiveCombination
      (positive _ pointMember) (concave.2 xMember yMember aNonnegative bNonnegative sum))

private theorem quarticRadialDensity_reflected_pos {length x : ℝ}
    (lengthLarge : 25 / 12 < length) (negative : x < 0) :
    0 < quarticRadialDensity length (-x) := by
  rw [quarticRadialDensity_reflected]
  exact mul_pos (mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr negative)))
    (quarticCorrection_pos_and_le lengthLarge negative.le).1

private theorem log_quarticRadialDensity_reflected {length x : ℝ}
    (lengthLarge : 25 / 12 < length) (negative : x < 0) :
    log (quarticRadialDensity length (-x)) =
      2 * x + log (1 - exp x) + log (quarticCorrection length x) := by
  have oneMinusPositive : 0 < 1 - exp x := sub_pos.mpr (exp_lt_one_iff.mpr negative)
  have correctionPositive := (quarticCorrection_pos_and_le lengthLarge negative.le).1
  rw [quarticRadialDensity_reflected,
    log_mul (mul_pos (exp_pos _) oneMinusPositive).ne' correctionPositive.ne',
    log_mul (exp_pos _).ne' oneMinusPositive.ne', log_exp]

private theorem quarticRadialDensity_log_concave {length : ℝ} (lengthLarge : 25 / 12 < length) :
    ConcaveOn ℝ (Iio (0 : ℝ)) (fun x => log (quarticRadialDensity length (-x))) := by
  have lengthPositive : 0 < length := by linarith
  have convexExponential : ConvexOn ℝ (Iio (0 : ℝ)) exp :=
    convexOn_exp.subset (subset_univ _) (convex_Iio _)
  have logOneMinus := log_concaveOn_of_positive
    ((concaveOn_const (1 : ℝ) (convex_Iio (0 : ℝ))).sub convexExponential)
    (fun _ member => sub_pos.mpr (exp_lt_one_iff.mpr member))
  have logCorrection := log_concaveOn_of_positive (quarticCorrection_concaveOn lengthPositive)
    (fun _ member => (quarticCorrection_pos_and_le lengthLarge member.le).1)
  have linear := ConcaveOn.smul (show (0 : ℝ) ≤ 2 by norm_num)
    (concaveOn_id (convex_Iio (0 : ℝ)))
  have sum := (linear.add logOneMinus).add logCorrection
  refine ⟨sum.1, ?_⟩
  intro x xMember y yMember a b aNonnegative bNonnegative weights
  have combinationMember : a • x + b • y ∈ Iio (0 : ℝ) :=
    sum.1 xMember yMember aNonnegative bNonnegative weights
  change a • log (quarticRadialDensity length (-x)) + b • log (quarticRadialDensity length (-y)) ≤
    log (quarticRadialDensity length (-(a • x + b • y)))
  rw [log_quarticRadialDensity_reflected lengthLarge xMember,
    log_quarticRadialDensity_reflected lengthLarge yMember,
    log_quarticRadialDensity_reflected (x := a • x + b • y) lengthLarge (show a • x + b • y < 0 from combinationMember)]
  simpa only [Pi.add_apply, Pi.sub_apply, smul_eq_mul, id_eq] using
    sum.2 xMember yMember aNonnegative bNonnegative weights

private theorem quarticRadialDensity_level_ordConnected {length height : ℝ}
    (lengthLarge : 25 / 12 < length) (heightPositive : 0 < height) :
    OrdConnected ({x | height ≤ quarticRadialDensity length (-x)} ∩ Iio 0) := by
  have level_eq : {x | height ≤ quarticRadialDensity length (-x)} ∩ Iio 0 =
      {x ∈ Iio (0 : ℝ) | log height ≤ log (quarticRadialDensity length (-x))} := by
    ext x
    constructor
    · intro member
      exact ⟨member.2, (log_le_log_iff heightPositive
        (quarticRadialDensity_reflected_pos lengthLarge member.2)).mpr member.1⟩
    · intro member
      exact ⟨(log_le_log_iff heightPositive
        (quarticRadialDensity_reflected_pos lengthLarge member.1)).mp member.2, member.1⟩
  rw [level_eq]
  exact ((quarticRadialDensity_log_concave lengthLarge).convex_ge (log height)).ordConnected

theorem longColumnQuarticWeight_level_ordConnected {length center height : ℝ}
    (lengthLarge : 25 / 12 < length) (heightPositive : 0 < height) :
    OrdConnected {position | height ≤ longColumnQuarticWeight length center position} := by
  have level_eq : {position | height ≤ longColumnQuarticWeight length center position} =
      (fun position => position - center) ⁻¹'
        ({x | height ≤ quarticRadialDensity length (-x)} ∩ Iio 0) := by
    ext position
    by_cases below : position < center
    · have nonnegative : 0 ≤ center - position := sub_nonneg.mpr below.le
      simp [longColumnQuarticWeight, max_eq_right nonnegative, neg_sub, below]
    · have nonpositive : center - position ≤ 0 := sub_nonpos.mpr (le_of_not_gt below)
      have weightZero : longColumnQuarticWeight length center position = 0 := by
        simp [longColumnQuarticWeight, max_eq_left nonpositive, quarticRadialDensity]
      simp [weightZero, not_le_of_gt heightPositive, le_of_not_gt below]
  rw [level_eq]
  exact (quarticRadialDensity_level_ordConnected lengthLarge heightPositive).preimage_mono
    (fun _ _ ordered => sub_le_sub_right ordered center)

#print axioms longColumnQuarticWeight_continuous
#print axioms longColumnQuarticWeight_bounds
#print axioms longColumnQuarticWeight_level_ordConnected

end

end ChenSections.MiddleRevised
