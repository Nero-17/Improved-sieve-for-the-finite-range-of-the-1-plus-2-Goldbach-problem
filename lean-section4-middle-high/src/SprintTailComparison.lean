import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

namespace UnifiedSievePilot

noncomputable section

/-- The degree-five Taylor polynomial used for the upper-range denominators. -/
def sprintTailTaylor (x : ℝ) : ℝ :=
  1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120

theorem sprintTailTaylor_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < sprintTailTaylor x := by
  unfold sprintTailTaylor
  positivity

private theorem sprintTailTaylor_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    sprintTailTaylor x ≤ sprintTailTaylor y := by
  unfold sprintTailTaylor
  gcongr <;> assumption

theorem sprintTailTaylor_le_exp {x : ℝ} (hx : 0 ≤ x) :
    sprintTailTaylor x ≤ Real.exp x := by
  have series := Real.sum_le_exp_of_nonneg hx 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  convert series using 1 <;> unfold sprintTailTaylor <;> ring

private theorem sprintTail_scaledTaylor_pos {length rate start : ℝ} (rateNonneg : 0 ≤ rate)
    (lengthGeStart : start ≤ length) :
    0 < sprintTailTaylor (rate * (length - start)) :=
  sprintTailTaylor_pos (mul_nonneg rateNonneg (sub_nonneg.mpr lengthGeStart))

private theorem sprintTail_scaledTaylor_mono {x y rate start : ℝ} (rateNonneg : 0 ≤ rate)
    (xGeStart : start ≤ x) (ordered : x ≤ y) :
    sprintTailTaylor (rate * (x - start)) ≤ sprintTailTaylor (rate * (y - start)) :=
  sprintTailTaylor_mono (mul_nonneg rateNonneg (sub_nonneg.mpr xGeStart))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ordered start) rateNonneg)

private theorem sprintTail_div_by_nondec {numerator first second : ℝ}
    (numeratorNonneg : 0 ≤ numerator) (firstPos : 0 < first) (ordered : first ≤ second) :
    numerator / second ≤ numerator / first := by
  apply (div_le_div_iff₀ (firstPos.trans_le ordered) firstPos).mpr
  exact mul_le_mul_of_nonneg_left ordered numeratorNonneg

/-- Radial part of the rational switched upper bound. -/
def sprintTailRadial (length : ℝ) : ℝ :=
  (1.78108 * (3 / 32)) * ((0.27629 * length - 1.345) /
    ((1 - 0.000222) * (0.2375 * length - 1.465)))

theorem sprintTailRadial_antitone {x y : ℝ}
    (xGe90 : 90 ≤ x) (ordered : x ≤ y) : sprintTailRadial y ≤ sprintTailRadial x := by
  have firstPos : 0 < (1 - 0.000222 : ℝ) * (0.2375 * x - 1.465) :=
    mul_pos (by norm_num) (by linarith only [xGe90])
  have secondPos : 0 < (1 - 0.000222 : ℝ) * (0.2375 * y - 1.465) :=
    mul_pos (by norm_num) (by linarith only [xGe90, ordered])
  unfold sprintTailRadial
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (div_le_div_iff₀ secondPos firstPos).mpr
  nlinarith only [ordered]

/-- The rationalized switched upper bound S₅ in the paper. -/
def sprintTailSwitchedUpper (length : ℝ) : ℝ :=
  sprintTailRadial length + 0.000046382 +
    (0.001193 * 90) / (length * sprintTailTaylor ((3 / 64) * (length - 90))) +
    0.004671 / sprintTailTaylor (0.0141 * (length - 90)) +
    0.005212 / sprintTailTaylor (0.105 * (length - 90))

/-- The switched bound decreases term by term, including the radial ratio. -/
theorem sprintTailSwitchedUpper_antitone : AntitoneOn sprintTailSwitchedUpper (Set.Ici 90) := by
  intro x xGe90 y _ ordered
  change 90 ≤ x at xGe90
  have xPos : 0 < x := by linarith only [xGe90]
  have firstPos := sprintTail_scaledTaylor_pos (by norm_num : (0 : ℝ) ≤ 3 / 64) xGe90
  have firstOrdered := sprintTail_scaledTaylor_mono (by norm_num : (0 : ℝ) ≤ 3 / 64)
    xGe90 ordered
  have first := sprintTail_div_by_nondec (by norm_num : (0 : ℝ) ≤ 0.001193 * 90)
    (mul_pos xPos firstPos) (mul_le_mul ordered firstOrdered firstPos.le (xPos.trans_le ordered).le)
  have middle := sprintTail_div_by_nondec (by norm_num : (0 : ℝ) ≤ 0.004671)
    (sprintTail_scaledTaylor_pos (by norm_num : (0 : ℝ) ≤ 0.0141) xGe90)
    (sprintTail_scaledTaylor_mono (by norm_num : (0 : ℝ) ≤ 0.0141) xGe90 ordered)
  have last := sprintTail_div_by_nondec (by norm_num : (0 : ℝ) ≤ 0.005212)
    (sprintTail_scaledTaylor_pos (by norm_num : (0 : ℝ) ≤ 0.105) xGe90)
    (sprintTail_scaledTaylor_mono (by norm_num : (0 : ℝ) ≤ 0.105) xGe90 ordered)
  unfold sprintTailSwitchedUpper
  linarith only [sprintTailRadial_antitone xGe90 ordered, first, middle, last]

/-- Rational upper bound for the ordinary distribution deduction. -/
def sprintTailDistributionUpper (length : ℝ) : ℝ :=
  1.214 / (length * sprintTailTaylor (0.0015 * (length - 108)))

theorem sprintTailDistributionUpper_antitone :
    AntitoneOn sprintTailDistributionUpper (Set.Ici 108) := by
  intro x xGe108 y _ ordered
  change 108 ≤ x at xGe108
  have xPos : 0 < x := by linarith only [xGe108]
  have taylorPos := sprintTail_scaledTaylor_pos (by norm_num : (0 : ℝ) ≤ 0.0015) xGe108
  have taylorOrdered :=
    sprintTail_scaledTaylor_mono (by norm_num : (0 : ℝ) ≤ 0.0015) xGe108 ordered
  unfold sprintTailDistributionUpper
  exact sprintTail_div_by_nondec (by norm_num)
    (mul_pos xPos taylorPos)
    (mul_le_mul ordered taylorOrdered taylorPos.le (xPos.trans_le ordered).le)

/-- The switched bound before replacing exponential decay by rational tails. -/
def sprintTailSwitchedExponential (length : ℝ) : ℝ :=
  sprintTailRadial length + 0.000046382 +
    (0.001193 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) +
    0.004671 / Real.exp (0.0141 * (length - 90)) +
    0.005212 / Real.exp (0.105 * (length - 90))

theorem sprintTailSwitchedExponential_le {length : ℝ} (lengthGe90 : 90 ≤ length) :
    sprintTailSwitchedExponential length ≤ sprintTailSwitchedUpper length := by
  have lengthPos : 0 < length := by linarith only [lengthGe90]
  have firstNonneg : 0 ≤ (3 / 64) * (length - 90) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr lengthGe90)
  have first := sprintTail_div_by_nondec (by norm_num : (0 : ℝ) ≤ 0.001193 * 90)
    (mul_pos lengthPos (sprintTailTaylor_pos firstNonneg))
    (mul_le_mul_of_nonneg_left (sprintTailTaylor_le_exp firstNonneg) lengthPos.le)
  have middleNonneg : 0 ≤ 0.0141 * (length - 90) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr lengthGe90)
  have middle := sprintTail_div_by_nondec (by norm_num : (0 : ℝ) ≤ 0.004671)
    (sprintTailTaylor_pos middleNonneg) (sprintTailTaylor_le_exp middleNonneg)
  have lastNonneg : 0 ≤ 0.105 * (length - 90) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr lengthGe90)
  have last := sprintTail_div_by_nondec (by norm_num : (0 : ℝ) ≤ 0.005212)
    (sprintTailTaylor_pos lastNonneg) (sprintTailTaylor_le_exp lastNonneg)
  unfold sprintTailSwitchedExponential sprintTailSwitchedUpper
  linarith only [first, middle, last]

theorem sprintTailDistributionExponential_le {length : ℝ} (lengthGe108 : 108 ≤ length) :
    1.214 * Real.exp (-(0.0015 * (length - 108))) / length ≤
      sprintTailDistributionUpper length := by
  have lengthPos : 0 < length := by linarith only [lengthGe108]
  have argumentNonneg : 0 ≤ 0.0015 * (length - 108) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr lengthGe108)
  rw [Real.exp_neg]
  calc
    _ = 1.214 / (length * Real.exp (0.0015 * (length - 108))) := by
      field_simp [lengthPos.ne', (Real.exp_pos _).ne']
    _ ≤ _ := sprintTail_div_by_nondec (by norm_num)
      (mul_pos lengthPos (sprintTailTaylor_pos argumentNonneg))
      (mul_le_mul_of_nonneg_left (sprintTailTaylor_le_exp argumentNonneg) lengthPos.le)

/-- The lower bound for the difference between the ordinary and switched prices. -/
def sprintTailMargin (length : ℝ) : ℝ :=
  0.1992602454 - sprintTailDistributionUpper length - sprintTailSwitchedUpper length

theorem sprintTailMargin_at_280 : (0.00031064 : ℝ) < sprintTailMargin 280 := by
  norm_num [sprintTailMargin, sprintTailDistributionUpper, sprintTailSwitchedUpper,
    sprintTailRadial, sprintTailTaylor]

theorem sprintTailMargin_gt {length : ℝ} (lengthGe280 : 280 ≤ length) :
    (0.00031064 : ℝ) < sprintTailMargin length := by
  refine sprintTailMargin_at_280.trans_le ?_
  have distribution := sprintTailDistributionUpper_antitone
    (show (280 : ℝ) ∈ Set.Ici 108 by norm_num)
    (show length ∈ Set.Ici 108 by change 108 ≤ length; linarith only [lengthGe280])
    lengthGe280
  have switched := sprintTailSwitchedUpper_antitone
    (show (280 : ℝ) ∈ Set.Ici 90 by norm_num)
    (show length ∈ Set.Ici 90 by change 90 ≤ length; linarith only [lengthGe280])
    lengthGe280
  unfold sprintTailMargin
  linarith only [distribution, switched]

theorem sprintTailSwitchedUpper_lt_21_hundredths {length : ℝ} (lengthGe90 : 90 ≤ length) :
    sprintTailSwitchedUpper length < (0.21 : ℝ) := by
  have h := sprintTailSwitchedUpper_antitone (show (90 : ℝ) ∈ Set.Ici 90 by norm_num)
    (show length ∈ Set.Ici 90 from lengthGe90) lengthGe90
  exact h.trans_lt (by
    norm_num [sprintTailSwitchedUpper, sprintTailRadial, sprintTailTaylor])

theorem sprintTailSwitchedUpper_lt_refund {length : ℝ} (lengthGe90 : 90 ≤ length) :
    sprintTailSwitchedUpper length < (2 / 5 : ℝ) := by
  exact (sprintTailSwitchedUpper_lt_21_hundredths lengthGe90).trans (by norm_num)

#print axioms sprintTailMargin_gt
#print axioms sprintTailSwitchedUpper_lt_refund

end

end UnifiedSievePilot
