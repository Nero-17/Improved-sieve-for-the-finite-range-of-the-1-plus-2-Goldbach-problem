import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Real Set

namespace ChenSections.MiddleRevised

/-- The numerical margin at the endpoints of the tight central row after
the Schoenfeld handoff. -/
theorem centralHandoff_endpoints {ordinaryLeft ordinaryRight switchedLeft switchedRight : ℝ}
    (ordinaryLeftBound : 0.2043382371 - 0.000012597 ≤ ordinaryLeft)
    (ordinaryRightBound : 0.2029462231 - 0.000012597 ≤ ordinaryRight)
    (switchedLeftBound : switchedLeft ≤ 0.2037621721 + 0.00005011)
    (switchedRightBound : switchedRight ≤ 0.2027218061 + 0.00005011) :
    0.00016171 ≤ ordinaryLeft - switchedLeft ∧
      0.00016171 ≤ ordinaryRight - switchedRight := by
  constructor <;> linarith only [ordinaryLeftBound, ordinaryRightBound, switchedLeftBound, switchedRightBound]

/-- A pair of endpoints certifies the tight central row, with concavity in the
logarithmic coordinate for the margin divided by the length. -/
theorem centralHandoff_margin_of_concave {ordinary switched : ℝ → ℝ} {length : ℝ}
    (lower : 100.5 ≤ length) (upper : length ≤ 105)
    (concavity : ConcaveOn ℝ (Icc (log 100.5) (log 105))
      (fun t => (ordinary (exp t) - switched (exp t) - 0.00016171) / exp t))
    (ordinaryLeftBound : 0.2043382371 - 0.000012597 ≤ ordinary 100.5)
    (ordinaryRightBound : 0.2029462231 - 0.000012597 ≤ ordinary 105)
    (switchedLeftBound : switched 100.5 ≤ 0.2037621721 + 0.00005011)
    (switchedRightBound : switched 105 ≤ 0.2027218061 + 0.00005011) :
    0.00016171 ≤ ordinary length - switched length := by
  have lengthPositive : 0 < length := by linarith
  have lengthLower := Real.log_le_log (by norm_num : (0 : ℝ) < 100.5) lower
  have lengthUpper := Real.log_le_log lengthPositive upper
  have logOrdered : log (100.5 : ℝ) < log 105 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  let firstWeight := (log 105 - log length) / (log (105 : ℝ) - log 100.5)
  let secondWeight := (log length - log 100.5) / (log (105 : ℝ) - log 100.5)
  have firstNonnegative : 0 ≤ firstWeight :=
    div_nonneg (sub_nonneg.mpr lengthUpper) (sub_nonneg.mpr logOrdered.le)
  have secondNonnegative : 0 ≤ secondWeight :=
    div_nonneg (sub_nonneg.mpr lengthLower) (sub_nonneg.mpr logOrdered.le)
  have weightSum : firstWeight + secondWeight = 1 := by
    dsimp [firstWeight, secondWeight]
    rw [← add_div]
    convert div_self (sub_ne_zero.mpr logOrdered.ne') using 1
    ring
  have logWeight : firstWeight * log 100.5 + secondWeight * log 105 = log length := by
    dsimp [firstWeight, secondWeight]
    field_simp [(sub_pos.mpr logOrdered).ne']
    ring
  have atEnds := centralHandoff_endpoints ordinaryLeftBound ordinaryRightBound switchedLeftBound switchedRightBound
  have firstGap : 0 ≤ (ordinary 100.5 - switched 100.5 - 0.00016171) / 100.5 :=
    div_nonneg (sub_nonneg.mpr atEnds.1) (by norm_num)
  have secondGap : 0 ≤ (ordinary 105 - switched 105 - 0.00016171) / 105 :=
    div_nonneg (sub_nonneg.mpr atEnds.2) (by norm_num)
  have interior := concavity.2
    (show log (100.5 : ℝ) ∈ Icc (log 100.5) (log 105) from ⟨le_rfl, logOrdered.le⟩)
    (show log (105 : ℝ) ∈ Icc (log 100.5) (log 105) from ⟨logOrdered.le, le_rfl⟩)
    firstNonnegative secondNonnegative weightSum
  simp only [smul_eq_mul, logWeight, exp_log (by norm_num : (0 : ℝ) < 100.5),
    exp_log (by norm_num : (0 : ℝ) < 105), exp_log lengthPositive] at interior
  have gap := (add_nonneg (mul_nonneg firstNonnegative firstGap)
    (mul_nonneg secondNonnegative secondGap)).trans interior
  exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ lengthPositive).mp gap)

private noncomputable def centralSwitchedSlope : ℝ := (0.2037621721 - 0.2027218061) / (105 - 100.5)

/-- The actual endpoint chord of the central switched estimate, including
the uniform correction for the long reciprocal columns. -/
noncomputable def centralHandoffSwitchedChord (length : ℝ) : ℝ :=
  0.2037621721 + 0.00005011 - centralSwitchedSlope * (length - 100.5)

theorem centralHandoffSwitchedChord_eq_weighted (length : ℝ) :
    centralHandoffSwitchedChord length =
      ((105 - length) / 4.5) * (0.2037621721 + 0.00005011) +
      ((length - 100.5) / 4.5) * (0.2027218061 + 0.00005011) := by
  unfold centralHandoffSwitchedChord centralSwitchedSlope
  ring

private theorem centralSwitchedChord_convex_normalized :
    ConvexOn ℝ (Icc (log 100.5) (log 105))
      (fun x => (centralHandoffSwitchedChord (exp x) + 0.00016171) / exp x) := by
  let intercept : ℝ := 0.2037621721 + 0.00005011 + centralSwitchedSlope * 100.5 + 0.00016171
  have interceptNonnegative : 0 ≤ intercept := by norm_num [intercept, centralSwitchedSlope]
  have formula :
      (fun x : ℝ => (centralHandoffSwitchedChord (exp x) + 0.00016171) / exp x) =
        fun x => intercept * exp (-x) - centralSwitchedSlope := by
    funext x
    unfold centralHandoffSwitchedChord
    rw [exp_neg]
    dsimp only [intercept]
    field_simp [(exp_pos x).ne']
    ring
  rw [formula]
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ firstWeight secondWeight firstNonnegative secondNonnegative weights
  have exponentialBound := convexOn_exp.2
    (show -x ∈ (Set.univ : Set ℝ) from mem_univ _)
    (show -y ∈ (Set.univ : Set ℝ) from mem_univ _)
    firstNonnegative secondNonnegative weights
  simp only [smul_eq_mul, mul_neg, ← neg_add] at exponentialBound
  simp only [smul_eq_mul]
  calc
    _ ≤ intercept * (firstWeight * exp (-x) + secondWeight * exp (-y)) - centralSwitchedSlope :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left exponentialBound interceptNonnegative) _
    _ = _ := by
      have slopeWeighted : (firstWeight + secondWeight) * centralSwitchedSlope = centralSwitchedSlope := by
        rw [weights, one_mul]
      linear_combination slopeWeighted

/-- In the tight row, the manuscript's ordinary logarithmic concavity and a
pointwise switched chord suffice. Convexity of the normalized switched chord
is supplied here using its actual printed coefficients. -/
theorem centralHandoff_margin_of_chord {ordinary switched : ℝ → ℝ} {length : ℝ}
    (lower : 100.5 ≤ length) (upper : length ≤ 105)
    (ordinaryConcavity : ConcaveOn ℝ (Icc (log 100.5) (log 105))
      (fun t => ordinary (exp t) / exp t))
    (ordinaryLeftBound : 0.2043382371 - 0.000012597 ≤ ordinary 100.5)
    (ordinaryRightBound : 0.2029462231 - 0.000012597 ≤ ordinary 105)
    (switchedBound : switched length ≤ centralHandoffSwitchedChord length) :
    0.00016171 ≤ ordinary length - switched length := by
  have combined :
      ConcaveOn ℝ (Icc (log 100.5) (log 105))
        (fun t => (ordinary (exp t) - centralHandoffSwitchedChord (exp t) - 0.00016171) / exp t) := by
    have normalForm :
        (fun t : ℝ => (ordinary (exp t) - centralHandoffSwitchedChord (exp t) - 0.00016171) / exp t) =
          (fun t => ordinary (exp t) / exp t) -
            (fun t => (centralHandoffSwitchedChord (exp t) + 0.00016171) / exp t) := by
      funext t
      change _ = ordinary (exp t) / exp t - (centralHandoffSwitchedChord (exp t) + 0.00016171) / exp t
      ring
    rw [normalForm]
    exact ordinaryConcavity.sub centralSwitchedChord_convex_normalized
  have atChord := centralHandoff_margin_of_concave lower upper combined ordinaryLeftBound ordinaryRightBound
    (by norm_num [centralHandoffSwitchedChord, centralSwitchedSlope])
    (by norm_num [centralHandoffSwitchedChord, centralSwitchedSlope])
  exact atChord.trans (sub_le_sub_left switchedBound _)

#print axioms centralHandoff_endpoints
#print axioms centralHandoff_margin_of_concave
#print axioms centralHandoff_margin_of_chord

end ChenSections.MiddleRevised
