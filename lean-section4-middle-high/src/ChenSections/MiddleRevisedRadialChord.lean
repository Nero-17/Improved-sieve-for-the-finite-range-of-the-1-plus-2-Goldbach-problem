import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set

namespace ChenSections.MiddleRevised

noncomputable section

/-- The coefficient `C` in the radial chord bound. -/
def radialChordCorrection (D : ℝ → ℝ) (b₀ h : ℝ) : ℝ :=
  max 0 ((D 1 - D (1 - h)) / (2 * h) - (D 1 - b₀)) / (1 - h)

theorem radialChordCorrection_nonneg (D : ℝ → ℝ) (b₀ : ℝ) {h : ℝ} (cutoffLtOne : h < 1) :
    0 ≤ radialChordCorrection D b₀ h :=
  div_nonneg (le_max_left _ _) (sub_nonneg.mpr cutoffLtOne.le)

private theorem radial_pointwise_le_chord {B D : ℝ → ℝ} {b₀ h t : ℝ}
    (cutoffPos : 0 < h) (cutoffLtOne : h < 1) (baseline : B 1 ≤ b₀)
    (derivative : ∀ x ∈ Icc (1 - h) 1, HasDerivAt (fun y => y * B y) (D x) x)
    (concave : ConcaveOn ℝ (Icc (1 - h) 1) D) (tNonneg : 0 ≤ t) (tLeCutoff : t ≤ h) :
    B (1 - t) ≤ b₀ - (D 1 - b₀) * t + radialChordCorrection D b₀ h * t ^ 2 := by
  let halfSlope := (D 1 - D (1 - h)) / (2 * h)
  have leftEndpoint : (1 - h : ℝ) ∈ Icc (1 - h) 1 := ⟨le_rfl, by linarith⟩
  have rightEndpoint : (1 : ℝ) ∈ Icc (1 - h) 1 := ⟨leftEndpoint.2, le_rfl⟩
  have chord (x : ℝ) (inside : x ∈ Icc (1 - h) 1) :
      D 1 + 2 * halfSlope * (x - 1) ≤ D x := by
    have leftWeight := div_nonneg (sub_nonneg.mpr inside.2) cutoffPos.le
    have rightWeight := div_nonneg (sub_nonneg.mpr inside.1) cutoffPos.le
    have weightSum : (1 - x) / h + (x - (1 - h)) / h = 1 := by
      field_simp [cutoffPos.ne']
      ring
    have weightedPoint : (1 - x) / h * (1 - h) + (x - (1 - h)) / h * 1 = x := by
      field_simp [cutoffPos.ne']
      ring
    have lower := concave.2 leftEndpoint rightEndpoint leftWeight rightWeight weightSum
    simp only [smul_eq_mul, weightedPoint] at lower
    calc
      _ = (1 - x) / h * D (1 - h) + (x - (1 - h)) / h * D 1 := by
        dsimp [halfSlope]
        field_simp [cutoffPos.ne']
        ring
      _ ≤ _ := lower
  let chordPrimitive : ℝ → ℝ := fun x => D 1 * (x - 1) + halfSlope * (x - 1) ^ 2
  have derivativeDifference (x : ℝ) (inside : x ∈ Icc (1 - h) 1) :
      HasDerivAt (fun y => y * B y - chordPrimitive y)
        (D x - (D 1 + 2 * halfSlope * (x - 1))) x := by
    have shifted := (hasDerivAt_id' x).sub_const (1 : ℝ)
    have primitiveDerivative : HasDerivAt chordPrimitive (D 1 + 2 * halfSlope * (x - 1)) x := by
      convert (shifted.const_mul (D 1)).add ((shifted.pow 2).const_mul halfSlope) using 1
      simp
      ring
    exact (derivative x inside).sub primitiveDerivative
  have monotoneDifference : MonotoneOn (fun x => x * B x - chordPrimitive x) (Icc (1 - h) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x inside => (derivativeDifference x inside).continuousAt.continuousWithinAt
    · exact fun x inside =>
        (derivativeDifference x (interior_subset inside)).differentiableAt.differentiableWithinAt
    · intro x inside
      have insideClosed := interior_subset inside
      rw [(derivativeDifference x insideClosed).deriv]
      exact sub_nonneg.mpr (chord x insideClosed)
  have clippedInside : 1 - t ∈ Icc (1 - h) 1 :=
    ⟨sub_le_sub_left tLeCutoff 1, sub_le_self _ tNonneg⟩
  have monotoneBound := monotoneDifference clippedInside rightEndpoint clippedInside.2
  have numeratorBound : (1 - t) * B (1 - t) ≤ b₀ - D 1 * t + halfSlope * t ^ 2 := by
    dsimp [chordPrimitive] at monotoneBound
    norm_num at monotoneBound
    linarith only [monotoneBound, baseline]
  have correctionBound : halfSlope - (D 1 - b₀) ≤ (1 - t) * radialChordCorrection D b₀ h := by
    calc
      _ ≤ max 0 (halfSlope - (D 1 - b₀)) := le_max_right _ _
      _ = (1 - h) * radialChordCorrection D b₀ h := by
        dsimp [radialChordCorrection, halfSlope]
        field_simp [(sub_pos.mpr cutoffLtOne).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left tLeCutoff 1)
        (radialChordCorrection_nonneg D b₀ cutoffLtOne)
  have quadraticBound := mul_le_mul_of_nonneg_right correctionBound (sq_nonneg t)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr (tLeCutoff.trans_lt cutoffLtOne))).mp
  calc
    _ ≤ _ := numeratorBound
    _ ≤ _ := by linarith only [quadraticBound]

/-- The radial bound with the decay variable clipped at the cutoff `h`. -/
theorem radial_pointwise_le_clipped_chord {B D : ℝ → ℝ} {b₀ h L v : ℝ}
    (cutoffPos : 0 < h) (cutoffLtOne : h < 1) (lengthPos : 0 < L) (vNonneg : 0 ≤ v)
    (baseline : B 1 ≤ b₀)
    (derivative : ∀ x ∈ Icc (1 - h) 1, HasDerivAt (fun y => y * B y) (D x) x)
    (concave : ConcaveOn ℝ (Icc (1 - h) 1) D) (monotoneBelow : MonotoneOn B (Iic (1 - h))) :
    B (1 - v / L) ≤ b₀ - (D 1 - b₀) * min (v / L) h +
      radialChordCorrection D b₀ h * (min (v / L) h) ^ 2 := by
  refine le_trans ?_ (radial_pointwise_le_chord cutoffPos cutoffLtOne baseline derivative concave
    (le_min (div_nonneg vNonneg lengthPos.le) cutoffPos.le) (min_le_right _ _))
  rcases le_total (v / L) h with withinCutoff | beyondCutoff
  · simp only [min_eq_left withinCutoff, le_refl]
  · rw [min_eq_right beyondCutoff]
    have ordered := sub_le_sub_left beyondCutoff 1
    exact monotoneBelow (mem_Iic.mpr ordered) (mem_Iic.mpr le_rfl) ordered

/-- The endpoint enclosures used for the upper switch give `A > 1.4` and `C = 0`. -/
theorem upperSwitch_radialChord_parameters {D : ℝ → ℝ} {b₀ : ℝ}
    (boundaryOneLower : 1.67959 < D 1) (boundaryOneUpper : D 1 < 1.67960)
    (boundaryCutoffLower : 1.58216 < D 0.96) (baselineUpper : b₀ < 0.276287) :
    1.4 < D 1 - b₀ ∧ radialChordCorrection D b₀ 0.04 = 0 := by
  constructor
  · linarith
  · have halfSlopeUpper : (D 1 - D (1 - 0.04)) / (2 * 0.04) < 1.218 := by
      rw [show (1 : ℝ) - 0.04 = 0.96 by norm_num]
      apply (div_lt_iff₀ (by norm_num)).2
      linarith
    rw [radialChordCorrection, max_eq_left (by linarith only
      [halfSlopeUpper, boundaryOneLower, baselineUpper]), zero_div]

/-- The clipped linear pointwise bound for the three-node upper switch. -/
theorem upperSwitch_radial_pointwise_le_clipped_chord {B D : ℝ → ℝ} {b₀ L v : ℝ}
    (lengthPos : 0 < L) (vNonneg : 0 ≤ v) (baseline : B 1 ≤ b₀)
    (derivative : ∀ x ∈ Icc (1 - 0.04) 1, HasDerivAt (fun y => y * B y) (D x) x)
    (concave : ConcaveOn ℝ (Icc (1 - 0.04) 1) D) (monotoneBelow : MonotoneOn B (Iic (1 - 0.04)))
    (boundaryOneLower : 1.67959 < D 1) (boundaryOneUpper : D 1 < 1.67960)
    (boundaryCutoffLower : 1.58216 < D 0.96) (baselineUpper : b₀ < 0.276287) :
    B (1 - v / L) ≤ b₀ - (D 1 - b₀) * min (v / L) 0.04 := by
  have correctionZero := (upperSwitch_radialChord_parameters boundaryOneLower boundaryOneUpper
    boundaryCutoffLower baselineUpper).2
  simpa only [correctionZero, zero_mul, add_zero] using
    radial_pointwise_le_clipped_chord (by norm_num : (0 : ℝ) < 0.04) (by norm_num)
      lengthPos vNonneg baseline derivative concave monotoneBelow

#print axioms radial_pointwise_le_clipped_chord
#print axioms upperSwitch_radialChord_parameters
#print axioms upperSwitch_radial_pointwise_le_clipped_chord

end

end ChenSections.MiddleRevised
