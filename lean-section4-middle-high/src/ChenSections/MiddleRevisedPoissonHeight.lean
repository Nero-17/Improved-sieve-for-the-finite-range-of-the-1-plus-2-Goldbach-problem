import ChenSections.DirichletPoissonZeroMass

namespace ChenSections.MiddleRevised

open Complex Filter Set Zeta23 Zeta23.ThmE DirichletWindowFormula
open DirichletGammaIntegral DirichletLaplaceKernel
open scoped Topology

noncomputable section

private theorem shift_mem_integerComplement (abscissa : ℝ) {height : ℝ} (nonzero : height ≠ 0) :
    ((abscissa : ℂ) + I * (height / 2 : ℝ)) ∈ Complex.integerComplement := by
  rintro ⟨n, equal⟩
  have imaginary := congrArg Complex.im equal
  simp [Complex.add_im] at imaginary
  exact nonzero (by linarith)

private theorem digamma_height_le {width : ℝ} (lower : 1 / 2 < width) (κ : ℕ)
    (parity : κ ≤ 1) (height : ℝ) :
    verticalDigamma (1 / 4 + (κ : ℝ) / 2 + width / 2) height ≤
      Real.log ((|height| + width + 1.5) / 2) + 1 / (3 * (width + 1 / 2)^2) := by
  let w : ℂ := ((1 / 4 + (κ : ℝ) / 2 + width / 2 : ℝ) : ℂ) + I * (height / 2 : ℝ)
  have realPart : w.re = 1 / 4 + (κ : ℝ) / 2 + width / 2 := by simp [w, Complex.add_re]
  have imaginaryPart : w.im = height / 2 := by simp [w, Complex.add_im]
  have realPositive : 0 < w.re := by rw [realPart]; positivity
  have wNonzero : w ≠ 0 := fun equal => by simp [equal] at realPositive
  have normBound : ‖w‖ ≤ (|height| + width + 1.5) / 2 := by
    have triangle := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos realPositive, imaginaryPart, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at triangle
    have parityLe : (κ : ℝ) ≤ 1 := by exact_mod_cast parity
    linarith only [triangle, realPart, parityLe]
  have denominator : 3 * (width + 1 / 2)^2 ≤ 12 * w.re^2 := by
    rw [realPart]
    nlinarith only [sq_nonneg (κ : ℝ),
      mul_nonneg (show 0 ≤ width + 1 / 2 by linarith) (Nat.cast_nonneg (α := ℝ) κ)]
  change (Complex.digamma w).re ≤ _
  exact (GammaEstimate.digamma_re_upper realPositive).trans
    (add_le_add (Real.log_le_log (norm_pos_iff.mpr wNonzero) normBound)
      (one_div_le_one_div_of_le (by positivity) denominator))

private theorem log_height_le {width : ℝ} (positive : 0 < width) (height : ℝ) :
    Real.log ((|height| + width + 1.5) / 2) ≤
      Real.log (4 + |height|) + Real.log (max 1 ((width + 1.5) / 4)) - Real.log 2 := by
  have scaledHeight : |height| + width + 1.5 ≤ (4 + |height|) * max 1 ((width + 1.5) / 4) := by
    have heightBound : |height| ≤ |height| * max 1 ((width + 1.5) / 4) :=
      le_mul_of_one_le_right (abs_nonneg height) (le_max_left _ _)
    calc
      _ = |height| + (width + 1.5) := by ring
      _ ≤ |height| * max 1 ((width + 1.5) / 4) + 4 * max 1 ((width + 1.5) / 4) :=
        add_le_add heightBound (by linarith only [le_max_right (1 : ℝ) ((width + 1.5) / 4)])
      _ = _ := by ring
  have scalePositive : 0 < max (1 : ℝ) ((width + 1.5) / 4) :=
    (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have logarithm := Real.log_le_log (by positivity : 0 < (|height| + width + 1.5) / 2)
    (div_le_div_of_nonneg_right scaledHeight (by norm_num : (0 : ℝ) ≤ 2))
  rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) scalePositive.ne'] at logarithm
  rw [Real.log_div (by positivity) (by norm_num)]
  exact logarithm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem log_six_twenty_eight : (1.837 : ℝ) ≤ Real.log 6.28 := by
  let bound := LowerRowProof.Bound.logarithm (6.28 : ℚ)
  have valid : bound.valid = true := by decide +kernel
  have lower : (1.837 : ℚ) ≤ bound.lo := by decide +kernel
  exact_mod_cast (Rat.cast_le.mpr lower).trans ((bound.sound valid).1)

private theorem poisson_height_bound_nonzero [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    {width : ℝ} (lower : 5 / 4 ≤ width) (height : ℝ) (nonzero : height ≠ 0) :
    let zeros := LZeros (LSeam_of conductor primitive)
    Summable (fun ρ : zeros.carrier => (zeros.mult ρ : ℝ) * (width / (width^2 + (ρ.val.im - height)^2))) ∧
    2 * (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * (width / (width^2 + (ρ.val.im - height)^2))) ≤
      Real.log q + Real.log (4 + |height|) + 0.2 + Real.log (max 1 ((width + 1.5) / 4)) := by
  have halfLt : 1 / 2 < width := by linarith
  have mass := DirichletPoissonZeroMass.poisson_hasSum χ conductor primitive halfLt height
    (shift_mem_integerComplement _ nonzero)
  refine ⟨mass.summable, ?_⟩
  rw [mass.tsum_eq]
  have euler : (logDeriv χ.LFunction (((width + 1 / 2 : ℝ) : ℂ) + I * height)).re ≤ 0.960 :=
    (Complex.re_le_norm _).trans (LowerRowProof.individual_logDeriv_norm_seven_quarters χ
      (by simp [Complex.add_re]; linarith))
  have digamma := digamma_height_le halfLt (parity χ) (parity_le_one' χ) height
  have inverseSquare : 1 / (3 * (width + 1 / 2)^2) ≤ 1 / (3 * (7 / 4 : ℝ)^2) := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [mul_nonneg (show 0 ≤ width - 5 / 4 by linarith)
      (show 0 ≤ width + 9 / 4 by linarith)]
  have logPi : Real.log (6.28 : ℝ) ≤ Real.log 2 + Real.log Real.pi := by
    rw [← Real.log_mul (by norm_num) Real.pi_ne_zero]
    exact Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d2])
  have qPositive : 0 < (q : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt conductor)
  rw [Real.log_div qPositive.ne' Real.pi_ne_zero]
  linarith only [euler, digamma, inverseSquare, log_height_le (by linarith : 0 < width) height,
    logPi, log_six_twenty_eight]

private theorem poisson_summable_all_heights [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    {width : ℝ} (lower : 1 / 2 < width) (height : ℝ) :
    let zeros := LZeros (LSeam_of conductor primitive)
    Summable (fun ρ : zeros.carrier => (zeros.mult ρ : ℝ) * (width / (width^2 + (ρ.val.im - height)^2))) := by
  let zeros := LZeros (LSeam_of conductor primitive)
  let weight (ρ : zeros.carrier) := (zeros.mult ρ : ℝ) * (width / (width^2 + (ρ.val.im - height)^2))
  have positive : 0 < width := by linarith
  have transformSummable := (poisson_formula χ conductor primitive lower height).1.norm
  have term (ρ : zeros.carrier) :
      ‖(zeros.mult ρ : ℂ) * paperFT (modulate height (poisson width)) (gammaOf ρ)‖ = 2 * weight ρ := by
    rw [actual_gamma primitive ρ.prop, transform_modulate]
    change ‖(zeros.mult ρ : ℂ) * paperFT (evenWeight width) _‖ = _
    rw [evenWeight_transform_real positive, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    unfold weight
    ring
  apply (transformSummable.mul_left (1 / 2 : ℝ)).congr
  intro ρ
  rw [term]
  ring

/-- The real Poisson mass over the primitive Dirichlet zeros at arbitrary height. -/
theorem poisson_height_bound [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    {width : ℝ} (lower : 5 / 4 ≤ width) (height : ℝ) :
    let zeros := LZeros (LSeam_of conductor primitive)
    Summable (fun ρ : zeros.carrier => (zeros.mult ρ : ℝ) * (width / (width^2 + (ρ.val.im - height)^2))) ∧
    2 * (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * (width / (width^2 + (ρ.val.im - height)^2))) ≤
      Real.log q + Real.log (4 + |height|) + 0.2 + Real.log (max 1 ((width + 1.5) / 4)) := by
  by_cases nonzero : height ≠ 0
  · exact poisson_height_bound_nonzero χ conductor primitive lower height nonzero
  have zero : height = 0 := not_not.mp nonzero
  subst height
  let zeros := LZeros (LSeam_of conductor primitive)
  let mass (t : ℝ) (ρ : zeros.carrier) :=
    2 * ((zeros.mult ρ : ℝ) * (width / (width^2 + (ρ.val.im - t)^2)))
  let envelope (t : ℝ) := Real.log q + Real.log (4 + |t|) + 0.2 + Real.log (max 1 ((width + 1.5) / 4))
  have positive : 0 < width := by linarith
  have summable := poisson_summable_all_heights χ conductor primitive (by linarith : 1 / 2 < width) 0
  refine ⟨summable, ?_⟩
  rw [← tsum_mul_left]
  apply (summable.mul_left (2 : ℝ)).tsum_le_of_sum_le
  intro F
  change (∑ ρ ∈ F, mass 0 ρ) ≤ envelope 0
  have finiteContinuous : Continuous (fun t : ℝ => ∑ ρ ∈ F, mass t ρ) := by
    apply continuous_finsetSum
    intro ρ _
    have denominator : Continuous (fun t : ℝ => width^2 + (ρ.val.im - t)^2) := by fun_prop
    unfold mass
    exact continuous_const.mul (continuous_const.mul
      (continuous_const.div₀ denominator (fun t =>
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos positive) (sq_nonneg (ρ.val.im - t))).ne')))
  have envelopeContinuous : Continuous envelope := by
    have heightContinuous : Continuous (fun t : ℝ => 4 + |t|) := by fun_prop
    unfold envelope
    exact ((continuous_const.add (heightContinuous.log (fun _ => by positivity))).add
      continuous_const).add continuous_const
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
    finiteContinuous.continuousAt.continuousWithinAt.tendsto envelopeContinuous.continuousAt.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin] with t hpos
  have bound := poisson_height_bound_nonzero χ conductor primitive lower t (ne_of_gt hpos)
  have finiteBound := (bound.1.mul_left (2 : ℝ)).sum_le_tsum F (fun ρ _ => by positivity)
  exact finiteBound.trans (by simpa only [tsum_mul_left, envelope] using bound.2)

/-- The Poisson height estimate in the form used by the Mellin majorant. -/
theorem poisson_height_bound_scaled [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    {width base : ℝ} (baseLower : 5 / 4 ≤ base) (baseUpper : base ≤ 5 / 2) (ordered : base ≤ width)
    (height : ℝ) :
    let zeros := LZeros (LSeam_of conductor primitive)
    Summable (fun ρ : zeros.carrier => (zeros.mult ρ : ℝ) * (width / (width^2 + (ρ.val.im - height)^2))) ∧
    2 * (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * (width / (width^2 + (ρ.val.im - height)^2))) ≤
      Real.log q + Real.log (4 + |height|) + 0.2 + Real.log (width / base) := by
  have bound := poisson_height_bound χ conductor primitive (baseLower.trans ordered) height
  have basePositive : 0 < base := by linarith
  have scale : max (1 : ℝ) ((width + 1.5) / 4) ≤ width / base := by
    apply max_le
    · exact (le_div_iff₀ basePositive).2 (by simpa using ordered)
    · apply (le_div_iff₀ basePositive).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr baseUpper) (show 0 ≤ width by linarith), ordered]
  have scalePositive : 0 < max (1 : ℝ) ((width + 1.5) / 4) :=
    (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  exact ⟨bound.1, bound.2.trans (add_le_add le_rfl (Real.log_le_log scalePositive scale))⟩

#print axioms poisson_height_bound
#print axioms poisson_height_bound_scaled

end

end ChenSections.MiddleRevised
