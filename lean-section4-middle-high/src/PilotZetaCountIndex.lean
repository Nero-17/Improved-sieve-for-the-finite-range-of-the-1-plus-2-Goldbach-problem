import PilotZetaZeroMassUpper

namespace ChenSections.PilotZetaSmoothing

open Complex Function Set Real Filter Topology

noncomputable section

/-- The summand of the public positive-ordinate zeta count at a complex point. -/
def zetaCountSummand (height : ℝ) (zero : ℂ) : ℝ :=
  if 0 < zero.im ∧ zero.im ≤ height then ((analyticOrderAt riemannZeta zero).toNat : ℝ) else 0

private def positiveIndexIndicator (height : ℝ) (index : RiemannXiZerosIndex) : ℝ :=
  if 0 < (riemannXiZeros index).im ∧ (riemannXiZeros index).im ≤ height then 1 else 0

private def negativeIndexIndicator (height : ℝ) (index : RiemannXiZerosIndex) : ℝ :=
  if 0 < -(riemannXiZeros index).im ∧ -(riemannXiZeros index).im ≤ height then 1 else 0

private theorem indicator_split (height : ℝ) (index : RiemannXiZerosIndex) :
    xiCountIndicator height index = positiveIndexIndicator height index + negativeIndexIndicator height index := by
  unfold xiCountIndicator xiOrdinate positiveIndexIndicator negativeIndexIndicator
  by_cases nonnegative : 0 ≤ (riemannXiZeros index).im
  · simp [abs_of_nonneg nonnegative, show ¬ 0 < -(riemannXiZeros index).im by linarith]
  · have negative : (riemannXiZeros index).im < 0 := lt_of_not_ge nonnegative
    simp [abs_of_neg negative, show ¬ 0 < (riemannXiZeros index).im by linarith]

private theorem positiveIndexIndicator_nonneg (height : ℝ) (index : RiemannXiZerosIndex) :
    0 ≤ positiveIndexIndicator height index := by unfold positiveIndexIndicator; split_ifs <;> norm_num

private theorem negativeIndexIndicator_nonneg (height : ℝ) (index : RiemannXiZerosIndex) :
    0 ≤ negativeIndexIndicator height index := by unfold negativeIndexIndicator; split_ifs <;> norm_num

private theorem xi_divisor_one_sub (zero : ℂ) :
    MeromorphicOn.divisor riemannXi ⊤ (1 - zero) = MeromorphicOn.divisor riemannXi ⊤ zero := by
  rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi,
    divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
  simp only [analyticOrderNatAt, analyticOrderAt_riemannXi_one_sub]

private theorem xi_reflection_indices :
    ∃ reflect : RiemannXiZerosIndex ≃ RiemannXiZerosIndex,
      ∀ index, riemannXiZeros (reflect index) = 1 - riemannXiZeros index := by
  let reflectSupport : (MeromorphicOn.divisor riemannXi ⊤).support →
      (MeromorphicOn.divisor riemannXi ⊤).support :=
    fun point => ⟨1 - (point : ℂ), by
      rw [Function.mem_support, xi_divisor_one_sub]
      exact Function.mem_support.mp point.2⟩
  have involutive : Function.Involutive reflectSupport := by
    intro point
    apply Subtype.ext
    change 1 - (1 - (point : ℂ)) = (point : ℂ)
    ring
  let supportEquiv := involutive.toPerm reflectSupport
  have fibres (point : (MeromorphicOn.divisor riemannXi ⊤).support) :
      (MeromorphicOn.divisor riemannXi ⊤ (point : ℂ)).toNat =
        (MeromorphicOn.divisor riemannXi ⊤ (supportEquiv point : ℂ)).toNat := by
    change (MeromorphicOn.divisor riemannXi ⊤ (point : ℂ)).toNat =
      (MeromorphicOn.divisor riemannXi ⊤ (1 - (point : ℂ))).toNat
    rw [xi_divisor_one_sub]
  refine ⟨Equiv.sigmaCongr supportEquiv (fun point => finCongr (fibres point)), ?_⟩
  rintro ⟨point, fibre⟩
  rfl

private theorem positive_indices_analyticAt {zero : ℂ} (ordinatePositive : 0 < zero.im) :
    AnalyticAt ℂ riemannZeta zero := by
  have different : zero ≠ 1 := by
    intro equality
    simp [equality] at ordinatePositive
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds different] with point pointDifferent
  exact differentiableAt_riemannZeta pointDifferent

private theorem divisor_to_zeta_order {zero : ℂ} (ordinatePositive : 0 < zero.im)
    (stripLower : 0 < zero.re) (stripUpper : zero.re < 1) :
    (MeromorphicOn.divisor riemannXi ⊤ zero).toNat = (analyticOrderAt riemannZeta zero).toNat := by
  change (MeromorphicOn.divisor riemannXi Set.univ zero).toNat =
    (analyticOrderAt riemannZeta zero).toNat
  rw [MeromorphicOn.divisor_apply analyticOnNhd_riemannXi.meromorphicOn (Set.mem_univ _),
    meromorphicOrderAt_riemannXi_eq_riemannZeta stripLower stripUpper,
    (positive_indices_analyticAt ordinatePositive).meromorphicOrderAt_eq]
  induction (analyticOrderAt riemannZeta zero) using ENat.recTopCoe <;> simp

private theorem positive_fibre_sum [GeneralizedRiemannHypothesis] (height : ℝ)
    (point : (MeromorphicOn.divisor riemannXi ⊤).support) :
    (∑' fibre : Fin (MeromorphicOn.divisor riemannXi ⊤ (point : ℂ)).toNat,
      positiveIndexIndicator height ⟨point, fibre⟩) = zetaCountSummand height point := by
  have critical : (point : ℂ).re = 1 / 2 := by
    have zeroDivisor : MeromorphicOn.divisor riemannXi ⊤ (point : ℂ) ≠ 0 :=
      Function.mem_support.mp point.2
    have positiveDivisor : 0 < MeromorphicOn.divisor riemannXi ⊤ (point : ℂ) := by
      apply lt_of_le_of_ne _ (Ne.symm zeroDivisor)
      rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
      positivity
    have inhabited : 0 < (MeromorphicOn.divisor riemannXi ⊤ (point : ℂ)).toNat := by omega
    exact XiHadamardBridge.xi_zero_on_critical_line ⟨point, ⟨0, inhabited⟩⟩
  by_cases membership : 0 < (point : ℂ).im ∧ (point : ℂ).im ≤ height
  · have castOrder := divisor_to_zeta_order membership.1
      (by rw [critical]; norm_num) (by rw [critical]; norm_num)
    simpa [positiveIndexIndicator, zetaCountSummand, riemannXiZeros, membership, tsum_fintype,
      Finset.sum_const] using castOrder
  · simp [positiveIndexIndicator, zetaCountSummand, riemannXiZeros, membership]

private theorem zetaCountSummand_support [GeneralizedRiemannHypothesis] (height : ℝ) :
    Function.support (zetaCountSummand height) ⊆ (MeromorphicOn.divisor riemannXi ⊤).support := by
  intro zero inSummand
  by_contra outside
  have zeroDivisor : MeromorphicOn.divisor riemannXi ⊤ zero = 0 := by
    simpa only [Function.mem_support, not_not] using outside
  have nonzeroSummand : zetaCountSummand height zero ≠ 0 := Function.mem_support.mp inSummand
  by_cases membership : 0 < zero.im ∧ zero.im ≤ height
  · have zetaZero : riemannZeta zero = 0 := by
      by_contra nonzero
      have order : analyticOrderAt riemannZeta zero = 0 := analyticOrderAt_eq_zero.mpr (Or.inr nonzero)
      exact nonzeroSummand (by simp [zetaCountSummand, membership, order])
    have critical : zero.re = 1 / 2 := by
      refine DirichletZeros.zeta_zero_critical_line zero zetaZero ?_ ?_
      · rintro ⟨index, equality⟩
        have imaginary := congrArg Complex.im equality
        norm_num [Complex.mul_im, Complex.add_im] at imaginary
        linarith [membership.1]
      · intro equal
        simp [equal] at membership
    have order := divisor_to_zeta_order membership.1
      (by rw [critical]; norm_num) (by rw [critical]; norm_num)
    rw [zeroDivisor, Int.toNat_zero] at order
    exact nonzeroSummand (by simp [zetaCountSummand, membership, ← order])
  · exact nonzeroSummand (by simp [zetaCountSummand, membership])

/-- The actual two-sided ξ count equals twice the positive zeta count with the same closed endpoint. -/
theorem xiAbsoluteCount_eq_twice_zeta [GeneralizedRiemannHypothesis] {height : ℝ}
    (heightNonnegative : 0 ≤ height) :
    xiAbsoluteCount height = 2 * ∑' zero : ℂ, zetaCountSummand height zero := by
  classical
  have indicatorSummable := xiCountIndicator_summable heightNonnegative
  have positiveSummable : Summable (positiveIndexIndicator height) :=
    Summable.of_nonneg_of_le (positiveIndexIndicator_nonneg height)
      (fun index => by rw [indicator_split]; exact le_add_of_nonneg_right (negativeIndexIndicator_nonneg height index))
      indicatorSummable
  have negativeSummable : Summable (negativeIndexIndicator height) :=
    Summable.of_nonneg_of_le (negativeIndexIndicator_nonneg height)
      (fun index => by rw [indicator_split]; exact le_add_of_nonneg_left (positiveIndexIndicator_nonneg height index))
      indicatorSummable
  obtain ⟨reflect, reflected⟩ := xi_reflection_indices
  have equalSigns :
      (∑' index, negativeIndexIndicator height index) = ∑' index, positiveIndexIndicator height index := by
    calc
      _ = ∑' index, positiveIndexIndicator height (reflect index) := by
        apply tsum_congr
        intro index
        simp [negativeIndexIndicator, positiveIndexIndicator, reflected]
      _ = _ := reflect.tsum_eq _
  have positiveCount :
      (∑' index, positiveIndexIndicator height index) = ∑' zero : ℂ, zetaCountSummand height zero := by
    rw [← tsum_subtype_eq_of_support_subset (zetaCountSummand_support height)]
    rw [Summable.tsum_sigma' (fun point => positiveSummable.sigma_factor point) positiveSummable]
    exact tsum_congr (positive_fibre_sum height)
  unfold xiAbsoluteCount
  simp_rw [indicator_split]
  rw [positiveSummable.tsum_add negativeSummable, equalSigns, positiveCount]
  ring

/-- The normalized upper count derived from Rosser's inclusive high-range estimate. -/
theorem xiAbsoluteCount_le_of_rosser [GeneralizedRiemannHypothesis]
    (rosser : ∀ T : ℝ, 100 ≤ T →
      |(∑' zero : ℂ, zetaCountSummand T zero) -
        (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| <
        0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588)
    (T : ℝ) (lower : 100 ≤ T) : xiAbsoluteCount T ≤ 2 * Nc T := by
  rw [xiAbsoluteCount_eq_twice_zeta (by linarith : 0 ≤ T)]
  have positiveLog : 0 < Real.log T := Real.log_pos (by linarith)
  have logLog : Real.log (Real.log T) ≤ Real.log T / Real.exp 1 := by
    have difference := Real.log_le_sub_one_of_pos (show 0 < Real.log T / Real.exp 1 by positivity)
    rw [Real.log_div positiveLog.ne' (Real.exp_pos 1).ne', Real.log_exp] at difference
    linarith
  have coefficient : 0.443 / Real.exp 1 ≤ 0.163 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have logCorrection : 0.443 * Real.log (Real.log T) ≤ 0.163 * Real.log T := by
    calc
      _ ≤ 0.443 * (Real.log T / Real.exp 1) := by gcongr
      _ = 0.443 / Real.exp 1 * Real.log T := by ring
      _ ≤ _ := by gcongr
  have count := (abs_lt.mp (rosser T lower)).2
  rw [Real.log_div (by linarith) (by positivity)] at count
  unfold Nc
  nlinarith only [count, logCorrection]

#print axioms xiAbsoluteCount_eq_twice_zeta
#print axioms xiAbsoluteCount_le_of_rosser

end

end ChenSections.PilotZetaSmoothing
