import Mathlib
import ChenSections.LowerSwitchedProofEnvelopeIntegrals

/-! Generic real envelope estimates shared by the long-prime columns. -/
namespace ChenSections.MiddleRevised
open Filter MeasureTheory Real Set LowerSwitchedProofEnvelopeIntegrals
open scoped Interval Topology
noncomputable section

/-- The normalization of the envelope mass used in the Mellin zero-column estimate. -/
def poissonEnvelopeMass (E : ℝ → ℝ) : ℝ := (∫ x : ℝ, E x) / (2 * π)

/-- The constant part of the column charge before changing the Poisson width. -/
def poissonEnvelopeCharge (E : ℝ → ℝ) (ell C : ℝ) : ℝ :=
  C + (∫ x : ℝ, E x * (ell + 0.2 + log (4 + |x|))) / (2 * π)


private theorem integrable_poisson_abs {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x : ℝ => f |x|) := by
  have hr : IntegrableOn (fun x : ℝ => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hl : IntegrableOn (fun x : ℝ => f |x|) (Iic 0) := by
    rw [←Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,abs_neg,neg_preimage,neg_Iic,neg_zero]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hr
  have h := hl.union hr
  simpa using h

private def poissonThreeBranchHalf (A C D x : ℝ) : ℝ :=
  if x ≤ 0 then A else min A (min (C / x) (D / x ^ 2))

/-- The even three-branch Fourier envelope, with its bounded value at zero. -/
def poissonThreeBranchEnvelope (A C D x : ℝ) : ℝ := poissonThreeBranchHalf A C D |x|

theorem poissonThreeBranchEnvelope_eq (A C D x : ℝ) :
    poissonThreeBranchEnvelope A C D x = if x = 0 then A else min A (min (C / |x|) (D / x ^ 2)) := by
  by_cases xZero : x = 0
  · simp [poissonThreeBranchEnvelope, poissonThreeBranchHalf, xZero]
  · have absPositive := abs_pos.mpr xZero
    simp only [poissonThreeBranchEnvelope, poissonThreeBranchHalf, ite_eq_right (not_le.mpr absPositive),
      ite_eq_right xZero, sq_abs]

private theorem poissonThreeBranchHalf_nonneg {A C D : ℝ} (A_nonneg : 0 ≤ A) (C_nonneg : 0 ≤ C)
    (D_nonneg : 0 ≤ D) (x : ℝ) : 0 ≤ poissonThreeBranchHalf A C D x := by
  unfold poissonThreeBranchHalf
  by_cases nonpos : x ≤ 0
  · simpa only [ite_eq_left nonpos] using A_nonneg
  · rw [ite_eq_right nonpos]
    exact le_min A_nonneg (le_min (div_nonneg C_nonneg (le_of_not_ge nonpos)) (div_nonneg D_nonneg (sq_nonneg _)))

theorem poissonThreeBranchEnvelope_nonneg {A C D : ℝ} (A_nonneg : 0 ≤ A) (C_nonneg : 0 ≤ C)
    (D_nonneg : 0 ≤ D) (x : ℝ) : 0 ≤ poissonThreeBranchEnvelope A C D x :=
  poissonThreeBranchHalf_nonneg A_nonneg C_nonneg D_nonneg |x|

theorem poissonThreeBranchEnvelope_measurable (A C D : ℝ) : Measurable (poissonThreeBranchEnvelope A C D) := by
  have atZero : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton _
  rw [show poissonThreeBranchEnvelope A C D =
    (fun x => if x = 0 then A else min A (min (C / |x|) (D / x ^ 2))) from
      funext (poissonThreeBranchEnvelope_eq A C D)]
  exact Measurable.ite atZero measurable_const (by fun_prop)

private theorem poissonThreeBranchHalf_antitone {A C D : ℝ} (C_nonneg : 0 ≤ C) (D_nonneg : 0 ≤ D) :
    Antitone (poissonThreeBranchHalf A C D) := by
  intro x y ordered
  unfold poissonThreeBranchHalf
  by_cases yNonpos : y ≤ 0
  · rw [ite_eq_left yNonpos, ite_eq_left (ordered.trans yNonpos)]
  rw [ite_eq_right yNonpos]
  by_cases xNonpos : x ≤ 0
  · rw [ite_eq_left xNonpos]
    exact min_le_left _ _
  rw [ite_eq_right xNonpos]
  have xPos := lt_of_not_ge xNonpos
  exact min_le_min le_rfl (min_le_min
    (div_le_div_of_nonneg_left C_nonneg xPos ordered)
    (div_le_div_of_nonneg_left D_nonneg (sq_pos_of_pos xPos) (pow_le_pow_left₀ xPos.le ordered 2)))

private theorem poissonThreeBranch_crossings_ordered {A C D : ℝ} (A_pos : 0 < A) (C_pos : 0 < C)
    (separated : C ^ 2 ≤ A * D) : C / A ≤ D / C := by
  apply (div_le_div_iff₀ A_pos C_pos).2
  nlinarith only [separated]

private theorem poissonThreeBranch_middle_le_tail {C D x : ℝ} (C_pos : 0 < C) (x_pos : 0 < x)
    (belowTail : x ≤ D / C) : C / x ≤ D / x ^ 2 := by
  apply (div_le_div_iff₀ x_pos (sq_pos_of_pos x_pos)).2
  nlinarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ C_pos).1 belowTail) x_pos.le]

private theorem poissonThreeBranchHalf_first {A C D x : ℝ} (A_pos : 0 < A) (C_pos : 0 < C)
    (separated : C ^ 2 ≤ A * D) (belowFirst : x ≤ C / A) : poissonThreeBranchHalf A C D x = A := by
  by_cases nonpos : x ≤ 0
  · simp only [poissonThreeBranchHalf, ite_eq_left nonpos]
  have xPos := lt_of_not_ge nonpos
  have first : A ≤ C / x := (le_div_iff₀ xPos).2 (by linarith only [(le_div_iff₀ A_pos).1 belowFirst])
  have second := poissonThreeBranch_middle_le_tail C_pos xPos
    (belowFirst.trans (poissonThreeBranch_crossings_ordered A_pos C_pos separated))
  rw [poissonThreeBranchHalf, ite_eq_right nonpos, min_eq_left (le_min first (first.trans second))]

private theorem poissonThreeBranchHalf_middle {A C D x : ℝ} (A_pos : 0 < A) (C_pos : 0 < C)
    (aboveFirst : C / A ≤ x) (belowTail : x ≤ D / C) : poissonThreeBranchHalf A C D x = C / x := by
  have xPos := (div_pos C_pos A_pos).trans_le aboveFirst
  have first : C / x ≤ A := (div_le_iff₀ xPos).2 (by linarith only [(div_le_iff₀ A_pos).1 aboveFirst])
  have second := poissonThreeBranch_middle_le_tail C_pos xPos belowTail
  rw [poissonThreeBranchHalf, ite_eq_right (not_le.mpr xPos), min_eq_left second, min_eq_right first]

private theorem poissonThreeBranchHalf_tail {A C D x : ℝ} (A_pos : 0 < A) (C_pos : 0 < C) (D_pos : 0 < D)
    (separated : C ^ 2 ≤ A * D) (aboveTail : D / C ≤ x) : poissonThreeBranchHalf A C D x = D / x ^ 2 := by
  have xPos := (div_pos D_pos C_pos).trans_le aboveTail
  have first : C / x ≤ A := (div_le_iff₀ xPos).2 (by
    linarith only [(div_le_iff₀ A_pos).1 ((poissonThreeBranch_crossings_ordered A_pos C_pos separated).trans aboveTail)])
  have second : D / x ^ 2 ≤ C / x := by
    apply (div_le_div_iff₀ (sq_pos_of_pos xPos) xPos).2
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ C_pos).1 aboveTail) xPos.le]
  rw [poissonThreeBranchHalf, ite_eq_right (not_le.mpr xPos), min_eq_right second, min_eq_right (second.trans first)]

private theorem poissonThreeBranchHalf_truncated {A C D R : ℝ}
    (A_pos : 0 < A) (C_pos : 0 < C) (D_pos : 0 < D) (separated : C ^ 2 ≤ A * D)
    (tailLe : D / C ≤ R) :
    (∫ x in (0 : ℝ)..R, poissonThreeBranchHalf A C D x) = 2 * C + C * log (A * D / C ^ 2) - D / R := by
  let first := C / A
  let second := D / C
  have firstPositive : 0 < first := div_pos C_pos A_pos
  have secondPositive : 0 < second := div_pos D_pos C_pos
  have ordered : first ≤ second := poissonThreeBranch_crossings_ordered A_pos C_pos separated
  have localIntegrable (a b : ℝ) : IntervalIntegrable (poissonThreeBranchHalf A C D) volume a b :=
    (poissonThreeBranchHalf_antitone C_pos.le D_pos.le).intervalIntegrable
  have firstIntegral : (∫ x in (0 : ℝ)..first, poissonThreeBranchHalf A C D x) = C := by
    calc
      _ = ∫ _ in (0 : ℝ)..first, A := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le firstPositive.le]
        intro x hx
        exact poissonThreeBranchHalf_first A_pos C_pos separated hx.2
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        dsimp [first]
        field_simp [A_pos.ne']
  have middleIntegral : (∫ x in first..second, poissonThreeBranchHalf A C D x) = C * log (A * D / C ^ 2) := by
    calc
      _ = ∫ x in first..second, C * (1 / x) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ordered]
        intro x hx
        rw [poissonThreeBranchHalf_middle A_pos C_pos hx.1 hx.2]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, (four_integrals firstPositive firstPositive ordered).1]
        have ratio : second / first = A * D / C ^ 2 := by
          dsimp [first, second]
          field_simp [A_pos.ne', C_pos.ne']
        rw [ratio]
  have tailIntegral : (∫ x in second..R, poissonThreeBranchHalf A C D x) = C - D / R := by
    calc
      _ = ∫ x in second..R, D * (1 / x ^ 2) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le tailLe]
        intro x hx
        rw [poissonThreeBranchHalf_tail A_pos C_pos D_pos separated hx.1]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, (four_integrals secondPositive secondPositive tailLe).2.1]
        have tailBase : D * (1 / second) = C := by
          dsimp [second]
          field_simp [C_pos.ne', D_pos.ne']
        rw [mul_sub, tailBase]
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (localIntegrable 0 second) (localIntegrable second R),
    ← intervalIntegral.integral_add_adjacent_intervals (localIntegrable 0 first) (localIntegrable first second),
    firstIntegral, middleIntegral, tailIntegral]
  ring

private theorem poissonThreeBranchHalf_mass {A C D : ℝ}
    (A_pos : 0 < A) (C_pos : 0 < C) (D_pos : 0 < D) (separated : C ^ 2 ≤ A * D) :
    IntegrableOn (poissonThreeBranchHalf A C D) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), poissonThreeBranchHalf A C D x) = 2 * C + C * log (A * D / C ^ 2) := by
  have positiveLimit : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, poissonThreeBranchHalf A C D x) atTop
      (𝓝 (2 * C + C * log (A * D / C ^ 2))) := by
    have inverseLimit : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have tailLimit := (inverseLimit.const_mul D).const_sub (2 * C + C * log (A * D / C ^ 2))
    simp only [mul_zero, sub_zero] at tailLimit
    refine tailLimit.congr' ?_
    filter_upwards [eventually_ge_atTop (D / C)] with R hR
    rw [poissonThreeBranchHalf_truncated A_pos C_pos D_pos separated hR]
    rfl
  have normLimit : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, ‖poissonThreeBranchHalf A C D x‖) atTop
      (𝓝 (2 * C + C * log (A * D / C ^ 2))) := by
    apply positiveLimit.congr'
    exact Eventually.of_forall fun R => intervalIntegral.integral_congr fun x _ =>
      (Real.norm_of_nonneg (poissonThreeBranchHalf_nonneg A_pos.le C_pos.le D_pos.le x)).symm
  have finite : IntegrableOn (poissonThreeBranchHalf A C D) (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto _ 0
      (fun R => ((poissonThreeBranchHalf_antitone C_pos.le D_pos.le).intervalIntegrable (a := 0) (b := R)).1)
      tendsto_id normLimit
  exact ⟨finite, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 finite tendsto_id) positiveLimit⟩

private theorem poissonThreeBranchHalf_weighted_local {A C D a b : ℝ} (C_nonneg : 0 ≤ C) (D_nonneg : 0 ≤ D)
    (a_nonneg : 0 ≤ a) (ordered : a ≤ b) :
    IntervalIntegrable (fun x => poissonThreeBranchHalf A C D x * (0.2 + log (4 + x))) volume a b := by
  apply (poissonThreeBranchHalf_antitone C_nonneg D_nonneg).intervalIntegrable.mul_continuousOn
  rw [uIcc_of_le ordered]
  have shifted : ContinuousOn (fun x : ℝ => 4 + x) (Icc a b) := by fun_prop
  exact continuousOn_const.add (shifted.log (fun x hx => by linarith [hx.1]))

private theorem poissonThreeBranchHalf_weighted_truncated {A C D R : ℝ}
    (A_pos : 0 < A) (C_pos : 0 < C) (D_pos : 0 < D) (separated : C ^ 2 ≤ A * D)
    (tailLe : D / C ≤ R) :
    (∫ x in (0 : ℝ)..R, poissonThreeBranchHalf A C D x * (0.2 + log (4 + x))) ≤
      (2 * C + C * log (A * D / C ^ 2)) * (0.2 + log (4 + D / C)) + C := by
  let second := D / C
  let logBase := 0.2 + log (4 + second)
  let excess (x : ℝ) := D * (log (x / second) / x ^ 2)
  have secondPositive : 0 < second := div_pos D_pos C_pos
  have logBase_nonneg : 0 ≤ logBase := by
    unfold logBase
    linarith only [Real.log_nonneg (show 1 ≤ 4 + second by linarith)]
  have localIntegrable (a b : ℝ) : IntervalIntegrable (poissonThreeBranchHalf A C D) volume a b :=
    (poissonThreeBranchHalf_antitone C_pos.le D_pos.le).intervalIntegrable
  have frontIntegrable := poissonThreeBranchHalf_weighted_local (A := A) C_pos.le D_pos.le le_rfl secondPositive.le
  have tailIntegrable := poissonThreeBranchHalf_weighted_local (A := A) C_pos.le D_pos.le secondPositive.le tailLe
  have excessIntegrable : IntervalIntegrable excess volume second R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le tailLe]
    have logContinuous : ContinuousOn (fun x : ℝ => log (x / second)) (Icc second R) :=
      (continuousOn_id.div_const second).log (fun x hx =>
        (div_pos (secondPositive.trans_le hx.1) secondPositive).ne')
    have squaredContinuous : ContinuousOn (fun x : ℝ => x ^ 2) (Icc second R) := by fun_prop
    exact continuousOn_const.mul (logContinuous.div squaredContinuous (fun x hx =>
      (sq_pos_of_pos (secondPositive.trans_le hx.1)).ne'))
  have frontBound := intervalIntegral.integral_mono_on secondPositive.le frontIntegrable
    ((localIntegrable 0 second).mul_const logBase) (fun x hx => by
      apply mul_le_mul_of_nonneg_left _ (poissonThreeBranchHalf_nonneg A_pos.le C_pos.le D_pos.le x)
      unfold logBase
      exact add_le_add le_rfl (Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])))
  rw [intervalIntegral.integral_mul_const] at frontBound
  have tailBound := intervalIntegral.integral_mono_on tailLe tailIntegrable
    (((localIntegrable second R).mul_const logBase).add excessIntegrable) (fun x hx => by
      have xPositive : 0 < x := secondPositive.trans_le hx.1
      have argumentBound : 4 + x ≤ (4 + second) * (x / second) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ secondPositive).2
        linarith only [hx.1]
      have logBound := Real.log_le_log (by linarith : 0 < 4 + x) argumentBound
      rw [Real.log_mul (by linarith) (div_pos xPositive secondPositive).ne'] at logBound
      have comparison := mul_le_mul_of_nonneg_left (show 0.2 + log (4 + x) ≤ logBase + log (x / second) by
        unfold logBase
        linarith only [logBound]) (poissonThreeBranchHalf_nonneg A_pos.le C_pos.le D_pos.le x)
      have branch := congrArg (fun r : ℝ => r * log (x / second))
        (poissonThreeBranchHalf_tail A_pos C_pos D_pos separated hx.1)
      apply comparison.trans_eq
      change poissonThreeBranchHalf A C D x * (logBase + log (x / second)) =
        poissonThreeBranchHalf A C D x * logBase + excess x
      calc
        _ = poissonThreeBranchHalf A C D x * logBase +
            poissonThreeBranchHalf A C D x * log (x / second) := by ring
        _ = _ := by rw [branch]; unfold excess; ring)
  rw [intervalIntegral.integral_add ((localIntegrable second R).mul_const logBase) excessIntegrable,
    intervalIntegral.integral_mul_const] at tailBound
  have tailExtraBound : (∫ x in second..R, excess x) ≤ C := by
    unfold excess
    rw [intervalIntegral.integral_const_mul, (four_integrals secondPositive secondPositive tailLe).2.2.2,
      div_self secondPositive.ne', log_one, add_zero, mul_sub]
    have atSecond : D * (1 / second) = C := by
      dsimp [second]
      field_simp [C_pos.ne', D_pos.ne']
    have restNonneg : 0 ≤ D * ((1 + log (R / second)) / R) := by
      have logNonneg : 0 ≤ log (R / second) := Real.log_nonneg ((one_le_div secondPositive).2 tailLe)
      exact mul_nonneg D_pos.le (div_nonneg (by linarith) (secondPositive.trans_le tailLe).le)
    linarith only [atSecond, restNonneg]
  have baseTruncation : (∫ x in (0 : ℝ)..R, poissonThreeBranchHalf A C D x) ≤
      2 * C + C * log (A * D / C ^ 2) := by
    rw [poissonThreeBranchHalf_truncated A_pos C_pos D_pos separated tailLe]
    exact sub_le_self _ (div_nonneg D_pos.le (secondPositive.trans_le tailLe).le)
  calc
    _ = (∫ x in (0 : ℝ)..second, poissonThreeBranchHalf A C D x * (0.2 + log (4 + x))) +
        (∫ x in second..R, poissonThreeBranchHalf A C D x * (0.2 + log (4 + x))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals frontIntegrable tailIntegrable]
    _ ≤ (∫ x in (0 : ℝ)..second, poissonThreeBranchHalf A C D x) * logBase +
        ((∫ x in second..R, poissonThreeBranchHalf A C D x) * logBase + C) :=
      add_le_add frontBound (tailBound.trans (add_le_add le_rfl tailExtraBound))
    _ = ((∫ x in (0 : ℝ)..second, poissonThreeBranchHalf A C D x) +
        (∫ x in second..R, poissonThreeBranchHalf A C D x)) * logBase + C := by ring
    _ = (∫ x in (0 : ℝ)..R, poissonThreeBranchHalf A C D x) * logBase + C := by
      rw [intervalIntegral.integral_add_adjacent_intervals (localIntegrable 0 second) (localIntegrable second R)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right baseTruncation logBase_nonneg) le_rfl

private theorem poissonThreeBranchHalf_weighted {A C D : ℝ}
    (A_pos : 0 < A) (C_pos : 0 < C) (D_pos : 0 < D) (separated : C ^ 2 ≤ A * D) :
    IntegrableOn (fun x => poissonThreeBranchHalf A C D x * (0.2 + log (4 + x))) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), poissonThreeBranchHalf A C D x * (0.2 + log (4 + x))) ≤
        (2 * C + C * log (A * D / C ^ 2)) * (0.2 + log (4 + D / C)) + C := by
  let weighted (x : ℝ) := poissonThreeBranchHalf A C D x * (0.2 + log (4 + x))
  let estimate := (2 * C + C * log (A * D / C ^ 2)) * (0.2 + log (4 + D / C)) + C
  have eventuallyBounded : ∀ᶠ R : ℝ in atTop, (∫ x in (0 : ℝ)..R, weighted x) ≤ estimate :=
    (eventually_ge_atTop (D / C)).mono (fun R hR => poissonThreeBranchHalf_weighted_truncated A_pos C_pos D_pos separated hR)
  have locallyIntegrable (R : ℝ) : IntegrableOn weighted (Ioc 0 R) := by
    by_cases nonneg : 0 ≤ R
    · exact (poissonThreeBranchHalf_weighted_local C_pos.le D_pos.le le_rfl nonneg).1
    · simp [Ioc_eq_empty_of_le (le_of_not_ge nonneg)]
  have normBounded : ∀ᶠ R : ℝ in atTop, (∫ x in (0 : ℝ)..R, ‖weighted x‖) ≤ estimate := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventuallyBounded] with R R_nonneg bounded
    refine (le_of_eq (intervalIntegral.integral_congr ?_)).trans bounded
    rw [uIcc_of_le R_nonneg]
    intro x hx
    have logNonneg : 0 ≤ log (4 + x) := Real.log_nonneg (by linarith [hx.1])
    exact Real.norm_of_nonneg (mul_nonneg (poissonThreeBranchHalf_nonneg A_pos.le C_pos.le D_pos.le x) (by linarith))
  have finite : IntegrableOn weighted (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded estimate 0 locallyIntegrable tendsto_id normBounded
  exact ⟨finite, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 finite tendsto_id) eventuallyBounded⟩

set_option maxHeartbeats 3000000 in
/-- Integrability, exact mass, and the R009 logarithmic charge for the even Fourier envelope. -/
theorem poissonThreeBranchEnvelope_integrals {A C D : ℝ}
    (A_pos : 0 < A) (C_pos : 0 < C) (D_pos : 0 < D) (separated : C ^ 2 ≤ A * D) (Cstar : ℝ) :
    Integrable (poissonThreeBranchEnvelope A C D) ∧
    Integrable (fun x => poissonThreeBranchEnvelope A C D x * (0.2 + log (4 + |x|))) ∧
    poissonEnvelopeMass (poissonThreeBranchEnvelope A C D) = (2 * C + C * log (A * D / C ^ 2)) / π ∧
    0 < poissonEnvelopeMass (poissonThreeBranchEnvelope A C D) ∧
    poissonEnvelopeCharge (poissonThreeBranchEnvelope A C D) 0 Cstar ≤
      Cstar + poissonEnvelopeMass (poissonThreeBranchEnvelope A C D) * (0.2 + log (4 + D / C)) + C / π := by
  have mass := poissonThreeBranchHalf_mass A_pos C_pos D_pos separated
  have weighted := poissonThreeBranchHalf_weighted A_pos C_pos D_pos separated
  have wholeMass : poissonEnvelopeMass (poissonThreeBranchEnvelope A C D) = (2 * C + C * log (A * D / C ^ 2)) / π := by
    unfold poissonEnvelopeMass poissonThreeBranchEnvelope
    rw [integral_comp_abs, mass.2]
    ring
  have massPositive : 0 < poissonEnvelopeMass (poissonThreeBranchEnvelope A C D) := by
    rw [wholeMass]
    have logNonneg : 0 ≤ log (A * D / C ^ 2) := Real.log_nonneg ((one_le_div (sq_pos_of_pos C_pos)).2 separated)
    exact div_pos (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg C_pos.le logNonneg)) pi_pos
  have wholeIntegrable : Integrable (poissonThreeBranchEnvelope A C D) := by
    change Integrable (fun x : ℝ => poissonThreeBranchHalf A C D |x|)
    exact integrable_poisson_abs mass.1
  have wholeWeightedIntegrable :
      Integrable (fun x : ℝ => poissonThreeBranchEnvelope A C D x * (0.2 + log (4 + |x|))) := by
    let weightedHalf (x : ℝ) := poissonThreeBranchHalf A C D x * (0.2 + log (4 + x))
    change Integrable (fun x : ℝ => weightedHalf |x|)
    exact integrable_poisson_abs weighted.1
  refine ⟨wholeIntegrable, wholeWeightedIntegrable, wholeMass, massPositive, ?_⟩
  unfold poissonEnvelopeCharge
  simp only [zero_add]
  rw [wholeMass]
  change Cstar + (∫ x : ℝ, poissonThreeBranchHalf A C D |x| * (0.2 + log (4 + |x|))) / (2 * π) ≤ _
  rw [integral_comp_abs (f := fun x => poissonThreeBranchHalf A C D x * (0.2 + log (4 + x)))]
  have comparison := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left weighted.2 (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity : 0 ≤ 2 * π)
  calc
    _ ≤ Cstar + (2 * ((2 * C + C * log (A * D / C ^ 2)) * (0.2 + log (4 + D / C)) + C)) / (2 * π) :=
      add_le_add le_rfl comparison
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring


#print axioms poissonThreeBranchEnvelope_integrals

end
end ChenSections.MiddleRevised
