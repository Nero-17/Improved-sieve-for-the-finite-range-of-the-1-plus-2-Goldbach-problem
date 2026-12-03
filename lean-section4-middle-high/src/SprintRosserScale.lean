import SprintRosserIntegralSlice
import ChenSections.UpperMassProofRecurrence

namespace UnifiedSievePilot

open MeasureTheory Set
open ChenSections.UpperMassProof
open scoped ENNReal

noncomputable section

theorem rosserTestValue_eq_prefixTest {rank : ℕ} (labels : Fin (rank + 1) → ℝ)
    (position : Fin (rank + 1)) : rosserTestValue labels position = prefixTest labels position := by
  classical
  unfold rosserTestValue prefixTest
  have splitInclusive : (∑ i ∈ Finset.Iic position, labels i) =
      (∑ i : Fin (rank + 1), if i < position then labels i else 0) + labels position := by
    have term (i : Fin (rank + 1)) : (if i ≤ position then labels i else 0) =
        (if i < position then labels i else 0) + (if i = position then labels i else 0) := by
      rcases lt_trichotomy i position with smaller | rfl | larger
      · simp [smaller, smaller.le, smaller.ne]
      · simp
      · simp [larger, not_le_of_gt larger, not_lt_of_ge larger.le, larger.ne.symm]
    calc
      _ = ∑ i : Fin (rank + 1), if i ≤ position then labels i else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
      _ = _ := by simp_rw [term, Finset.sum_add_distrib]; simp
  rw [splitInclusive]
  ring

private theorem rosserTestValue_scale {rank : ℕ} (scale : ℝ) (labels : Fin (rank + 1) → ℝ)
    (position : Fin (rank + 1)) : rosserTestValue (scale • labels) position =
      scale * rosserTestValue labels position := by
  unfold rosserTestValue
  simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  have sumScale : (∑ i : Fin (rank + 1), if i < position then scale * labels i else 0) =
      ∑ i : Fin (rank + 1), scale * (if i < position then labels i else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  rw [sumScale]
  ring

private theorem rosserDensity_scale {rank : ℕ} {scale : ℝ} (positive : 0 < scale)
    (labels : Fin (rank + 1) → ℝ) :
    continuousFirstRejectionDensity rank (scale • labels) =
      ENNReal.ofReal (scale⁻¹ ^ (rank + 2)) * prefixKernel labels := by
  unfold continuousFirstRejectionDensity prefixKernel
  rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr positive.le) _)]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_inv_rev, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, pow_add]
  ring

theorem continuousFirstRejectionDomain_scale_iff (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) {scale : ℝ} (positive : 0 < scale) (labels : Fin (rank + 1) → ℝ) :
    scale • labels ∈ continuousFirstRejectionDomain startsTested rank level lower upper ↔
      labels ∈ continuousFirstRejectionDomain startsTested rank (level / scale) (lower / scale) (upper / scale) := by
  constructor
  · rintro ⟨bounds, ordered, passes, final, fails⟩
    refine ⟨?_, ?_, ?_, final, ?_⟩
    · intro i
      have below : lower ≤ scale * labels i := (bounds i).1
      have above : scale * labels i < upper := (bounds i).2
      exact ⟨(div_le_iff₀ positive).mpr (by simpa only [mul_comm] using below),
        (lt_div_iff₀ positive).mpr (by simpa only [mul_comm] using above)⟩
    · intro i j precedes
      have less : scale * labels j < scale * labels i := ordered precedes
      exact lt_of_mul_lt_mul_left less positive.le
    · intro i earlier tested
      have earlierPass := passes i earlier tested
      rw [rosserTestValue_scale] at earlierPass
      exact (lt_div_iff₀ positive).mpr (by simpa only [mul_comm] using earlierPass)
    · rw [rosserTestValue_scale] at fails
      exact (div_le_iff₀ positive).mpr (by simpa only [mul_comm] using fails)
  · rintro ⟨bounds, ordered, passes, final, fails⟩
    refine ⟨?_, ?_, ?_, final, ?_⟩
    · intro i
      exact ⟨by simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using
          (div_le_iff₀ positive).mp (bounds i).1,
        by simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using
          (lt_div_iff₀ positive).mp (bounds i).2⟩
    · intro i j precedes
      exact mul_lt_mul_of_pos_left (ordered precedes) positive
    · intro i earlier tested
      rw [rosserTestValue_scale]
      simpa only [mul_comm] using (lt_div_iff₀ positive).mp (passes i earlier tested)
    · rw [rosserTestValue_scale]
      simpa only [mul_comm] using (div_le_iff₀ positive).mp fails

/-- Scaling all labels by a common positive number changes only the
reciprocal-square terminal mass, leaving the preceding logarithmic measures
unchanged. This converts the actual cutoff to the numerical lower level 1. -/
theorem continuousFirstRejectionAtRank_scale (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) {scale : ℝ} (positive : 0 < scale) :
    continuousFirstRejectionAtRank startsTested rank level lower upper =
      ENNReal.ofReal scale⁻¹ *
        continuousFirstRejectionAtRank startsTested rank (level / scale) (lower / scale) (upper / scale) := by
  let physical := continuousFirstRejectionIntegrand startsTested rank level lower upper
  let normalized := continuousFirstRejectionIntegrand startsTested rank (level / scale) (lower / scale) (upper / scale)
  have integrand (labels : Fin (rank + 1) → ℝ) : physical (scale • labels) =
      ENNReal.ofReal (scale⁻¹ ^ (rank + 2)) * normalized labels := by
    unfold physical normalized continuousFirstRejectionIntegrand
    have same := continuousFirstRejectionDomain_scale_iff startsTested rank level lower upper positive labels
    by_cases member : labels ∈ continuousFirstRejectionDomain startsTested rank
        (level / scale) (lower / scale) (upper / scale)
    · rw [indicator_of_mem member, indicator_of_mem (same.mpr member)]
      exact rosserDensity_scale positive labels
    · rw [indicator_of_notMem member, indicator_of_notMem (fun m => member (same.mp m)), mul_zero]
  have measurable : Measurable physical := measurable_continuousFirstRejectionIntegrand _ _ _ _ _
  have reciprocal : ENNReal.ofReal (scale ^ (rank + 1)) *
      ENNReal.ofReal ((scale ^ (rank + 1))⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg positive.le _),
      mul_inv_cancel₀ (pow_ne_zero _ positive.ne'), ENNReal.ofReal_one]
  have residual : ENNReal.ofReal (scale ^ (rank + 1)) *
      ENNReal.ofReal (scale⁻¹ ^ (rank + 2)) = ENNReal.ofReal scale⁻¹ := by
    rw [← ENNReal.ofReal_mul (pow_nonneg positive.le _)]
    congr 1
    have power : scale⁻¹ ^ (rank + 2) = (scale ^ (rank + 1))⁻¹ * scale⁻¹ := by
      rw [show rank + 2 = (rank + 1) + 1 by omega, pow_succ, inv_pow]
    rw [power, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ positive.ne'), one_mul]
  have original : continuousFirstRejectionAtRank startsTested rank level lower upper =
      ∫⁻ labels, physical labels := by
    unfold physical continuousFirstRejectionAtRank continuousFirstRejectionIntegrand
    rw [lintegral_indicator (measurable_continuousFirstRejectionDomain _ _ _ _ _)]
  have normalizedIntegral : continuousFirstRejectionAtRank startsTested rank
      (level / scale) (lower / scale) (upper / scale) = ∫⁻ labels, normalized labels := by
    unfold normalized continuousFirstRejectionAtRank continuousFirstRejectionIntegrand
    rw [lintegral_indicator (measurable_continuousFirstRejectionDomain _ _ _ _ _)]
  calc
    _ = ∫⁻ labels, physical labels := original
    _ = ENNReal.ofReal (scale ^ (rank + 1)) * ∫⁻ labels, physical (scale • labels) := by
      rw [scaledIntegral scale positive physical measurable, ← mul_assoc, reciprocal, one_mul]
    _ = _ := by
      simp_rw [integrand]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, residual, normalizedIntegral]

/-- At a positive top, the restricted unscaled continuous rejection is at
most the unrestricted calibrated geometric term divided by that top. -/
theorem continuousFirstRejectionAtRank_le_geometric (startsTested : Bool) (rank : ℕ)
    (capacity : ℝ) {top : ℝ} (topPositive : 0 < top) :
    continuousFirstRejectionAtRank startsTested rank capacity 1 top ≤
      ENNReal.ofReal top⁻¹ * geometricTerm rank (capacity / top) := by
  rw [continuousFirstRejectionAtRank_scale startsTested rank capacity 1 top topPositive,
    div_self topPositive.ne']
  apply mul_le_mul_of_nonneg_left _ zero_le
  unfold continuousFirstRejectionAtRank geometricTerm geometricIntegrand continuousFirstRejectionDensity prefixKernel
  rw [lintegral_indicator ((measurable_firstRejection _ _).inter (measurable_orderedSimplex _))]
  apply lintegral_mono_set
  rintro labels ⟨bounds, order, previous, tested, fails⟩
  constructor
  · apply firstRejection_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [rosserTestValue_eq_prefixTest] using fails
    · intro position earlier sameParity
      have positionTested : rosserLevelTested startsTested position := by
        unfold rosserLevelTested at tested ⊢
        exact sameParity.trans tested
      have pass := previous position (by exact earlier) positionTested
      simpa only [rosserTestValue_eq_prefixTest] using pass
  · exact ⟨order.antitone, fun i => (one_div_pos.mpr topPositive).trans_le (bounds i).1,
      fun i => (bounds i).2.le⟩
#print axioms continuousFirstRejectionAtRank_le_geometric
#print axioms continuousFirstRejectionAtRank_scale

end

end UnifiedSievePilot

