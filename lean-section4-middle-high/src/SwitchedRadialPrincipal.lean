import SwitchedRadialShortSum

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def switchedRadialPrincipal (length : ℝ) : ℝ :=
  ∑ p ∈ switchedRadialShortIndices.filter (fun p : ℕ => (3 / 32) * length < log (p : ℝ)),
    (1 : ℝ) / p * switchedRadialFrozenKernel length (log (p : ℝ))

def switchedRadialBeforeCutoff : ℝ :=
  ∑ p ∈ switchedRadialShortIndices, (1 : ℝ) / p * switchedRadialFrozenKernel 46.67 (log (p : ℝ))

private theorem switchedRadialIndex_logBounds {p : ℕ} (member : p ∈ switchedRadialShortIndices) :
    log (p : ℝ) ∈ Set.Icc switchedRadialShortStart switchedRadialShortEnd := by
  obtain ⟨within, prime, above⟩ := mem_filter.mp member
  have atLeast : 79 ≤ p := by
    by_contra! below
    interval_cases p <;> exact (by decide : ¬Nat.Prime _) prime
  have atLeastReal : (79 : ℝ) ≤ p := by exact_mod_cast atLeast
  have primePositive : (0 : ℝ) < p := by exact_mod_cast prime.pos
  have floorBound : p ≤ ⌊exp switchedRadialShortEnd⌋₊ := by
    have := mem_range.mp within
    omega
  refine ⟨?_, ?_⟩
  · exact switchedRadial_cutoff79_position.1.le.trans (log_le_log (by norm_num) atLeastReal)
  · exact (log_le_iff_le_exp primePositive).mpr ((Nat.le_floor_iff (exp_pos _).le).mp floorBound)

theorem switchedRadialBeforeCutoff_nonnegative : 0 ≤ switchedRadialBeforeCutoff := by
  unfold switchedRadialBeforeCutoff
  exact sum_nonneg fun p _ => mul_nonneg (by positivity)
    (switchedRadialFrozenKernel_nonnegative (by norm_num) _)

private theorem switchedRadialShortIndices_within :
    switchedRadialShortIndices.filter (fun p : ℕ => log (p : ℝ) ∈
      Set.Icc switchedRadialShortStart switchedRadialShortEnd) = switchedRadialShortIndices := by
  apply filter_eq_self.mpr
  exact fun _ member => switchedRadialIndex_logBounds member

theorem switchedRadial_beforeCutoff_le_signedPrice
    (analyticTail : ∀ x : ℝ, 4617 ≤ x →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤ switchedRadialAnalyticHeight x) :
    switchedRadialBeforeCutoff ≤
      (∫ u in switchedRadialShortStart..switchedRadialShortEnd, switchedRadialFrozenKernel 46.67 u / u) +
        (switchedRadialStartAtom : ℝ) * switchedRadialFrozenKernel 46.67 switchedRadialShortStart -
        ∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => log (n : ℝ) ∈
          Set.Icc switchedRadialShortStart switchedRadialShortEnd),
          ((switchedRadialRefundTicks n : ℝ) / switchedRadialTick) *
            switchedRadialFrozenKernel 46.67 (log (n : ℝ)) := by
  have result := switchedRadial_shortSum_le_signedPrice analyticTail
  rwa [switchedRadialShortIndices_within] at result

theorem switchedRadial_beforeCutoff_le_signedPrice_of_tailWindows
    (finiteTail : ∀ x : ℝ, 4617 ≤ x → x < 15100000 →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
        (switchedRadialFiniteTailHeight x : ℝ) / switchedRadialTick) :
    switchedRadialBeforeCutoff ≤
      (∫ u in switchedRadialShortStart..switchedRadialShortEnd, switchedRadialFrozenKernel 46.67 u / u) +
        (switchedRadialStartAtom : ℝ) * switchedRadialFrozenKernel 46.67 switchedRadialShortStart -
        ∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => log (n : ℝ) ∈
          Set.Icc switchedRadialShortStart switchedRadialShortEnd),
          ((switchedRadialRefundTicks n : ℝ) / switchedRadialTick) *
            switchedRadialFrozenKernel 46.67 (log (n : ℝ)) := by
  have result := switchedRadial_shortSum_le_signedPrice_of_pointwise fun t within above =>
    finiteTail (exp t) above ((exp_le_exp.mpr within.2).trans_lt switchedRadial_shortEnd_exp_lt_finiteTail)
  rwa [switchedRadialShortIndices_within] at result

private theorem switchedRadialPrincipal_le_frozen {length : ℝ}
    (lower : 46.43 ≤ length) (upper : length ≤ 46.67)
    (shortIndices : Finset ℕ) (subset : shortIndices ⊆ switchedRadialShortIndices) :
    (∑ p ∈ shortIndices, (1 : ℝ) / p * switchedRadialFrozenKernel length (log (p : ℝ))) ≤
      ∑ p ∈ shortIndices, (1 : ℝ) / p * switchedRadialFrozenKernel 46.67 (log (p : ℝ)) := by
  apply sum_le_sum
  intro p member
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have logLower : 0 ≤ log (p : ℝ) :=
    (by norm_num [switchedRadialShortStart] : 0 ≤ switchedRadialShortStart).trans
      (switchedRadialIndex_logBounds (subset member)).1
  exact switchedRadialFrozenKernel_mono_length (by linarith) upper logLower

theorem switchedRadialPrincipal_le_before_after_switch {length volume : ℝ}
    (lower : 46.43 ≤ length) (upper : length ≤ 46.67) (volumePositive : 0 < volume)
    (certificate : switchedRadialBeforeCutoff ≤ 0.24175) :
    switchedRadialPrincipal length /
        (volume * if log (79 : ℝ) ≤ (3 / 32) * length then (77 : ℝ) / 78 else 1) ≤
      switchedRadialBeforeCutoff / volume := by
  let admitted := switchedRadialShortIndices.filter (fun p : ℕ => (3 / 32) * length < log (p : ℝ))
  have subset : admitted ⊆ switchedRadialShortIndices := filter_subset _ _
  have compare := switchedRadialPrincipal_le_frozen lower upper admitted subset
  have nonnegative (p : ℕ) :
      0 ≤ (1 : ℝ) / p * switchedRadialFrozenKernel 46.67 (log (p : ℝ)) :=
    mul_nonneg (by positivity) (switchedRadialFrozenKernel_nonnegative (by norm_num) _)
  split_ifs with jumped
  · have no79 : 79 ∉ admitted := fun member => not_lt_of_ge jumped (mem_filter.mp member).2
    have contains79 : 79 ∈ switchedRadialShortIndices := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_, by decide, by decide⟩
      have just : log (79 : ℝ) ≤ switchedRadialShortEnd :=
        switchedRadial_cutoff79_position.2.trans (by norm_num [switchedRadialShortEnd])
      have expBound := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 79)).mp just
      have floorBound : 79 ≤ ⌊exp switchedRadialShortEnd⌋₊ :=
        (Nat.le_floor_iff (exp_pos _).le).mpr (by exact_mod_cast expBound)
      omega
    have included : insert 79 admitted ⊆ switchedRadialShortIndices :=
      insert_subset contains79 subset
    have sumBound := sum_le_sum_of_subset_of_nonneg included fun p _ _ => nonnegative p
    rw [sum_insert no79] at sumBound
    apply switchedRadial_79_price_le_before volumePositive certificate
    rw [one_div_mul_eq_div] at sumBound
    change switchedRadialFrozenKernel 46.67 (log (79 : ℝ)) / 79 + _ ≤ _ at sumBound
    change switchedRadialFrozenKernel 46.67 (log (79 : ℝ)) / 79 ≤
      (∑ p ∈ switchedRadialShortIndices, (1 : ℝ) / p * switchedRadialFrozenKernel 46.67 (log (p : ℝ))) -
        ∑ p ∈ admitted, (1 : ℝ) / p * switchedRadialFrozenKernel length (log (p : ℝ))
    linarith only [sumBound, compare]
  · rw [mul_one]
    apply (div_le_div_iff_of_pos_right volumePositive).mpr
    exact compare.trans (sum_le_sum_of_subset_of_nonneg subset fun p _ _ => nonnegative p)

#print axioms switchedRadialPrincipal_le_before_after_switch

end
end UnifiedSievePilot
