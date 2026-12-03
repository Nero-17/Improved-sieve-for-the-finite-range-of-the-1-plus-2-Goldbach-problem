import SprintCentralOrdinaryCutoffPhysical
import SprintCentralOrdinaryCutoffHarmonic

namespace UnifiedSievePilot

open Real Finset ChenSections ChenSections.MiddleRevised
open scoped Classical

open private centralOrdinary_cutoffPrimeShift_le centralOrdinary_cutoffPrimeWindow
  from SprintCentralOrdinaryCutoffPhysical
open private centralOrdinary_cutoff_at108_ge from SprintCentralOrdinaryCutoffHarmonic
open private quotientExcess quotientExcess_zero lower_log_seven from SprintTailOrdinaryCutoffPrice

noncomputable section

private theorem centralOrdinary_cutoff_floor_bound {base : ℝ} (lower : 81 / 8 ≤ base) :
    (24587 : ℝ) ≤ (⌊exp base⌋₊ : ℝ) := by
  have wide := centralOrdinary_cutoff_at108_ge.trans (exp_le_exp.mpr lower)
  exact_mod_cast (Nat.le_floor (by exact_mod_cast wide) : 24587 ≤ ⌊exp base⌋₊)

private theorem centralOrdinary_cutoff_reciprocal_window [GeneralizedRiemannHypothesis] {base reach : ℝ}
    (baseLower : 81 / 8 ≤ base) (reachNonnegative : 0 ≤ reach) :
    (∑ p ∈ (Ioc ⌊exp base⌋₊ ⌊exp (base + reach)⌋₊).filter Nat.Prime, 1 / ((p : ℝ) - 2)) ≤
      reach / base + 0.0016 := by
  have basePositive : 0 < base := by linarith only [baseLower]
  have exponentOrder : exp base ≤ exp (base + reach) := exp_le_exp.mpr (by linarith only [reachNonnegative])
  have firstBound : (201 : ℝ) ≤ exp base :=
    (by norm_num : (201 : ℝ) ≤ 24587).trans (centralOrdinary_cutoff_at108_ge.trans (exp_le_exp.mpr baseLower))
  have raw := centralOrdinary_cutoffHarmonic_le (exp_le_exp.mpr baseLower) exponentOrder
  unfold reciprocalPrimeMass at raw
  rw [log_exp, log_exp] at raw
  have logBound := log_le_sub_one_of_pos (div_pos (by linarith only [basePositive, reachNonnegative]) basePositive :
    0 < (base + reach) / base)
  rw [log_div (by linarith only [basePositive, reachNonnegative]) basePositive.ne', add_div, div_self basePositive.ne'] at logBound
  have shifted := centralOrdinary_cutoffPrimeShift_le firstBound exponentOrder
  have fee : (201 / 100 : ℝ) / (⌊exp base⌋₊ : ℝ) ≤ 0.0001 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (centralOrdinary_cutoff_floor_bound baseLower)).trans (by norm_num)
  rw [sum_sub_distrib] at shifted
  linarith only [raw, shifted, logBound, fee]

private theorem centralOrdinary_cutoff_nonunit_price [GeneralizedRiemannHypothesis] {base radius : ℝ}
    (baseLower : 81 / 8 ≤ base) (radiusPositive : 0 < radius) :
    let reach := max 0 (log radius - base - 1.94)
    centralOrdinaryCutoffNonunit radius (exp base) ≤
      (reach / base + 0.0016) * (0.374 + 0.311 * reach) := by
  intro reach
  let primes : Finset ℕ := sprintTailOrdinaryAboveCutoffPrimes radius (exp base)
  let active : Finset ℕ := primes.filter (fun p : ℕ => (p : ℝ) ≤ exp (base + reach))
  let coefficient := (0.374 : ℝ) + 0.311 * reach
  have reachNonnegative : 0 ≤ reach := le_max_left _ _
  have coefficientNN : 0 ≤ coefficient := by unfold coefficient; positivity
  have basePositive : 0 < base := by linarith only [baseLower]
  have cutLarge : (201 : ℝ) ≤ exp base := (by norm_num : (201 : ℝ) ≤ 24587).trans
    (centralOrdinary_cutoff_at108_ge.trans (exp_le_exp.mpr baseLower))
  have data (p : ℕ) (member : p ∈ primes) :
      p.Prime ∧ exp base < (p : ℝ) ∧ (p : ℝ) ≤ radius := by
    obtain ⟨range, prime, above⟩ := mem_filter.mp member
    exact ⟨prime, above, (Nat.le_floor_iff radiusPositive.le).mp (Nat.lt_succ_iff.mp (mem_range.mp range))⟩
  have point (p : ℕ) (member : p ∈ primes) :
      quotientExcess (radius / (p : ℝ)) ≤ if p ∈ active then coefficient else 0 := by
    obtain ⟨prime, above, below⟩ := data p member
    have positive : 0 < (p : ℝ) := Nat.cast_pos.mpr prime.pos
    have quotientLarge := (one_le_div positive).mpr below
    by_cases small : radius / (p : ℝ) < 7
    · rw [quotientExcess_zero quotientLarge small]
      split <;> simp_all
    have quotientActual : (7 : ℝ) ≤ radius / (p : ℝ) := le_of_not_gt small
    have logBound : log ((radius / (p : ℝ)) / 7) = log radius - log (p : ℝ) - log 7 := by
      rw [log_div (div_pos radiusPositive positive).ne' (by norm_num), log_div radiusPositive.ne' positive.ne']
    have logAbove := (lt_log_iff_exp_lt positive).mpr above
    have logRadiusBound : log radius - base - 1.94 ≤ reach := le_max_right _ _
    have activePrime : p ∈ active := mem_filter.mpr ⟨member, (log_le_iff_le_exp positive).mp (by
      have charge := log_le_log (by norm_num : (0 : ℝ) < 7) quotientActual
      rw [log_div radiusPositive.ne' positive.ne'] at charge
      linarith only [logRadiusBound, lower_log_seven, charge])⟩
    rw [if_pos activePrime]
    have actual := sprintTailOrdinaryQuotientHarmonic_excess quotientActual
    change quotientExcess (radius / (p : ℝ)) ≤ _ at actual
    rw [logBound] at actual
    unfold coefficient
    linarith only [actual, logAbove, lower_log_seven, logRadiusBound]
  have price (p : ℕ) (member : p ∈ primes) : 0 ≤ 1 / ((p : ℝ) - 2) := by
    have above := (data p member).2.1
    exact div_nonneg zero_le_one (by linarith only [above, cutLarge])
  have activeIncluded : active ⊆ (Ioc ⌊exp base⌋₊ ⌊exp (base + reach)⌋₊).filter Nat.Prime := by
    intro p member
    have info := data p (mem_filter.mp member).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr info.2.1,
      Nat.le_floor (mem_filter.mp member).2⟩, info.1⟩
  unfold centralOrdinaryCutoffNonunit
  change (∑ p ∈ primes, _) ≤ _
  calc
    _ ≤ ∑ p ∈ primes, (1 / ((p : ℝ) - 2)) * (if p ∈ active then coefficient else 0) :=
      sum_le_sum (fun p member => mul_le_mul_of_nonneg_left (point p member) (price p member))
    _ = (∑ p ∈ active, 1 / ((p : ℝ) - 2)) * coefficient := by
      rw [sum_mul, sum_filter]
      apply sum_congr rfl
      intro p member
      by_cases before : (p : ℝ) ≤ exp (base + reach) <;> simp [active, member, before]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg activeIncluded (fun p member _ => ?_)).trans
        (centralOrdinary_cutoff_reciprocal_window baseLower reachNonnegative)) coefficientNN
      have large := (Nat.floor_lt (exp_pos _).le).mp (mem_Ioc.mp (mem_filter.mp member).1).1
      exact div_nonneg zero_le_one (by linarith only [large, cutLarge])

def centralOrdinaryMiddleCutoffPrice (base logRadius : ℝ) : ℝ :=
  let width := max 0 (logRadius - base)
  let reach := max 0 (width - 1.94)
  (width - 1 + exp (-width)) / base + 0.0015 * (1 - exp (-width)) + 0.000082 +
    (reach / base + 0.0016) * (0.374 + 0.311 * reach)

/-- Sharp physical denominator loss for all radii above the central
cutoff. The unit-column subtraction and all nonunit quotients are paid. -/
theorem centralOrdinary_cutoffLate_price [GeneralizedRiemannHypothesis] {base radius : ℝ}
    (baseLower : 81 / 8 ≤ base) (radiusPositive : 0 < radius) :
    sprintChordSquareNormalizer radius radius - sprintChordSquareNormalizer radius (exp base) ≤
      centralOrdinaryMiddleCutoffPrice base (log radius) := by
  have basePositive : 0 < base := by linarith only [baseLower]
  rcases le_or_gt radius (exp base) with before | after
  · have width : max 0 (log radius - base) = 0 := max_eq_left (sub_nonpos.mpr
      (by simpa using log_le_log radiusPositive before))
    have compared := sprintChordSquareNormalizer_mono radiusPositive (le_rfl : radius ≤ radius) before
    unfold centralOrdinaryMiddleCutoffPrice
    dsimp only
    rw [width]
    norm_num
    linarith only [compared]
  have ordered := after.le
  have width : max 0 (log radius - base) = log radius - base := max_eq_right (sub_nonneg.mpr
    (by simpa only [log_exp] using log_le_log (exp_pos _) ordered))
  have cutLarge : (201 : ℝ) ≤ exp base := (by norm_num : (201 : ℝ) ≤ 24587).trans
    (centralOrdinary_cutoff_at108_ge.trans (exp_le_exp.mpr baseLower))
  have actual := centralOrdinary_cutoffNormalizer_loss cutLarge ordered
    (fun x member => centralOrdinary_cutoffHarmonic_le (exp_le_exp.mpr baseLower) member.1)
  rw [log_exp] at actual
  have ratio : exp base / radius = exp (-(log radius - base)) := by
    rw [neg_sub, exp_sub, exp_log radiusPositive]
  rw [ratio] at actual
  have shifted : (201 / 100 : ℝ) / (⌊exp base⌋₊ : ℝ) ≤ 0.000082 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (centralOrdinary_cutoff_floor_bound baseLower)).trans (by norm_num)
  have nonunit := centralOrdinary_cutoff_nonunit_price baseLower radiusPositive
  unfold centralOrdinaryMiddleCutoffPrice
  dsimp only at nonunit ⊢
  rw [width]
  linarith only [actual, shifted, nonunit]

#print axioms centralOrdinary_cutoffLate_price

end
end UnifiedSievePilot
