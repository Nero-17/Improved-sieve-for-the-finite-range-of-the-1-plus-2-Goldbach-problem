import SprintTailOrdinaryCutoffColumns
import SprintTailOrdinaryCutoffReciprocal
import SprintTailOrdinaryQuotientHarmonic
import SprintTailOrdinaryDenominatorScalar

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical

noncomputable section

private def quotientExcess (bound : ℝ) : ℝ :=
  ∑ index ∈ (sprintChordSquareSupport bound bound).filter (fun index => 1 < index),
    1 / sprintChordSquareFactor index

private theorem quotientFull {bound : ℝ} (large : 1 ≤ bound) :
    (∑ index ∈ sprintChordSquareSupport bound bound, 1 / sprintChordSquareFactor index) =
      1 + quotientExcess bound := by
  have one : 1 ∈ sprintChordSquareSupport bound bound := by
    exact sprintTailOrdinarySquareSupport_of_bound (by simp) (by simp) (by exact_mod_cast large)
  have eq : sprintChordSquareSupport bound bound =
      insert 1 ((sprintChordSquareSupport bound bound).filter (fun index => 1 < index)) := by
    ext index
    simp only [mem_insert, mem_filter]
    constructor
    · intro member
      have positive := Nat.pos_of_ne_zero (mem_filter.mp member).2.1.ne_zero
      exact Or.imp_right (fun greater => ⟨member, greater⟩) (show index = 1 ∨ 1 < index by omega)
    · rintro (rfl | ⟨member,_⟩)
      · exact one
      · exact member
  unfold quotientExcess
  conv_lhs => rw [eq]
  rw [sum_insert (by simp)]
  simp [sprintChordSquareFactor]

private theorem quotientExcess_zero {bound : ℝ} (large : 1 ≤ bound) (small : bound < 7) :
    quotientExcess bound = 0 := by
  unfold quotientExcess
  apply sum_eq_zero
  intro index member
  obtain ⟨included, above⟩ := mem_filter.mp member
  have within := (mem_range.mp (mem_filter.mp included).1)
  have below : index < 7 :=
    (Nat.lt_succ_iff.mp within).trans_lt ((Nat.floor_lt (by linarith only [large])).mpr small)
  have check : ∀ i : Fin 7, i.val.Coprime 30 → i.val = 1 := by decide +kernel
  have equal : index = 1 := check ⟨index,below⟩ (mem_filter.mp included).2.2.1
  exact False.elim ((not_lt_of_ge equal.le) above)

private theorem lower_log_seven : (1.94 : ℝ) ≤ log 7 := by
  have approx := ordinaryRationalLog_sound (input := 7) (scale := 2) (by decide) 8
  have check : (194 / 100 : ℚ) ≤ (ordinaryRationalLog 7 2 8).1 := by decide +kernel
  have rounded := ((Rat.cast_le (K := ℝ)).mpr check).trans approx.1
  norm_num at rounded ⊢
  exact rounded

private theorem cutoff_interval_of_inequalities {left right : ℝ} {p : ℕ} (prime : p.Prime)
    (above : exp left < (p : ℝ)) (below : (p : ℝ) ≤ exp right) :
    p ∈ (Ioc ⌊exp left⌋₊ ⌊exp right⌋₊).filter Nat.Prime := by
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr above, Nat.le_floor below⟩, prime⟩

set_option maxHeartbeats 1500000 in
/-- The actual omitted squarefree mass is priced by the unit quotient
and two logarithmic intervals of nonunit quotients. -/
theorem sprintTailOrdinaryOmittedSquareMass_price [GeneralizedRiemannHypothesis] {length radius : ℝ}
    (tail : 280 ≤ length) (radiusPositive : 0 < radius) :
    sprintTailOrdinaryOmittedSquareMass radius (exp ((3 / 32) * length)) ≤
      sprintTailOrdinaryCutoffPrice length (log radius) := by
  let base := (3 / 32) * length
  let beyond := max 0 (log radius - base)
  let reach := max 0 (beyond - 1.94)
  let middle := base + reach / 2
  let stop := base + reach
  let primes := sprintTailOrdinaryAboveCutoffPrimes radius (exp base)
  let first := primes.filter (fun p : ℕ => (p : ℝ) ≤ exp middle)
  let second := primes.filter (fun p : ℕ => exp middle < (p : ℝ) ∧ (p : ℝ) ≤ exp stop)
  let reciprocal (p : ℕ) := 1 / ((p : ℝ) - 2)
  let lowFee := 0.374 + 0.311 * reach
  let highFee := 0.374 + 0.311 * (reach / 2)
  have lengthPositive : 0 < length := by linarith only [tail]
  have baseLarge : 26.25 ≤ base := by unfold base; linarith only [tail]
  have basePos : 0 < base := by linarith only [baseLarge]
  have reachNN : 0 ≤ reach := le_max_left _ _
  have beyondNN : 0 ≤ beyond := le_max_left _ _
  have baseMid : base ≤ middle := by unfold middle; linarith only [reachNN]
  have midStop : middle ≤ stop := by unfold middle stop; linarith only [reachNN]
  have primeFacts (p : ℕ) (member : p ∈ primes) : p.Prime ∧ exp base < (p : ℝ) ∧ (p : ℝ) ≤ radius := by
    obtain ⟨inside, prime, above⟩ := mem_filter.mp member
    exact ⟨prime,above,(Nat.le_floor_iff radiusPositive.le).mp (Nat.lt_succ_iff.mp (mem_range.mp inside))⟩
  have cutoffLarge : (7 : ℝ) ≤ exp base := by linarith only [baseLarge, add_one_le_exp base]
  have physical := sprintTailOrdinaryOmittedSquareMass_le_primeColumns radiusPositive cutoffLarge
  by_cases geometrical : log radius ≤ base
  · have empty : primes = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p member
      have facts := primeFacts p member
      have radiusBound : radius ≤ exp base := by rw [← exp_log radiusPositive]; exact exp_le_exp.mpr geometrical
      exact (not_lt_of_ge (facts.2.2.trans radiusBound)) facts.2.1
    change _ ≤ ∑ p ∈ primes, _ at physical
    rw [empty, sum_empty] at physical
    exact physical.trans (by unfold sprintTailOrdinaryCutoffPrice; positivity)
  have radiusAbove : base ≤ log radius := (lt_of_not_ge geometrical).le
  have beyondEq : beyond = log radius - base := max_eq_right (sub_nonneg.mpr radiusAbove)
  have outer (p : ℕ) (member : p ∈ primes) : 0 ≤ reciprocal p := by
    have above := cutoffLarge.trans_lt (primeFacts p member).2.1
    exact div_nonneg zero_le_one (by linarith only [above])
  have splitEstimate (p : ℕ) (member : p ∈ primes) :
      (∑ index ∈ sprintChordSquareSupport (radius / p) (radius / p), 1 / sprintChordSquareFactor index) ≤
        1 + ((if p ∈ first then lowFee else 0) + (if p ∈ second then highFee else 0)) := by
    obtain ⟨prime, above, below⟩ := primeFacts p member
    have pPos : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
    have aboveLog : base < log (p : ℝ) := (lt_log_iff_exp_lt pPos).mpr above
    have positiveQuotient := div_pos radiusPositive pPos
    have quotientLarge : 1 ≤ radius / (p : ℝ) := (one_le_div pPos).mpr below
    have logQuotient : log ((radius / (p : ℝ)) / 7) = log radius - log (p : ℝ) - log 7 := by
      rw [log_div positiveQuotient.ne' (by norm_num), log_div radiusPositive.ne' pPos.ne']
    have lowNN : 0 ≤ lowFee := by unfold lowFee; positivity
    have highNN : 0 ≤ highFee := by unfold highFee; positivity
    rw [quotientFull quotientLarge]
    apply add_le_add_right _ 1
    by_cases low : (p : ℝ) ≤ exp middle
    · have firstMem : p ∈ first := mem_filter.mpr ⟨member,low⟩
      have secondAbsent : p ∉ second := fun h => (not_lt_of_ge low) (mem_filter.mp h).2.1
      simp only [if_pos firstMem, if_neg secondAbsent, add_zero]
      by_cases small : radius / (p : ℝ) < 7
      · rw [quotientExcess_zero quotientLarge small]
        exact lowNN
      have charge := sprintTailOrdinaryQuotientHarmonic_excess (le_of_not_gt small)
      change quotientExcess (radius / p) ≤ 0.374 + 0.311 * log ((radius / (p : ℝ)) / 7) at charge
      rw [logQuotient] at charge
      have step : log radius - log (p : ℝ) - log 7 ≤ reach := by
        have raw : beyond - 1.94 ≤ reach := le_max_right _ _
        linarith only [raw, beyondEq, lower_log_seven, aboveLog]
      exact charge.trans (add_le_add_right (mul_le_mul_of_nonneg_left step (by norm_num)) _)
    · have firstAbsent : p ∉ first := fun h => low (mem_filter.mp h).2
      have aboveMiddle := lt_of_not_ge low
      simp only [if_neg firstAbsent, zero_add]
      by_cases endpoint : (p : ℝ) ≤ exp stop
      · have secondMem : p ∈ second := mem_filter.mpr ⟨member,aboveMiddle,endpoint⟩
        rw [if_pos secondMem]
        by_cases small : radius / (p : ℝ) < 7
        · rw [quotientExcess_zero quotientLarge small]
          exact highNN
        have charge := sprintTailOrdinaryQuotientHarmonic_excess (le_of_not_gt small)
        change quotientExcess (radius / p) ≤ 0.374 + 0.311 * log ((radius / (p : ℝ)) / 7) at charge
        rw [logQuotient] at charge
        have aboveMid : middle < log (p : ℝ) := (lt_log_iff_exp_lt pPos).mpr aboveMiddle
        have step : log radius - log (p : ℝ) - log 7 ≤ reach / 2 := by
          have raw : beyond - 1.94 ≤ reach := le_max_right _ _
          unfold middle at aboveMid
          linarith only [raw, beyondEq, lower_log_seven, aboveMid]
        exact charge.trans (add_le_add_right (mul_le_mul_of_nonneg_left step (by norm_num)) _)
      · have secondAbsent : p ∉ second := fun h => endpoint (mem_filter.mp h).2.2
        have aboveStop : stop < log (p : ℝ) := (lt_log_iff_exp_lt pPos).mpr (lt_of_not_ge endpoint)
        have small : radius / (p : ℝ) < 7 := by
          have raw : beyond - 1.94 ≤ reach := le_max_right _ _
          apply (log_lt_log_iff positiveQuotient (by norm_num : (0 : ℝ) < 7)).mp
          rw [log_div radiusPositive.ne' pPos.ne']
          unfold stop at aboveStop
          linarith only [raw, beyondEq, lower_log_seven, aboveStop]
        simp only [if_neg secondAbsent, quotientExcess_zero quotientLarge small, le_refl]
  have sumPrice : (∑ p ∈ primes, reciprocal p *
      ∑ index ∈ sprintChordSquareSupport (radius / p) (radius / p), 1 / sprintChordSquareFactor index) ≤
      (∑ p ∈ primes, reciprocal p) + lowFee * (∑ p ∈ first, reciprocal p) +
        highFee * (∑ p ∈ second, reciprocal p) := by
    refine (sum_le_sum fun p member => mul_le_mul_of_nonneg_left (splitEstimate p member) (outer p member)).trans_eq ?_
    simp only [mul_add, mul_one, sum_add_distrib]
    have splitLow : (∑ p ∈ primes, reciprocal p * if p ∈ first then lowFee else 0) =
        lowFee * (∑ p ∈ first, reciprocal p) := by
      unfold first
      rw [mul_sum, sum_filter]
      exact sum_congr rfl (fun p member => by
        by_cases above : (p : ℝ) ≤ exp middle <;> simp [above, member, mul_comm])
    have splitHigh : (∑ p ∈ primes, reciprocal p * if p ∈ second then highFee else 0) =
        highFee * (∑ p ∈ second, reciprocal p) := by
      unfold second
      rw [mul_sum, sum_filter]
      exact sum_congr rfl (fun p member => by
        by_cases above : exp middle < (p : ℝ) ∧ (p : ℝ) ≤ exp stop <;> simp [above, member, mul_comm])
    rw [splitLow, splitHigh]
    ring
  have outerBound : (∑ p ∈ primes, reciprocal p) ≤ beyond / base + 0.000015 := by
    have included : primes ⊆ (Ioc ⌊exp base⌋₊ ⌊exp (log radius)⌋₊).filter Nat.Prime := by
      intro p member
      obtain ⟨prime, above, below⟩ := primeFacts p member
      apply cutoff_interval_of_inequalities prime above
      rwa [exp_log radiusPositive]
    rw [beyondEq]
    exact (sum_le_sum_of_subset_of_nonneg included (fun p member _ => div_nonneg zero_le_one (by
      have above := (Nat.floor_lt (exp_pos base).le).mp (mem_Ioc.mp (mem_filter.mp member).1).1
      linarith only [above, cutoffLarge]))).trans (sprintTailOrdinaryCutoffReciprocal_le baseLarge radiusAbove)
  have firstBound : (∑ p ∈ first, reciprocal p) ≤ reach / (2 * base) + 0.000015 := by
    have included : first ⊆ (Ioc ⌊exp base⌋₊ ⌊exp middle⌋₊).filter Nat.Prime := by
      intro p member
      obtain ⟨prime, above, _⟩ := primeFacts p (mem_filter.mp member).1
      exact cutoff_interval_of_inequalities prime above (mem_filter.mp member).2
    have raw := (sum_le_sum_of_subset_of_nonneg included (fun p member _ => div_nonneg zero_le_one (by
      have above := (Nat.floor_lt (exp_pos base).le).mp (mem_Ioc.mp (mem_filter.mp member).1).1
      linarith only [above, cutoffLarge]))).trans (sprintTailOrdinaryCutoffReciprocal_le baseLarge baseMid)
    exact raw.trans_eq (by unfold middle; ring)
  have secondBound : (∑ p ∈ second, reciprocal p) ≤ reach / (2 * base) + 0.000015 := by
    have included : second ⊆ (Ioc ⌊exp middle⌋₊ ⌊exp stop⌋₊).filter Nat.Prime := by
      intro p member
      have facts := (mem_filter.mp member).2
      exact cutoff_interval_of_inequalities (primeFacts p (mem_filter.mp member).1).1 facts.1 facts.2
    have aboveCutoff : exp base ≤ exp middle := exp_le_exp.mpr baseMid
    have raw := (sum_le_sum_of_subset_of_nonneg included (fun p member _ => div_nonneg zero_le_one (by
      have above := (Nat.floor_lt (exp_pos middle).le).mp (mem_Ioc.mp (mem_filter.mp member).1).1
      linarith only [above, aboveCutoff, cutoffLarge]))).trans
      (sprintTailOrdinaryCutoffReciprocal_le (baseLarge.trans baseMid) midStop)
    refine raw.trans (add_le_add_left ?_ _)
    have width : stop - middle = reach / 2 := by unfold stop middle; ring
    rw [width, show reach / (2 * base) = (reach / 2) / base by ring]
    exact div_le_div_of_nonneg_left (by positivity) basePos baseMid
  refine physical.trans (sumPrice.trans ?_)
  have lowNonnegative : 0 ≤ lowFee := by unfold lowFee; positivity
  have highNonnegative : 0 ≤ highFee := by unfold highFee; positivity
  have estimate := add_le_add (add_le_add outerBound (mul_le_mul_of_nonneg_left firstBound lowNonnegative))
    (mul_le_mul_of_nonneg_left secondBound highNonnegative)
  refine estimate.trans_eq ?_
  dsimp only [sprintTailOrdinaryCutoffPrice, lowFee, highFee, base, beyond, reach]
  ring

#print axioms sprintTailOrdinaryOmittedSquareMass_price

end

end UnifiedSievePilot
