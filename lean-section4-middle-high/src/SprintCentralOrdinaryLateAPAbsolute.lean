import SprintCentralOrdinaryLateAPPointwise
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators
open private centralLate_rawHead_error_word from SprintCentralOrdinaryLateAPUntested

noncomputable section

def centralLateAPRootUntested (N : ℕ) : ℝ :=
  ordinaryHeadAPError N 1 ordinaryPilotPruningBases -
    ∑ p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊, ordinaryHeadAPError N p ordinaryPilotPruningBases

def centralLateAPRootPoint (N : ℕ)
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) : ℝ :=
  tailRosserTerminalValue .lower (log (N : ℝ)) (ordinaryUnmarkedLevel (log (N : ℝ)))
    (sieveSample _ points)
    (fun word => ordinaryWordSign word * ordinaryHeadAPError N (1 * word.prod) ordinaryPilotPruningBases)

def centralLateAPMarkedPoint (N mark : ℕ)
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) : ℝ :=
  tailRosserTerminalValue .upper (log (N : ℝ)) (ordinaryMarkedLevel (log (N : ℝ)) mark)
    (sieveSample _ points)
    (fun word => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) ordinaryPilotPruningBases)

theorem centralLateAPRootPoint_eq_entries (N : ℕ)
    (draw : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) :
    let sample := sieveSample _ draw
    centralLateAPRootPoint N draw = centralLateAPRootUntested N +
      ∑ block ∈ (tailDistributionPhysicalBlockList N 1 sample).toFinset,
        tailDistributionBlockError N 1 ordinaryPilotPruningBases block := by
  dsimp only
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  let sample := sieveSample coordinates draw
  have rootLevel : ordinaryMarkedLevel (log (N : ℝ)) 1 = ordinaryUnmarkedLevel (log (N : ℝ)) := by
    simp [ordinaryMarkedLevel]
  unfold centralLateAPRootPoint centralLateAPRootUntested tailRosserTerminalValue
  rw [List.sum_toFinset _ (tailDistributionPhysicalBlockList_nodup N 1 sample)]
  have single : ((coordinates.sort (· ≥ ·)).map (fun p => -(ordinaryHeadAPError N p ordinaryPilotPruningBases))).sum =
      -(∑ p ∈ coordinates, ordinaryHeadAPError N p ordinaryPilotPruningBases) := by
    rw [← sum_neg_distrib, ← List.sum_toFinset _ (sort_nodup _ _)]
    simp
  simp [tailDistributionPhysicalBlockList, rootLevel, tailDistributionBlockError, ordinaryWordSign, coordinates, sample, single] <;> ring

theorem centralLateAPMarkedPoint_eq_entries (N mark : ℕ)
    (draw : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ)
    (member : mark ∈ ordinaryPrunedLowMarkIndices N) :
    let sample := sieveSample _ draw
    centralLateAPMarkedPoint N mark draw = ordinaryHeadAPError N mark ordinaryPilotPruningBases +
      ∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
        tailDistributionBlockError N mark ordinaryPilotPruningBases block := by
  dsimp only
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  let sample := sieveSample coordinates draw
  have exterior := (tail_distribution_lowMark_support member).1.ne_one
  unfold centralLateAPMarkedPoint tailRosserTerminalValue
  rw [List.sum_toFinset _ (tailDistributionPhysicalBlockList_nodup N mark sample)]
  simp [tailDistributionPhysicalBlockList, exterior, tailDistributionBlockError, ordinaryWordSign, coordinates, sample]

private theorem centralLate_absoluteUntested_price [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 108 ≤ log (N : ℝ)) :
    |centralLateAPRootUntested N| +
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N, |ordinaryHeadAPError N mark ordinaryPilotPruningBases|) / 2 ≤
      centralLateUntestedRate N * (24 * exp ((21 / 80) * log (N : ℝ))) := by
  let length := log (N : ℝ)
  let z := exp ((3 / 32) * length)
  let d := exp ((21 / 80) * length)
  let cap := centralLateUntestedRate N
  let coordinates := ordinaryPrimePrefix ⌊z⌋₊
  let marks := ordinaryPrunedLowMarkIndices N
  have zNonneg := (exp_pos ((3 / 32) * length)).le
  have dNonneg := (exp_pos ((21 / 80) * length)).le
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [tail]
  have capNonneg : 0 ≤ cap := by unfold cap centralLateUntestedRate centralSingletonEffective; positivity
  have zD : z ≤ d := exp_le_exp.mpr (by linarith only [lengthNN])
  have oneD : (1 : ℝ) ≤ d := one_le_exp_iff.mpr (by positivity)
  have level : d ≤ exp (centralSingletonEffective * length) := by
    apply exp_le_exp.mpr
    unfold centralSingletonEffective length
    linarith only [lengthNN]
  have coordinateFacts (p : ℕ) (member : p ∈ coordinates) : 1 ≤ p ∧ (p : ℝ) ≤ z := by
    obtain ⟨support, _, prime⟩ := mem_filter.mp member
    exact ⟨prime.one_le, (Nat.le_floor_iff zNonneg).mp (Nat.lt_succ_iff.mp (mem_range.mp support))⟩
  have markFacts (p : ℕ) (member : p ∈ marks) : 1 ≤ p ∧ (p : ℝ) ≤ d := by
    have facts := tail_distribution_lowMark_support member
    exact ⟨facts.1.one_le, facts.2.2⟩
  have coordinateCount := tail_positiveSupport_card coordinates zNonneg coordinateFacts
  have marksCount := tail_positiveSupport_card marks dNonneg markFacts
  have sumPrice (support : Finset ℕ) (facts : ∀ p ∈ support, 1 ≤ p ∧ (p : ℝ) ≤ d) :
      (∑ p ∈ support, |ordinaryHeadAPError N p ordinaryPilotPruningBases|) ≤ (support.card : ℝ) * (8 * cap) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun p hp => centralLate_rawHead_error_word tail (facts p hp).1 ((facts p hp).2.trans level))
  have coordinatePrice := sumPrice coordinates (fun p hp =>
    ⟨(coordinateFacts p hp).1, (coordinateFacts p hp).2.trans zD⟩)
  have marksPrice := sumPrice marks markFacts
  have rootPrice := centralLate_rawHead_error_word (word := 1) tail (by decide) (by simpa using oneD.trans level)
  have combined : 1 + (coordinates.card : ℝ) + (marks.card : ℝ) / 2 ≤ 3 * d := by
    linarith only [coordinateCount, marksCount, oneD, zD, dNonneg]
  unfold centralLateAPRootUntested
  change |ordinaryHeadAPError N 1 ordinaryPilotPruningBases - (∑ p ∈ coordinates, ordinaryHeadAPError N p ordinaryPilotPruningBases)| +
    (∑ p ∈ marks, |ordinaryHeadAPError N p ordinaryPilotPruningBases|) / 2 ≤ cap * (24 * d)
  calc
    _ ≤ |ordinaryHeadAPError N 1 ordinaryPilotPruningBases| +
      (∑ p ∈ coordinates, |ordinaryHeadAPError N p ordinaryPilotPruningBases|) +
      (∑ p ∈ marks, |ordinaryHeadAPError N p ordinaryPilotPruningBases|) / 2 := by
        exact add_le_add ((abs_sub _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))) le_rfl
    _ ≤ 8 * cap + (coordinates.card : ℝ) * (8 * cap) + (marks.card : ℝ) * (8 * cap) / 2 :=
      add_le_add (add_le_add rootPrice coordinatePrice) (div_le_div_of_nonneg_right marksPrice (by norm_num))
    _ = (1 + (coordinates.card : ℝ) + (marks.card : ℝ) / 2) * (8 * cap) := by ring
    _ ≤ (3 * d) * (8 * cap) := mul_le_mul_of_nonneg_right combined (mul_nonneg (by norm_num) capNonneg)
    _ = _ := by ring


set_option maxHeartbeats 2000000 in
/-- The actual physical root and marked error at a fixed draw are bounded
by the three main count envelopes and the jointly distinct raw secondary count. -/
theorem centralLateAPAbsolutePointwise [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (even : Even N)
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ)
    (unit : ∀ p, 0 ≤ sieveSample _ points p ∧ sieveSample _ points p ≤ 1) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    |centralLateAPRootPoint N points| + (∑ mark ∈ ordinaryPrunedLowMarkIndices N, |centralLateAPMarkedPoint N mark points|) / 2 ≤
      (5 / 2 : ℝ) * centralLateAPMainRate N *
        (∑ last ∈ coordinates, tailDistributionAllCount N last (sieveSample coordinates points) *
          sprintTailTerminalChildMass (tailLastPrimeChildren last)) +
      sprintTailTerminalSecondaryPrice (log (N : ℝ)) +
      centralLateUntestedRate N * (24 * exp ((21 / 80) * log (N : ℝ))) := by
  dsimp only
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let sample := sieveSample coordinates points
  let marks := ordinaryPrunedLowMarkIndices N
  let blocks := fun mark => (tailDistributionPhysicalBlockList N mark sample).toFinset
  let value := fun mark => tailDistributionBlockError N mark ordinaryPilotPruningBases
  let rate := (5 / 2 : ℝ) * centralLateAPMainRate N
  let unitSecondary := tailDistributionSecondaryUnit length
  let secondary := fun block : List ℕ × List ℕ => ((block.2.length : ℝ) + 1) * unitSecondary
  let mass := fun r => sprintTailTerminalChildMass (tailLastPrimeChildren r)
  let primary := fun r => rate * mass r
  let row := fun mark => ∑ block ∈ blocks mark, value mark block
  let count := fun mark r => ((tailDistributionPreviousFiber N mark r sample).card : ℝ)
  have rowBound (mark : ℕ) (eligible : mark = 1 ∨ mark ∈ marks) : |row mark| ≤
      (∑ last ∈ coordinates, count mark last * primary last) + ∑ block ∈ blocks mark, secondary block := by
    have markPositive : 0 < mark := by
      rcases eligible with rfl | exterior
      · decide
      · exact (tail_distribution_lowMark_support exterior).1.pos
    exact centralLate_blockChargeSum lower markPositive sample unit (value mark) secondary primary
      (fun block member => centralLate_eachBlock_bound lower even eligible sample unit member)
  have markedBound : (∑ mark ∈ marks, |row mark|) ≤
      ∑ mark ∈ marks, ((∑ last ∈ coordinates, count mark last * primary last) +
        ∑ block ∈ blocks mark, secondary block) :=
    sum_le_sum (fun mark member => rowBound mark (Or.inr member))
  have markedTranspose : (∑ mark ∈ marks, ∑ last ∈ coordinates, count mark last * primary last) =
      ∑ last ∈ coordinates, ((tailDistributionMarkedFiber N last sample).card : ℝ) * primary last := by
    rw [sum_comm]
    apply sum_congr rfl
    intro last _
    rw [← sum_mul, tailDistributionMarkedFiber_card, Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro mark _
    unfold count
    exact_mod_cast tailDistributionPreviousFiber_card N mark last sample
  rw [sum_add_distrib, markedTranspose] at markedBound
  have lengthNonnegative : 0 ≤ log (N : ℝ) := by linarith only [lower]
  have secondaryNonnegative : 0 ≤ unitSecondary := by unfold unitSecondary tailDistributionSecondaryUnit; positivity
  have baselineCap := centralLate_absoluteUntested_price lower
  have secondCount := centralLate_secondary_count lower sample unit
  have secondaryTotal : (∑ block ∈ blocks 1, secondary block) +
      (∑ mark ∈ marks, ∑ block ∈ blocks mark, secondary block) / 2 ≤
      sprintTailTerminalSecondaryPrice length := by
    unfold secondary
    simp_rw [← sum_mul]
    have scaled := mul_le_mul_of_nonneg_right secondCount secondaryNonnegative
    convert scaled using 1 <;> simp only [marks, blocks, unitSecondary, tailDistributionSecondaryUnit,
      sprintTailTerminalSecondaryPrice, length] <;> ring
  have primaryEq : (∑ last ∈ coordinates, count 1 last * primary last) +
      (∑ last ∈ coordinates, ((tailDistributionMarkedFiber N last sample).card : ℝ) * primary last) / 2 =
        rate * (∑ last ∈ coordinates, tailDistributionAllCount N last sample * mass last) := by
    rw [sum_div, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun last _ => by unfold count primary tailDistributionAllCount; ring)
  rw [centralLateAPRootPoint_eq_entries N points]
  rw [sum_congr rfl (fun mark member => congrArg abs (centralLateAPMarkedPoint_eq_entries N mark points member))]
  change |centralLateAPRootUntested N + row 1| +
    (∑ mark ∈ marks, |ordinaryHeadAPError N mark ordinaryPilotPruningBases + row mark|) / 2 ≤ _
  calc
    _ ≤ (|centralLateAPRootUntested N| +
        (∑ mark ∈ marks, |ordinaryHeadAPError N mark ordinaryPilotPruningBases|) / 2) +
        |row 1| + (∑ mark ∈ marks, |row mark|) / 2 := by
      have marked : (∑ mark ∈ marks, |ordinaryHeadAPError N mark ordinaryPilotPruningBases + row mark|) ≤
          (∑ mark ∈ marks, |ordinaryHeadAPError N mark ordinaryPilotPruningBases|) +
          (∑ mark ∈ marks, |row mark|) := by
        rw [← sum_add_distrib]
        exact sum_le_sum (fun mark _ => abs_add_le _ _)
      have bound := add_le_add (abs_add_le (centralLateAPRootUntested N) (row 1))
        (div_le_div_of_nonneg_right marked (by norm_num : (0 : ℝ) ≤ 2))
      calc
        _ ≤ _ := bound
        _ = _ := by ring
    _ ≤ centralLateUntestedRate N * (24 * exp ((21 / 80) * length)) +
        ((∑ last ∈ coordinates, count 1 last * primary last) + ∑ block ∈ blocks 1, secondary block) +
        ((∑ last ∈ coordinates, ((tailDistributionMarkedFiber N last sample).card : ℝ) * primary last) +
          ∑ mark ∈ marks, ∑ block ∈ blocks mark, secondary block) / 2 :=
      add_le_add (add_le_add baselineCap (rowBound 1 (Or.inl rfl)))
        (div_le_div_of_nonneg_right markedBound (by norm_num))
    _ = rate * (∑ last ∈ coordinates, tailDistributionAllCount N last sample * mass last) +
          ((∑ block ∈ blocks 1, secondary block) +
            (∑ mark ∈ marks, ∑ block ∈ blocks mark, secondary block) / 2) +
          centralLateUntestedRate N * (24 * exp ((21 / 80) * length)) := by
      rw [← primaryEq]
      ring
    _ ≤ _ := add_le_add (add_le_add le_rfl secondaryTotal) le_rfl

#print axioms centralLateAPAbsolutePointwise

end
end UnifiedSievePilot


