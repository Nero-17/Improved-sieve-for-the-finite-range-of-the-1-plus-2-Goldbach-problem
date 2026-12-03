import PilotMarkedLowCenter
import OrdinaryPrunedRefund

namespace UnifiedSievePilot

open ChenSections Finset Real
open scoped BigOperators Classical

noncomputable section

def pilotLowMarkBudget (number : ℕ) : ℝ :=
  if ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ))) = 73
  then (555477029615 : ℝ) / 1000000000000 else (551939601327 : ℝ) / 1000000000000

theorem pilotPrunedLowMark_support {number mark : ℕ} (member : mark ∈ ordinaryPrunedLowMarkIndices number) :
    mark.Prime ∧ exp ((3 / 32 : ℝ) * log (number : ℝ)) < (mark : ℝ) ∧
      (mark : ℝ) ≤ exp ((21 / 80 : ℝ) * log (number : ℝ)) := by
  obtain ⟨source, below⟩ := Finset.mem_filter.mp member
  obtain ⟨_, prime, above, _⟩ := Finset.mem_filter.mp source
  exact ⟨prime, above, below⟩

/-- The actual low charge, including the common omitted-prime refund,
is bounded by the two verified low prices once the pointwise virtual
upper Rosser projection is instantiated. -/
theorem pilotLowMarkRefund_le_from_projection [GeneralizedRiemannHypothesis] {number : ℕ}
    (positive : 0 < number) (left : (4643 / 100 : ℝ) ≤ log (number : ℝ))
    (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (projection : ∀ mark ∈ ordinaryPrunedLowMarkIndices number, ¬mark ∣ number →
      ordinaryPilotMissingSurvival number * ordinaryPrunedSievedColumn number mark ordinaryPilotPruningBases ≤
        (ordinaryVirtualMarkedProjectedColumn number mark (pilotLowEligible number) (pilotLowActive number)
          (pilotLowCoefficient number mark)).re) :
     (∑ mark ∈ ordinaryPrunedLowMarkIndices number,
        ordinaryPrunedSievedColumn number mark ordinaryPilotPruningBases) / 2 +
        sampleOmittedRefund number ≤ pilotLowMarkBudget number * sieveScale number := by
  let low := ordinaryPrunedLowMarkIndices number
  let retained := low.filter (fun mark => ¬mark ∣ number)
  let omitted := omittedSwitchedPrimes number (switchedRadius (log (number : ℝ)))
  let column := fun mark => ordinaryPrunedSievedColumn number mark ordinaryPilotPruningBases
  let projected := fun mark => ordinaryVirtualMarkedProjectedColumn number mark (pilotLowEligible number)
    (pilotLowActive number) (pilotLowCoefficient number mark)
  let centered := fun mark => ordinaryVirtualMarkedProjectedCenter number mark (pilotLowEligible number)
    (pilotLowActive number) (pilotLowCoefficient number mark)
  let error := fun mark => ‖projected mark - centered mark‖
  let missing := ordinaryPilotMissingSurvival number
  have logPositive : 0 < log (number : ℝ) := by linarith
  have missingPositive : 0 < missing := ordinaryPilotMissingSurvival_pos number
  have fullScaleNonnegative : 0 ≤ pilotFullOrdinaryScale number := by unfold pilotFullOrdinaryScale; positivity
  have normalized : sieveScale number * missing = pilotFullOrdinaryScale number :=
    ordinaryPilotVirtualNormalizedScale positive left right
  have omittedSub : omitted ⊆ low := omittedSwitchedPrimes_subset_ordinaryLow logPositive
  have retainedSub : retained ⊆ low := filter_subset _ _
  have removed (mark : ℕ) (member : mark ∈ omitted) : mark ∣ number :=
    Nat.dvd_of_mem_primeFactors (mem_filter.mp member).1
  have disjoint : Disjoint retained omitted := by
    rw [Finset.disjoint_left]
    intro mark kept gone
    exact (mem_filter.mp kept).2 (removed mark gone)
  have remains : (∑ mark ∈ low, column mark) = ∑ mark ∈ retained, column mark := by
    have split := Finset.sum_filter_add_sum_filter_not low (fun mark => ¬mark ∣ number) column
    have vanishes : (∑ mark ∈ low.filter (fun mark => ¬ ¬mark ∣ number), column mark) = 0 := by
      apply sum_eq_zero
      intro mark member
      exact ordinaryPrunedSievedColumn_zero_of_dvd (pilotPrunedLowMark_support (mem_filter.mp member).1).1
        (not_not.mp (mem_filter.mp member).2) _
    rw [vanishes, add_zero] at split
    exact split.symm
  have centeredNonnegative (q : ℕ) (member : q ∈ low) : 0 ≤ (centered q).re := by
    have prime := (pilotPrunedLowMark_support member).1
    have pLarge : (1 : ℝ) < q := by exact_mod_cast prime.one_lt
    exact (mul_nonneg fullScaleNonnegative (div_nonneg zero_le_one (by linarith))).trans
      (pilotLowProjectedCenter_ge_refund positive left right prime)
  have centeredJoin :
      (∑ mark ∈ retained, (centered mark).re) + (∑ mark ∈ omitted, (centered mark).re) ≤
        ∑ mark ∈ low, (centered mark).re := by
    rw [← Finset.sum_union disjoint]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset retainedSub omittedSub)
      (fun q member _ => centeredNonnegative q member)
  have refund : missing * sampleOmittedRefund number ≤ (∑ mark ∈ omitted, (centered mark).re) / 2 := by
    have point (q : ℕ) (member : q ∈ omitted) :=
      pilotLowProjectedCenter_ge_refund positive left right (pilotPrunedLowMark_support (omittedSub member)).1
    unfold sampleOmittedRefund switchedOmittedHalfMark
    change missing * ((∑ mark ∈ omitted, 1 / ((mark : ℝ) - 1)) / 2 * sieveScale number) ≤ _
    have rewrite : missing * ((∑ mark ∈ omitted, 1 / ((mark : ℝ) - 1)) / 2 * sieveScale number) =
        (pilotFullOrdinaryScale number * (∑ mark ∈ omitted, 1 / ((mark : ℝ) - 1))) / 2 := by
      rw [← normalized]
      ring
    rw [rewrite, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum point) (by norm_num)
  have columnBound :
      (∑ mark ∈ retained, missing * column mark) ≤
        (∑ mark ∈ retained, (centered mark).re) + (∑ mark ∈ retained, error mark) := by
    rw [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro mark member
    obtain ⟨markLow, unit⟩ := mem_filter.mp member
    have physical := projection mark markLow unit
    have delta := Complex.re_le_norm (projected mark - centered mark)
    rw [Complex.sub_re] at delta
    change missing * column mark ≤ (centered mark).re + error mark
    exact physical.trans (by dsimp [error]; linarith)
  have principalBudget := pilotLowCenter_sum_upper positive left right low
    (fun q member => pilotPrunedLowMark_support member)
  have errorBudget := pilotLowProjectedErrors_sum_GRH positive left right retained
    (fun q member => pilotPrunedLowMark_support (retainedSub member))
    (fun q member =>
      (((pilotPrunedLowMark_support (retainedSub member)).1.coprime_iff_not_dvd).mpr
        (mem_filter.mp member).2).symm)
  have markedTotal :
      missing * ((∑ mark ∈ low, column mark) / 2 + sampleOmittedRefund number) ≤
        (∑ mark ∈ low, (centered mark).re) / 2 + (∑ mark ∈ retained, error mark) / 2 := by
    rw [remains, mul_add, ← mul_div_assoc, Finset.mul_sum]
    linarith only [columnBound, refund, centeredJoin]
  apply (mul_le_mul_iff_of_pos_left missingPositive).mp
  change missing * ((∑ mark ∈ low, column mark) / 2 + sampleOmittedRefund number) ≤
    missing * (pilotLowMarkBudget number * sieveScale number)
  apply markedTotal.trans
  apply (add_le_add principalBudget errorBudget).trans_eq
  unfold pilotLowMarkBudget
  rw [← normalized]
  split <;> norm_num <;> ring

#print axioms pilotLowMarkRefund_le_from_projection

end
end UnifiedSievePilot
