import SprintCentralOrdinaryEarlyPairAggregate
import SprintCentralOrdinaryEarlyPairAlgebra
import SprintCentralOrdinaryTripleFiber
import SprintCentralOrdinaryEarlyDraw

namespace UnifiedSievePilot

open Real Finset ChenSections ChenSections.MiddleRevised

noncomputable section

open private centralEarlyFrozenThreshold_pos from SprintCentralOrdinaryEarlyMarkedRates

theorem centralEarly_markedLargeTriple_charge_pointwise [GeneralizedRiemannHypothesis]
    {N r : ℕ} (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (rSupport : r ∈ tailLastPrimeFinite) (sample : ℕ → ℝ)
    (draw : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    (maxChargeNonnegative : 0 ≤ centralLastPrimeMaxCharge r)
    {lastCharge : ℝ} (chargeBounded : lastCharge ≤ (centralLastPrimeMaxCharge r : ℝ))
    (chargeBelow : lastCharge ≤ 3 * ordinaryPhysicalLabel (log (N : ℝ)) sample r / 0.9963) :
    let length := log (N : ℝ)
    let cutoff := exp (centralEarlyThresholdAt length r)
    ((((tailDistributionMarkedTriples N r sample).filter fun entry => cutoff < (entry.1 : ℝ)).card : ℝ) *
      exp (-((centralEarlyTestedSlope : ℝ) * length - lastCharge))) ≤ centralEarlyFrozenPairCost length r := by
  classical
  intro length cutoff
  let predecessors := tailDistributionPredecessors length r
  let price (pair : ℕ × ℕ) :=
    ((centralEarlyMarkedColumn N pair.2 pair.1 r sample cutoff).card : ℝ) *
      exp (-((centralEarlyTestedSlope : ℝ) * length - lastCharge))
  have rLarge : 11 ≤ r := (mem_filter.mp rSupport).2.1
  have rTwo : 2 ≤ r := (by decide : 2 ≤ 11).trans rLarge
  have actualCutoff := centralOrdinaryLabel_cutoff_bounds lower upper
  have cutoffLarge : 4500 ≤ cutoff := by
    have compared : (3 / 32 : ℝ) * length ≤ centralEarlyThresholdAt length r := le_max_right _ _
    exact (by norm_num : (4500 : ℝ) ≤ 4607).trans (actualCutoff.1.trans (exp_le_exp.mpr compared))
  have thresholdBelow : centralEarlyThresholdAt length r ≤ log cutoff := by simp [cutoff]
  have thresholdPositive := centralEarlyFrozenThreshold_pos r
  have supported {p : ℕ} (member : p ∈ predecessors) :
      p.Prime ∧ r < p ∧ p ≤ ⌊exp ((3 / 32) * length)⌋₊ := by
    obtain ⟨primePrefix, order⟩ := mem_filter.mp member
    obtain ⟨inRange, _, prime⟩ := mem_filter.mp primePrefix
    exact ⟨prime, order, Nat.le_of_lt_succ (mem_range.mp inRange)⟩
  have included {p : ℕ} (prime : p.Prime) (after : r < p) (old : p ≤ 4603) : p ∈ predecessors := by
    have below : (p : ℝ) ≤ exp ((3 / 32) * length) :=
      ((show (p : ℝ) ≤ 4603 by exact_mod_cast old).trans (by norm_num)).trans actualCutoff.1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor below)), ?_⟩, after⟩
    exact ⟨(by decide : 7 < 11).trans_le (rLarge.trans after.le), prime⟩
  have allLabels {p : ℕ} (member : p ∈ predecessors) :
      0.9963 * log (p : ℝ) ≤ ordinaryPhysicalLabel length sample p := by
    obtain ⟨prime, after, before⟩ := supported member
    have large : 13 ≤ p := by
      rcases prime.eq_two_or_odd with small | odd <;> omega
    apply centralOrdinaryLabel_initial lower upper sample large
      ((Nat.le_floor_iff (exp_pos _).le).mp before) (draw p).1 (draw p).2
  have positive (pair : ℕ × ℕ) : 0 ≤ price pair := by unfold price; positivity
  have rates {p s bigP bigS : ℕ} (first : p ∈ predecessors) (second : s ∈ predecessors)
      (pBound : p ≤ bigP) (sBound : s ≤ bigS) :=
    centralEarly_markedColumn_frozenRates lower cutoffLarge thresholdBelow maxChargeNonnegative chargeBounded
      (supported second).1.pos (supported first).1.pos sBound pBound (allLabels second) (allLabels first) chargeBelow
  have old {box : (ℕ × ℕ) × (ℕ × ℕ)} (owned : box ∈ centralEarlyPairBoxes (centralEarlyPairIntervals r))
      {p s : ℕ} (first : p ∈ centralEarlyPairBlock box.1.1 box.1.2)
      (second : s ∈ centralEarlyPairBlock box.2.1 box.2.2) :=
    let firstFacts := centralEarlyPairBlock_mem.mp first
    let secondFacts := centralEarlyPairBlock_mem.mp second
    let before := centralEarly_pairBox_primes_after owned
    rates (included firstFacts.1 (before.1.trans_lt firstFacts.2.2.1) firstFacts.2.2.2.2)
      (included secondFacts.1 (before.2.trans_lt secondFacts.2.2.1) secondFacts.2.2.2.2)
      firstFacts.2.2.2.1 secondFacts.2.2.2.1
  have reciprocalMass :
      centralEarlyPairBlockHarmonic (predecessors.filter (4603 < ·)) ≤ centralEarlyNewMassEnvelope length := by
    have subset : predecessors.filter (4603 < ·) ⊆
        (Ioc 4603 ⌊exp ((3 / 32) * length)⌋₊).filter Nat.Prime := by
      intro p belongs
      obtain ⟨pr, above⟩ := mem_filter.mp belongs
      obtain ⟨prime, _, below⟩ := supported pr
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨above, below⟩, prime⟩
    have mass := centralEarly_new_reciprocals_le lower upper
    unfold reciprocalPrimeMass at mass
    rw [show ⌊(4603 : ℝ)⌋₊ = 4603 by norm_num] at mass
    unfold centralEarlyPairBlockHarmonic
    simp only [one_div] at mass
    exact (sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)).trans mass
  have allPairs := centralEarlyPairAggregate_le lower rTwo thresholdPositive predecessors
    (fun p member => ⟨(supported member).1, (supported member).2.1⟩) price positive
    (centralEarly_frozenRates_nonnegative r) reciprocalMass
    (fun box owned p first s second => old owned first second)
    (fun p inOld s inNew => by
      obtain ⟨sMember, sNew⟩ := mem_filter.mp inNew
      obtain ⟨_, cube, harmonic⟩ := rates (mem_filter.mp inOld).1 sMember le_rfl le_rfl
      obtain ⟨cube, harmonic⟩ := centralEarly_frozenRates_untempered lower cube harmonic
      exact centralEarly_crossPointwise_le sNew (exp_pos _).le thresholdPositive cube harmonic)
    (fun p inNew s inOther order => by
      obtain ⟨pMember, _⟩ := mem_filter.mp inNew
      obtain ⟨sMember, sNew⟩ := mem_filter.mp inOther
      obtain ⟨_, cube, harmonic⟩ := rates pMember sMember le_rfl le_rfl
      obtain ⟨cube, harmonic⟩ := centralEarly_frozenRates_untempered lower cube harmonic
      exact centralEarly_newPointwise_le (supported pMember).1.pos sNew order (exp_pos _).le thresholdPositive cube harmonic)
  have count := centralOrdinary_markedTriple_filter_of_columns (N := N) (last := r)
    sample (fun mark => cutoff < (mark : ℝ))
  have scaled := mul_le_mul_of_nonneg_right count
    (exp_pos (-((centralEarlyTestedSlope : ℝ) * length - lastCharge))).le
  change _ ≤ (∑ s ∈ predecessors, ∑ p ∈ predecessors.filter (· < s),
    ((centralEarlyMarkedColumn N s p r sample cutoff).card : ℝ)) * _ at scaled
  simp only [Finset.sum_mul] at scaled
  have reindexed :
      (∑ s ∈ predecessors, ∑ p ∈ predecessors.filter (· < s), price (p, s)) =
        ∑ p ∈ predecessors, ∑ s ∈ predecessors.filter (p < ·), price (p, s) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  exact scaled.trans (reindexed.symm ▸ allPairs)

#print axioms centralEarly_markedLargeTriple_charge_pointwise

end
end UnifiedSievePilot
