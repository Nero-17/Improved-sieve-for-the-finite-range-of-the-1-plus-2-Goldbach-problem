import SprintTailSwitchedSmoothSquare

namespace UnifiedSievePilot

open Finset Real ChenMiddle.Conversion ChenSections.Section4Spectrum
open scoped Classical

noncomputable section

def sprintTailSwitchedSmoothWeight {N : ℕ} (lower : 90 ≤ log (N : ℝ)) (triple : ℕ × ℕ × ℕ) : ℝ :=
  let short := sprintTailSwitchedOldShortHat lower
  let long := sprintTailSwitchedOldLongHat lower
  pilotPoissonPacketProfileWeight N triple * (short.ramp (log (triple.1 : ℝ)) *
    long.ramp (log (triple.2.1 : ℝ)) * long.ramp (log (triple.2.2 : ℝ))) / 4

def sprintTailSwitchedSmoothPacketPoint {N : ℕ} (lower : 90 ≤ log (N : ℝ)) (radius : ℕ)
    (first second head selected : Finset ℕ) (triple : ℕ × ℕ × ℕ) : ℂ :=
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  Complex.ofReal (sprintTailSwitchedSmoothWeight lower triple *
    (switchedDivisorWeight first * switchedDivisorWeight second) / mass ^ 2) *
    switchedHeadedPacketValue N radius triple.1 triple.2.1 triple.2.2 head (first ∩ second)
      selected ((first \ second) ∪ (second \ first))

def sprintTailSwitchedSmoothPacket {N : ℕ} (lower : 90 ≤ log (N : ℝ)) (radius : ℕ)
    (first second head selected : Finset ℕ) : ℂ :=
  let primes := (range N).filter Nat.Prime
  ∑ triple ∈ primes ×ˢ (primes ×ˢ primes),
    sprintTailSwitchedSmoothPacketPoint lower radius first second head selected triple

theorem sprintTailSwitched_smoothWeight_support {N radius q p t : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ)))
    (qPrime : q.Prime) (pPrime : p.Prime) (tPrime : t.Prime)
    (nonzero : sprintTailSwitchedSmoothWeight lower (q,p,t) ≠ 0) :
    7 < q ∧ radius < p ∧ radius < t ∧ q * p * t < N ∧
      (3 / 32) * log (N : ℝ) - 1 / 80 < log (q : ℝ) := by
  let length := log (N : ℝ)
  let short := sprintTailSwitchedOldShortHat lower
  let long := sprintTailSwitchedOldLongHat lower
  have shortLeft : short.left < log (q : ℝ) := by
    by_contra! before
    exact nonzero (by simp [sprintTailSwitchedSmoothWeight, ← show short = sprintTailSwitchedOldShortHat lower from rfl,
      short.left_zero before])
  have longLeft {r : ℕ} (after : long.left < log (r : ℝ)) (prime : r.Prime) : radius < r := by
    have above := exp_lt_exp.mpr after
    rw [exp_log (Nat.cast_pos.mpr prime.pos)] at above
    exact_mod_cast radiusBelow.trans above
  have pLeft : long.left < log (p : ℝ) := by
    by_contra! before
    exact nonzero (by simp [sprintTailSwitchedSmoothWeight, ← show long = sprintTailSwitchedOldLongHat lower from rfl,
      long.left_zero before])
  have tLeft : long.left < log (t : ℝ) := by
    by_contra! before
    exact nonzero (by simp [sprintTailSwitchedSmoothWeight, ← show long = sprintTailSwitchedOldLongHat lower from rfl,
      long.left_zero before])
  have shortAbove : 7 < q := by
    have gate : (7 : ℝ) < exp short.left := by
      have lowerExp := Real.add_one_le_exp short.left
      change (3 / 32) * log (N : ℝ) - 1 / 80 + 1 ≤ exp short.left at lowerExp
      linarith only [lower, lowerExp]
    have qAbove := (lt_log_iff_exp_lt (Nat.cast_pos.mpr qPrime.pos)).1 shortLeft
    exact_mod_cast gate.trans qAbove
  have productBelow : q * p * t < N := by
    by_contra! after
    have qPos : (0 : ℝ) < q := Nat.cast_pos.mpr qPrime.pos
    have pPos : (0 : ℝ) < p := Nat.cast_pos.mpr pPrime.pos
    have tPos : (0 : ℝ) < t := Nat.cast_pos.mpr tPrime.pos
    have ordered : (N : ℝ) ≤ (q : ℝ) * p * t := by exact_mod_cast after
    have logOrdered := Real.log_le_log (Nat.cast_pos.mpr NPositive) ordered
    rw [Real.log_mul (mul_pos qPos pPos).ne' tPos.ne', Real.log_mul qPos.ne' pPos.ne'] at logOrdered
    have zero := sprintSwitched_profile_zero_of_logSum NPositive qPrime.pos pPrime.pos tPrime.pos logOrdered
    exact nonzero (by simp [sprintTailSwitchedSmoothWeight, pilotPoissonPacketProfileWeight, Nat.cast_mul, zero])
  exact ⟨shortAbove, longLeft pLeft pPrime, longLeft tLeft tPrime, productBelow, shortLeft⟩

/-- Exact signed expansion after the positive smoothing, at the true current radius. -/
theorem sprintTailSwitched_smoothCore_eq_packets {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusLower : 7 ≤ radius) (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ))) :
    let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
    Complex.ofReal (sprintTailSwitchedSmoothCore lower radius) = Complex.ofReal (ordinaryHeadVolume N) *
      ∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ (switchedActiveHead N).powerset,
        ∑ selected ∈ (first ∩ second).powerset,
          sprintTailSwitchedSmoothPacket lower radius first second head selected := by
  intro indices
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  let primes := (range N).filter Nat.Prime
  let triples := primes ×ˢ (primes ×ˢ primes)
  let virtual := switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList
  let weight := sprintTailSwitchedSmoothWeight lower
  let point := sprintTailSwitchedSmoothPacketPoint lower radius
  let headVolume := ordinaryHeadVolume N
  let heads := (switchedActiveHead N).powerset
  let summand (triple : ℕ × ℕ × ℕ) := sprintTailSwitchedSmoothTerm lower radius triple
  have identity (triple : ℕ × ℕ × ℕ) (member : triple ∈ triples) :
      Complex.ofReal (virtual * summand triple) =
        Complex.ofReal headVolume * ∑ first ∈ indices, ∑ second ∈ indices,
          ∑ head ∈ heads, ∑ selected ∈ (first ∩ second).powerset, point first second head selected triple := by
    rcases triple with ⟨q,p,t⟩
    have realTerm : virtual * summand (q,p,t) = weight (q,p,t) *
        switchedHeadIndicator N (N - q * p * t) *
          (virtual * sprintTailSwitchedUniformSquare N radius q p t) := by
      unfold summand sprintTailSwitchedSmoothTerm weight sprintTailSwitchedSmoothWeight
      dsimp only [Prod.fst, Prod.snd]
      ring
    by_cases weightZero : weight (q,p,t) = 0
    · rw [realTerm]
      simp [point, sprintTailSwitchedSmoothPacketPoint, ← show weight = sprintTailSwitchedSmoothWeight lower from rfl,
        weightZero]
    obtain ⟨qMember, longMembers⟩ := mem_product.mp member
    obtain ⟨pMember, tMember⟩ := mem_product.mp longMembers
    have qPrime := (mem_filter.mp qMember).2
    have pPrime := (mem_filter.mp pMember).2
    have tPrime := (mem_filter.mp tMember).2
    obtain ⟨shortAbove, pAbove, tAbove, ordered, _⟩ :=
      sprintTailSwitched_smoothWeight_support lower NPositive radiusBelow qPrime pPrime tPrime weightZero
    have denominatorNonzero : sprintTailSwitchedDenominator radius q ≠ 0 :=
      (switchedCompensator_denominator_pos (fun _ included => (by decide : 2 < 11).trans_le
        (switchedEligiblePrimes_spec included).1) ((by decide : 0 < 7).trans_le radiusLower)
        ((by decide : 3 < 7).trans shortAbove)).ne'
    rw [realTerm, sprintTailSwitched_uniformSquare_eq_pairSum N radius q p t denominatorNonzero]
    push_cast
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first firstIn
    simp only [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro second secondIn
    have admissible : first ∪ second ⊆ switchedEligiblePrimes radius := by
      intro prime memberUnion
      rcases mem_union.mp memberUnion with firstMember | secondMember
      · exact (mem_filter.mp firstIn).1 |> fun member => (mem_powerset.mp member) firstMember
      · exact (mem_filter.mp secondIn).1 |> fun member => (mem_powerset.mp member) secondMember
    have expansion := switchedHeadTimesPair_eq_headedExpansion qPrime shortAbove pPrime tPrime
      radiusLower pAbove tAbove ordered.le first second admissible
    have rearrange :
        (weight (q,p,t) : ℂ) * (switchedHeadIndicator N (N - q * p * t) : ℂ) *
          ((switchedDivisorWeight first : ℂ) * (switchedDivisorWeight second : ℂ) *
            (switchedPairProduct N (q * p * t) radius first second : ℂ) / (mass : ℂ) ^ 2) =
        ((weight (q,p,t) : ℂ) * ((switchedDivisorWeight first : ℂ) * (switchedDivisorWeight second : ℂ)) /
          (mass : ℂ) ^ 2) * Complex.ofReal
            (switchedHeadIndicator N (N - q * p * t) * switchedPairProduct N (q * p * t) radius first second) := by
      push_cast
      ring
    rw [rearrange, expansion]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro head _
    apply Finset.sum_congr rfl
    intro selected _
    unfold point sprintTailSwitchedSmoothPacketPoint headVolume weight mass
    push_cast
    ring
  change Complex.ofReal (virtual * ∑ triple ∈ triples, summand triple) = _
  rw [Finset.mul_sum, Complex.ofReal_sum]
  calc
    _ = ∑ triple ∈ triples, Complex.ofReal headVolume * ∑ first ∈ indices, ∑ second ∈ indices,
        ∑ head ∈ heads, ∑ selected ∈ (first ∩ second).powerset, point first second head selected triple :=
      Finset.sum_congr rfl identity
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro first _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro second _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro head _
      rw [Finset.sum_comm]
      rfl

#print axioms sprintTailSwitched_smoothCore_eq_packets

end

end UnifiedSievePilot
