import SprintTailLegacyPrincipalIdentity
import SwitchedMellinLongKernel

namespace UnifiedSievePilot

open Finset Real ChenSections.SectionFour ChenSections.MiddleRevised
open ChenSections.Section4Spectrum ChenMiddle.Conversion ChenSections.SectionFourPrincipal
open scoped Classical

noncomputable section

private def wideShort (length : ℝ) : Finset ℕ :=
  (Icc ⌈exp ((337 / 3600) * length)⌉₊ ⌊exp ((1 - 2 * (31 / 96)) * length)⌋₊).filter Nat.Prime

private def wideLong (length : ℝ) : Finset ℕ :=
  (Ioc ⌊exp ((31 / 96) * length)⌋₊ ⌊exp ((1 - 337 / 3600 - 31 / 96) * length)⌋₊).filter Nat.Prime

private def wideRamp (length : ℝ) (p : ℕ) : ℝ :=
  longColumnLowerRamp ((31 / 96) * length) ((65 / 192) * length) (log (p : ℝ))

def sprintTailSwitchedRawWide (length : ℝ) : ℝ :=
  (3 * length / 2) * ∑ q ∈ wideShort length,
    (∑ second ∈ wideLong length, ∑ first ∈ wideLong length,
      longQuarticPrimePairWeight length (length - log (q : ℝ)) first second *
        wideRamp length first * wideRamp length second) / (q : ℝ)

private theorem smoothWeight_nonnegative {N : ℕ} (lower : 90 ≤ log (N : ℝ))
    (triple : ℕ × ℕ × ℕ) : 0 ≤ sprintTailSwitchedSmoothWeight lower triple := by
  have lengthPos : 0 < log (N : ℝ) := (by norm_num : (0 : ℝ) < 90).trans_le lower
  have harmonic : harmonicPartial 4 = (25 / 12 : ℝ) := by norm_num [harmonicPartial, Finset.sum_range_succ]
  have profile := quadraticProfile_nonneg 4 lengthPos (show harmonicPartial 4 ≤ log (N : ℝ) by rw [harmonic]; linarith)
  unfold sprintTailSwitchedSmoothWeight pilotPoissonPacketProfileWeight
  exact div_nonneg (mul_nonneg (mul_nonneg lengthPos.le (profile _))
    (mul_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))) (by norm_num)

private theorem ramp_le_rising {N : ℕ} (lower : 90 ≤ log (N : ℝ)) (p : ℕ) :
    (sprintTailSwitchedOldLongHat lower).ramp (log (p : ℝ)) ≤
      longColumnLowerRamp ((31 / 96) * log (N : ℝ)) ((65 / 192) * log (N : ℝ)) (log (p : ℝ)) := by
  let hat := sprintTailSwitchedOldLongHat lower
  unfold longColumnLowerRamp
  apply le_min (max_le zero_le_one (min_le_left _ _))
  exact max_le_max le_rfl ((min_le_right _ _).trans (min_le_left _ _))

/-- After dropping the short unit gate, the positive profile is bounded
by the historical wide radial columns with the same ordered normalization. -/
theorem sprintTailSwitched_smoothWeightSum_le_wide {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ))) :
    let primes := (range N).filter Nat.Prime
    (∑ t ∈ primes ×ˢ (primes ×ˢ primes), sprintTailSwitchedSmoothWeight lower t) ≤
      ((N : ℝ) / 6) * sprintTailSwitchedRawWide (log (N : ℝ)) := by
  intro primes
  let length := log (N : ℝ)
  let ambient := primes ×ˢ (primes ×ˢ primes)
  let support := ambient.filter (fun t => sprintTailSwitchedSmoothWeight lower t ≠ 0)
  let wide := wideShort length ×ˢ (wideLong length ×ˢ wideLong length)
  let ramp := wideRamp length
  let radial (t : ℕ × ℕ × ℕ) := longQuarticPrimePairWeight length (length - log (t.1 : ℝ)) t.2.1 t.2.2
  let term (t : ℕ × ℕ × ℕ) := ((N : ℝ) / 6) * (3 * length / 2) *
    (radial t * ramp t.2.1 * ramp t.2.2 / (t.1 : ℝ))
  have lengthLarge : 25 / 12 < length := by dsimp [length]; linarith only [lower]
  have lengthPos : 0 < length := by linarith only [lengthLarge]
  have radialNonnegative (t : ℕ × ℕ × ℕ) : 0 ≤ radial t := by
    unfold radial longQuarticPrimePairWeight
    exact div_nonneg (div_nonneg (longColumnQuarticWeight_bounds lengthLarge _).1 (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have rampNonnegative (p : ℕ) : 0 ≤ ramp p := le_min zero_le_one (le_max_left _ _)
  have termNonnegative (t : ℕ × ℕ × ℕ) : 0 ≤ term t := by
    unfold term
    exact mul_nonneg (by positivity) (div_nonneg
      (mul_nonneg (mul_nonneg (radialNonnegative t) (rampNonnegative t.2.1)) (rampNonnegative t.2.2))
      (Nat.cast_nonneg _))
  have supportFacts (t : ℕ × ℕ × ℕ) (member : t ∈ support) :
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 * t.2.1 * t.2.2 < N ∧
      0 < (sprintTailSwitchedOldShortHat lower).ramp (log (t.1 : ℝ)) ∧
      0 < (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.1 : ℝ)) ∧
      0 < (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.2 : ℝ)) := by
    obtain ⟨members, nonzero⟩ := mem_filter.mp member
    obtain ⟨shortMember, longMembers⟩ := mem_product.mp members
    obtain ⟨firstMember, secondMember⟩ := mem_product.mp longMembers
    have shortPrime := (mem_filter.mp shortMember).2
    have firstPrime := (mem_filter.mp firstMember).2
    have secondPrime := (mem_filter.mp secondMember).2
    obtain ⟨_, _, _, ordered, _⟩ := sprintTailSwitched_smoothWeight_support
      lower NPositive radiusBelow shortPrime firstPrime secondPrime nonzero
    have weightPos := lt_of_le_of_ne (smoothWeight_nonnegative lower t) (Ne.symm nonzero)
    change 0 < pilotPoissonPacketProfileWeight N t *
      ((sprintTailSwitchedOldShortHat lower).ramp (log (t.1 : ℝ)) *
        (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.1 : ℝ)) *
        (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.2 : ℝ))) / 4 at weightPos
    have shortPos : 0 < (sprintTailSwitchedOldShortHat lower).ramp (log (t.1 : ℝ)) := by
      apply lt_of_le_of_ne (le_max_left _ _)
      intro zero
      change 0 = (sprintTailSwitchedOldShortHat lower).ramp (log (t.1 : ℝ)) at zero
      rw [← zero] at weightPos
      simp at weightPos
    have firstPos : 0 < (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.1 : ℝ)) := by
      apply lt_of_le_of_ne (le_max_left _ _)
      intro zero
      change 0 = (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.1 : ℝ)) at zero
      rw [← zero] at weightPos
      simp at weightPos
    have secondPos : 0 < (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.2 : ℝ)) := by
      apply lt_of_le_of_ne (le_max_left _ _)
      intro zero
      change 0 = (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.2 : ℝ)) at zero
      rw [← zero] at weightPos
      simp at weightPos
    exact ⟨shortPrime, firstPrime, secondPrime, ordered, shortPos, firstPos, secondPos⟩
  have included : support ⊆ wide := by
    intro t member
    obtain ⟨shortPrime, firstPrime, secondPrime, ordered, shortPos, firstPos, secondPos⟩ := supportFacts t member
    have afterLeft {window : Window} {x : ℝ} (positive : 0 < window.ramp x) : window.left < x := by
      by_contra! before
      rw [window.left_zero before] at positive
      exact (lt_irrefl _ positive)
    have shortLower : (3 / 32) * length - 1 / 80 < log (t.1 : ℝ) := afterLeft shortPos
    have firstLower : (31 / 96) * length < log (t.2.1 : ℝ) := afterLeft firstPos
    have secondLower : (31 / 96) * length < log (t.2.2 : ℝ) := afterLeft secondPos
    have shortPositive : (0 : ℝ) < t.1 := Nat.cast_pos.mpr shortPrime.pos
    have firstPositive : (0 : ℝ) < t.2.1 := Nat.cast_pos.mpr firstPrime.pos
    have secondPositive : (0 : ℝ) < t.2.2 := Nat.cast_pos.mpr secondPrime.pos
    have productBound : (t.1 : ℝ) * t.2.1 * t.2.2 ≤ N := by exact_mod_cast ordered.le
    have productLogs := log_le_log (mul_pos (mul_pos shortPositive firstPositive) secondPositive) productBound
    rw [log_mul (mul_pos shortPositive firstPositive).ne' secondPositive.ne',
      log_mul shortPositive.ne' firstPositive.ne'] at productLogs
    change _ ≤ length at productLogs
    have shortFloor : (337 / 3600) * length ≤ log (t.1 : ℝ) := by linarith only [shortLower, lower]
    have shortCeiling : log (t.1 : ℝ) ≤ (1 - 2 * (31 / 96)) * length := by linarith only [productLogs,firstLower,secondLower]
    have longMember {p : ℕ} (prime : p.Prime) (floor : (31 / 96) * length < log (p : ℝ))
        (ceiling : log (p : ℝ) ≤ (1 - 337 / 3600 - 31 / 96) * length) : p ∈ wideLong length := by
      have positive : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨
        (Nat.floor_lt (exp_pos _).le).mpr ((lt_log_iff_exp_lt positive).mp floor),
        Nat.le_floor ((log_le_iff_le_exp positive).mp ceiling)⟩, prime⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.ceil_le.mpr (by rw [← exp_log shortPositive]; exact exp_le_exp.mpr shortFloor),
        Nat.le_floor ((log_le_iff_le_exp shortPositive).mp shortCeiling)⟩, shortPrime⟩,
      mem_product.mpr ⟨longMember firstPrime firstLower (by linarith only [productLogs,shortFloor,secondLower]),
        longMember secondPrime secondLower (by linarith only [productLogs,shortFloor,firstLower])⟩⟩
  have pointwise (t : ℕ × ℕ × ℕ) (member : t ∈ support) :
      sprintTailSwitchedSmoothWeight lower t ≤ term t := by
    obtain ⟨shortPrime, firstPrime, secondPrime, ordered, _, firstPos, secondPos⟩ := supportFacts t member
    let shortHat := (sprintTailSwitchedOldShortHat lower).ramp (log (t.1 : ℝ))
    let firstHat := (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.1 : ℝ))
    let secondHat := (sprintTailSwitchedOldLongHat lower).ramp (log (t.2.2 : ℝ))
    have shortUpper : shortHat ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hats : shortHat * firstHat * secondHat ≤ ramp t.2.1 * ramp t.2.2 := by
      apply mul_le_mul _ (ramp_le_rising lower t.2.2) secondPos.le (rampNonnegative _)
      exact (mul_le_of_le_one_left firstPos.le shortUpper).trans (ramp_le_rising lower t.2.1)
    have factor := switchedQuarticDensity_eq_physicalWeight shortPrime.pos firstPrime.pos secondPrime.pos ordered
    unfold sprintTailSwitchedSmoothWeight pilotPoissonPacketProfileWeight term
    rw [factor]
    change length * ((N : ℝ) / t.1 * radial t) * (shortHat * firstHat * secondHat) / 4 ≤ _
    calc
      _ ≤ length * ((N : ℝ) / t.1 * radial t) * (ramp t.2.1 * ramp t.2.2) / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hats
          (mul_nonneg lengthPos.le (mul_nonneg (by positivity) (radialNonnegative t)))) (by norm_num)
      _ = _ := by ring
  calc
    _ = ∑ t ∈ support, sprintTailSwitchedSmoothWeight lower t := by
      symm
      apply sum_subset (filter_subset _ _)
      intro t member absent
      by_contra nonzero
      exact absent (mem_filter.mpr ⟨member, nonzero⟩)
    _ ≤ ∑ t ∈ support, term t := sum_le_sum pointwise
    _ ≤ ∑ t ∈ wide, term t := sum_le_sum_of_subset_of_nonneg included (fun t _ _ => termNonnegative t)
    _ = _ := by
      unfold wide term sprintTailSwitchedRawWide
      simp only [← mul_assoc, sum_product, sum_div, mul_sum]
      apply sum_congr rfl
      intro q _
      rw [Finset.sum_comm]

theorem sprintTailSwitched_rawWide_nonneg {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ))) :
    0 ≤ sprintTailSwitchedRawWide (log (N : ℝ)) := by
  apply (mul_nonneg_iff_of_pos_left (show 0 < (N : ℝ) / 6 by positivity)).mp
  exact (sum_nonneg (fun t _ => smoothWeight_nonnegative lower t)).trans
    (sprintTailSwitched_smoothWeightSum_le_wide lower NPositive radiusBelow)

#print axioms sprintTailSwitched_smoothWeightSum_le_wide

/-- Every short unit gate is at most one. Summing the resulting divisor
weights cancels one factor of the actual Selberg mass. -/
theorem sprintTailSwitched_legacyPrincipal_le_raw {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusLower : 7 ≤ radius) (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ))) :
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    (sprintTailSwitchedLegacyPrincipalPart lower radius).re ≤
      ordinaryHeadVolume N * (((N : ℝ) / 6) * sprintTailSwitchedRawWide (log (N : ℝ)) / mass) := by
  intro mass
  let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
  let primes := (range N).filter Nat.Prime
  let triples := primes ×ˢ (primes ×ˢ primes)
  let raw := ∑ t ∈ triples, sprintTailSwitchedSmoothWeight lower t
  have eligibleLarge (p : ℕ) (member : p ∈ switchedEligiblePrimes radius) : 2 < p :=
    (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec member).1
  have massPositive : 0 < mass := switchedDivisorMass_pos eligibleLarge (by omega)
  have headNonnegative : 0 ≤ ordinaryHeadVolume N := by
    rw [← sprintTailSwitched_principalHeadDensity_eq N]
    exact (upperSwitchSelbergHeadDensity_pos N).le
  rw [sprintTailSwitched_legacyPrincipal_eq_smoothDiagonal lower NPositive radiusLower radiusBelow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ headNonnegative
  calc
    _ ≤ ∑ factors ∈ indices, switchedDivisorWeight factors / mass ^ 2 * raw := by
      apply sum_le_sum
      intro factors member
      rw [sprintTailSwitched_smoothPacket_diagonal lower NPositive radiusBelow factors member]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg _ (sq_nonneg _))
      · apply sum_le_sum
        intro t _
        exact mul_le_of_le_one_right (smoothWeight_nonnegative lower t)
          (switchedShortUnitGate_bounds N radius t.1 factors).2
      · unfold switchedDivisorWeight
        apply prod_nonneg
        intro p belongs
        have large : (2 : ℝ) < p := by
          exact_mod_cast eligibleLarge p (mem_powerset.mp (mem_filter.mp member).1 belongs)
        exact div_nonneg zero_le_one (sub_nonneg.mpr large.le)
    _ = raw / mass := by
      rw [← sum_mul, ← Finset.sum_div]
      change mass / mass ^ 2 * raw = raw / mass
      field_simp [massPositive.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (sprintTailSwitched_smoothWeightSum_le_wide lower NPositive radiusBelow)
      massPositive.le

#print axioms sprintTailSwitched_legacyPrincipal_le_raw

end

end UnifiedSievePilot
