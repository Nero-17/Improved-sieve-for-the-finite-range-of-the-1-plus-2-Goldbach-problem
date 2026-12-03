import SprintLowSwitchedPrincipalCore
import PilotPoissonPacketPrice

namespace UnifiedSievePilot

open Finset Real ChenMiddle.Conversion ChenSections.PrimitiveCharacters
open ChenSections.SectionFour.QuadraticMellin
open scoped Classical

noncomputable section

/-- The exact restricted-mass collision factor is retained inside the short
amplitude. A positive scalar can be extracted independently for each band. -/
def sprintSwitched_shortWeight (N : ℕ) (length : ℝ) (collisionCap : Bool → ℝ)
    (upperBand : Bool) (principal : Finset ℕ) (u : ℝ) : ℝ :=
  let q := ⌊exp u⌋₊
  let radius := ⌊switchedRadius length⌋₊
  (1 - revisedUpperLongWeight length q / 3) *
    switchedShortUnitGate N radius q principal *
    sprintSwitchedExactCollision radius q / collisionCap upperBand

theorem sprintSwitched_shortWeight_scaled (N : ℕ) (length : ℝ) (collisionCap : Bool → ℝ)
    (upperBand : Bool) (principal : Finset ℕ) {q : ℕ}
    (capPositive : 0 < collisionCap upperBand) (positive : 0 < q) :
    collisionCap upperBand * sprintSwitched_shortWeight N length collisionCap upperBand principal
      (log (q : ℝ)) =
    (1 - revisedUpperLongWeight length q / 3) *
      switchedShortUnitGate N ⌊switchedRadius length⌋₊ q principal *
      sprintSwitchedExactCollision ⌊switchedRadius length⌋₊ q := by
  simp only [sprintSwitched_shortWeight, exp_log (Nat.cast_pos.mpr positive), Nat.floor_natCast]
  field_simp [capPositive.ne']
  <;> ring

theorem sprintSwitched_shortWeight_bound {N q : ℕ} {length : ℝ} (collisionCap : Bool → ℝ)
    (upperBand : Bool) (principal : Finset ℕ)
    (capPositive : 0 < collisionCap upperBand) (positive : 0 < q)
    (collisionBound : sprintSwitchedExactCollision ⌊switchedRadius length⌋₊ q ≤ collisionCap upperBand) :
    |sprintSwitched_shortWeight N length collisionCap upperBand principal (log (q : ℝ))| ≤ 1 := by
  simp only [sprintSwitched_shortWeight, exp_log (Nat.cast_pos.mpr positive), Nat.floor_natCast]
  have weightNonnegative : 0 ≤ 1 - revisedUpperLongWeight length q / 3 := by
    linarith only [revisedUpperLongWeight_le_one length q]
  have weightBound : 1 - revisedUpperLongWeight length q / 3 ≤ 1 := by
    linarith only [revisedUpperLongWeight_nonneg length q]
  have gate := switchedShortUnitGate_bounds N ⌊switchedRadius length⌋₊ q principal
  have collisionNonnegative : 0 ≤ sprintSwitchedExactCollision ⌊switchedRadius length⌋₊ q := by
    unfold sprintSwitchedExactCollision
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg weightNonnegative gate.1) collisionNonnegative)
    capPositive.le)]
  apply (div_le_one capPositive).mpr
  exact (mul_le_of_le_one_left collisionNonnegative
    ((mul_le_of_le_one_right weightNonnegative gate.2).trans weightBound)).trans collisionBound

def sprintSwitched_bandSeries (N f : ℕ) (collisionCap : Bool → ℝ)
    (positive : 0 < log (N : ℝ)) (upperBand : Bool) (principal : Finset ℕ) : ℂ :=
  let length := log (N : ℝ)
  let window := pilotPoissonWindow length upperBand positive
  let primes := (range N).filter Nat.Prime
  ∑ χ ∈ primitiveFamily f, star (χ N) *
    characterTriple χ N length (pilotPoissonShortPoints length upperBand) primes primes
      (sprintSwitched_shortWeight N length collisionCap upperBand principal) window.ramp window.ramp

private theorem sprintSwitched_packetSplitBands (length : ℝ) (domain : Finset (ℕ × ℕ × ℕ))
    (term : (ℕ × ℕ × ℕ) → ℂ) :
    (∑ t ∈ domain, term t) =
      (∑ t ∈ domain.filter (fun t => pilotPoissonBandMark length false t.1), term t) +
        ∑ t ∈ domain.filter (fun t => pilotPoissonBandMark length true t.1), term t := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases before : log (t.1 : ℝ) ≤ (77 / 288 : ℝ) * length
  · simp [pilotPoissonBandMark, before, not_lt_of_ge before]
  · simp [pilotPoissonBandMark, before, lt_of_not_ge before]

set_option maxHeartbeats 2100000 in
/-- Exact split of one retained physical Selberg packet. The denominator
attached to each short prime becomes the common square and the short collision factor. -/
theorem sprintSwitched_packet_eq_bands {N : ℕ}
    (lower : 42 ≤ log (N : ℝ)) (collisionCap : Bool → ℝ)
    (positiveCap : ∀ band, 0 < collisionCap band)
    (NPositive : 0 < N) (first second head selected : Finset ℕ)
    (noMissing : ∀ p ∈ selected ∪ ((first \ second) ∪ (second \ first)),
      p ∉ switchedMissingPrimes N ⌊switchedRadius (log (N : ℝ))⌋₊) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let common := first ∩ second
    let principal := common \ selected
    let active := head ∪ (selected ∪ ((first \ second) ∪ (second \ first)))
    let modulus := ∏ p ∈ active, p
    let total := switchedDivisorMass (switchedEligiblePrimes radius) radius
    let coefficient := length / 4 * total⁻¹ ^ 2 *
      (switchedDivisorWeight first * switchedDivisorWeight second) * switchedDivisorWeight head *
      (∏ p ∈ selected, (3 - (p : ℝ))) * (∏ p ∈ principal, ((p : ℝ) - 2))
    switchedCorePacketTerm N radius (pilotPoissonPacketProfileWeight N) first second head selected =
      Complex.ofReal coefficient * (-1 : ℂ) ^ active.card *
        (Complex.ofReal (collisionCap false) *
            sprintSwitched_bandSeries N modulus collisionCap (by linarith) false principal +
          Complex.ofReal (collisionCap true) *
            sprintSwitched_bandSeries N modulus collisionCap (by linarith) true principal) := by
  intro length radius common principal active modulus total coefficient
  have positive : 0 < length := by dsimp only [length]; linarith
  obtain ⟨cutoffLower, cutoffLeRadius⟩ := sprintSwitched_geometry lower
  have radiusPositive : 0 < radius := (show 0 < (7 : ℕ) by decide).trans_le
    ((Nat.le_floor_iff (switchedRadius_pos _).le).mpr
      (by exact_mod_cast cutoffLower.le.trans cutoffLeRadius))
  have totalPositive : 0 < total :=
    (by norm_num : (0 : ℝ) < 1).trans_le (sprintSwitched_massLower radiusPositive)
  let headCoefficient := switchedDivisorWeight head * (∏ p ∈ selected, (3 - (p : ℝ))) *
    (∏ p ∈ principal, ((p : ℝ) - 2))
  let scale := length / 4 * total⁻¹ ^ 2 * headCoefficient
  let raw (t : ℕ × ℕ × ℕ) :=
    Complex.ofReal (pilotPoissonPacketProfileWeight N t *
      ((1 - revisedUpperLongWeight length t.1 / 3) *
        revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2) / 4 /
      (total - switchedDivisorMass (switchedEligiblePrimes radius) (radius / t.1) /
        ((t.1 : ℝ) - 2)) ^ 2) *
      switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 head common selected
        ((first \ second) ∪ (second \ first))
  have band (upperBand : Bool) :
      (∑ t ∈ (switchedAmbientTriples N).filter (fun t => pilotPoissonBandMark length upperBand t.1), raw t) =
        Complex.ofReal (scale * collisionCap upperBand) *
          (-1 : ℂ) ^ active.card * sprintSwitched_bandSeries N modulus collisionCap positive upperBand principal := by
    let bandDomain := (switchedAmbientTriples N).filter (fun t => pilotPoissonBandMark length upperBand t.1)
    let weight := sprintSwitched_shortWeight N length collisionCap upperBand principal
    let term (χ : DirichletCharacter ℂ modulus) (t : ℕ × ℕ × ℕ) :=
      χ (t.1 * t.2.1 * t.2.2 : ℕ) * Complex.ofReal
        (weight (log (t.1 : ℝ)) * revisedUpperLongWeight length t.2.1 *
          revisedUpperLongWeight length t.2.2 *
          quadraticProfile length 4 (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / N))
    have series : sprintSwitched_bandSeries N modulus collisionCap positive upperBand principal =
        ∑ χ ∈ primitiveFamily modulus, star (χ N) * ∑ t ∈ bandDomain, term χ t := by
      unfold sprintSwitched_bandSeries
      apply sum_congr rfl
      intro χ _
      congr 1
      exact (pilotPoissonPhysicalBand_eq_characterTriple positive NPositive upperBand χ weight).symm
    rw [series]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply sum_congr rfl
    intro t member
    have ambient : t ∈ switchedAmbientTriples N := (mem_filter.mp member).1
    have rawMember := mem_filter.mp ambient
    have qPrime : t.1.Prime := (mem_filter.mp (mem_product.mp rawMember.1).1).2
    have denominator :
        ((total - switchedDivisorMass (switchedEligiblePrimes radius) (radius / t.1) /
          ((t.1 : ℝ) - 2)) ^ 2)⁻¹ =
          total⁻¹ ^ 2 * sprintSwitchedExactCollision radius t.1 := by
      unfold sprintSwitchedExactCollision
      change _ = total⁻¹ ^ 2 * (total ^ 2 / _)
      simp only [div_eq_mul_inv]
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 totalPositive.ne'), one_mul]
    have amplitude := sprintSwitched_shortWeight_scaled N length collisionCap upperBand
      principal (positiveCap upperBand) qPrime.pos
    let profile := quadraticProfile length 4 (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / N)
    let gate := switchedShortUnitGate N radius t.1 principal
    let original := (1 - revisedUpperLongWeight length t.1 / 3)
    let firstLong := revisedUpperLongWeight length t.2.1
    let secondLong := revisedUpperLongWeight length t.2.2
    let outer := length * profile * (original * firstLong * secondLong) / 4 /
      (total - switchedDivisorMass (switchedEligiblePrimes radius) (radius / t.1) /
        ((t.1 : ℝ) - 2)) ^ 2
    have product :
        outer * (headCoefficient * gate) =
          (scale * collisionCap upperBand) *
            (weight (log (t.1 : ℝ)) * firstLong * secondLong * profile) := by
      unfold outer
      rw [div_eq_mul_inv (length * profile * (original * firstLong * secondLong) / 4), denominator]
      calc
        _ = scale * firstLong * secondLong * profile *
            (original * gate * sprintSwitchedExactCollision radius t.1) := by unfold scale; ring
        _ = _ := by
          have eq : original * gate * sprintSwitchedExactCollision radius t.1 =
              collisionCap upperBand * weight (log (t.1 : ℝ)) := amplitude.symm
          rw [eq]
          ring
    have headed :
        switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 head common selected
          ((first \ second) ∪ (second \ first)) =
        Complex.ofReal (headCoefficient * gate) * (-1 : ℂ) ^ active.card *
          ∑ χ ∈ primitiveFamily modulus, star (χ N) * χ (t.1 * t.2.1 * t.2.2 : ℕ) := by
      unfold switchedHeadedPacketValue
      rw [if_pos noMissing]
      simp only [headCoefficient, gate, modulus, active, Nat.cast_mul]
      <;> rfl
    change Complex.ofReal outer * _ = _
    rw [headed, ← mul_assoc _ (_ * (-1 : ℂ) ^ active.card), ← mul_assoc _ _ ((-1 : ℂ) ^ active.card),
      ← Complex.ofReal_mul, product, Complex.ofReal_mul]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro χ _
    dsimp only [term]
    ring
  change Complex.ofReal (switchedDivisorWeight first * switchedDivisorWeight second) *
      (∑ t ∈ switchedAmbientTriples N, raw t) = _
  rw [sprintSwitched_packetSplitBands length _ raw, band false, band true]
  unfold coefficient scale headCoefficient
  push_cast
  ring

#print axioms sprintSwitched_shortWeight_bound
#print axioms sprintSwitched_packet_eq_bands

end

end UnifiedSievePilot
