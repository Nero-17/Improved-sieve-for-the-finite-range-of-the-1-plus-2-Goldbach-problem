import PilotPoissonPacketBands
import SwitchedCoreDiagonal
import SwitchedHeadedPacketMass

namespace UnifiedSievePilot

open Finset Real ChenMiddle.Conversion ChenSections.PrimitiveCharacters
open ChenSections.SectionFour.QuadraticMellin
open scoped Classical

noncomputable section

def pilotPoissonPacketProfileWeight (N : ℕ) (t : ℕ × ℕ × ℕ) : ℝ :=
  log (N : ℝ) *
    quadraticProfile (log (N : ℝ)) 4 (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / N)

def pilotPoissonPacketBandSeries (N f : ℕ) (positive : 0 < log (N : ℝ))
    (upperBand : Bool) (principal : Finset ℕ) : ℂ :=
  let length := log (N : ℝ)
  let window := pilotPoissonWindow length upperBand positive
  let primes := (range N).filter Nat.Prime
  ∑ χ ∈ primitiveFamily f, star (χ N) *
    characterTriple χ N length (pilotPoissonShortPoints length upperBand) primes primes
      (pilotPoissonPhysicalShortWeight N length upperBand principal) window.ramp window.ramp

private theorem packet_split_bands (length : ℝ) (domain : Finset (ℕ × ℕ × ℕ))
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

set_option maxHeartbeats 1800000 in
/-- Exact split of one retained physical Selberg packet. The denominator
attached to each short prime becomes the common square and the short collision factor. -/
theorem pilotPoissonPhysicalPacket_eq_bands {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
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
        (Complex.ofReal (pilotPoissonCollisionScale false) *
            pilotPoissonPacketBandSeries N modulus (by linarith) false principal +
          Complex.ofReal (pilotPoissonCollisionScale true) *
            pilotPoissonPacketBandSeries N modulus (by linarith) true principal) := by
  intro length radius common principal active modulus total coefficient
  have positive : 0 < length := by dsimp only [length]; linarith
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
        Complex.ofReal (scale * pilotPoissonCollisionScale upperBand) *
          (-1 : ℂ) ^ active.card * pilotPoissonPacketBandSeries N modulus positive upperBand principal := by
    let bandDomain := (switchedAmbientTriples N).filter (fun t => pilotPoissonBandMark length upperBand t.1)
    let weight := pilotPoissonPhysicalShortWeight N length upperBand principal
    let term (χ : DirichletCharacter ℂ modulus) (t : ℕ × ℕ × ℕ) :=
      χ (t.1 * t.2.1 * t.2.2 : ℕ) * Complex.ofReal
        (weight (log (t.1 : ℝ)) * revisedUpperLongWeight length t.2.1 *
          revisedUpperLongWeight length t.2.2 *
          quadraticProfile length 4 (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / N))
    have series : pilotPoissonPacketBandSeries N modulus positive upperBand principal =
        ∑ χ ∈ primitiveFamily modulus, star (χ N) * ∑ t ∈ bandDomain, term χ t := by
      unfold pilotPoissonPacketBandSeries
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
    obtain ⟨_, reciprocal, _, _⟩ := pilotSwitched_collision_control left right qPrime rawMember.2.2.1
    have denominator :
        ((total - switchedDivisorMass (switchedEligiblePrimes radius) (radius / t.1) /
          ((t.1 : ℝ) - 2)) ^ 2)⁻¹ =
          total⁻¹ ^ 2 * switchedCollisionFactor radius t.1 := by
      rw [← inv_pow]
      exact reciprocal
    have amplitude := pilotPoissonPhysicalShortWeight_scaled N length upperBand principal qPrime.pos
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
          (scale * pilotPoissonCollisionScale upperBand) *
            (weight (log (t.1 : ℝ)) * firstLong * secondLong * profile) := by
      unfold outer
      rw [div_eq_mul_inv (length * profile * (original * firstLong * secondLong) / 4), denominator]
      calc
        _ = scale * firstLong * secondLong * profile *
            (original * gate * switchedCollisionFactor radius t.1) := by unfold scale; ring
        _ = _ := by
          have eq : original * gate * switchedCollisionFactor radius t.1 =
              pilotPoissonCollisionScale upperBand * weight (log (t.1 : ℝ)) := amplitude.symm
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
  rw [packet_split_bands length _ raw, band false, band true]
  unfold coefficient scale headCoefficient
  push_cast
  ring

#print axioms pilotPoissonPhysicalPacket_eq_bands

end

end UnifiedSievePilot
