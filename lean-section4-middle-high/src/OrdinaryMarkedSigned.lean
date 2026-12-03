import OrdinaryStratifiedAverage

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped Classical

noncomputable section

def ordinaryCertainSlabCount (axis : ℕ) (parity : OrdinaryParity) (length level : ℝ) (word : List ℕ) : ℕ :=
  (Finset.univ.filter (fun part : Fin 16 => ordinaryRosserPasses parity
    (fun p => ordinaryPhysicalLabel length (ordinaryUpperSlabSample axis part) p / length) level word)).card

def ordinaryPossibleSlabCount (axis : ℕ) (parity : OrdinaryParity) (length level : ℝ) (word : List ℕ) : ℕ :=
  (Finset.univ.filter (fun part : Fin 16 => ordinaryRosserPasses parity
    (fun p => ordinaryPhysicalLabel length (ordinaryLowerSlabSample axis part) p / length) level word)).card

/-- The actual signed average is bounded above using possible tests on the
positive Möbius terms and certain tests on the negative terms. -/
theorem ordinaryStratifiedSignedSum_upper (coordinates : Finset ℕ)
    (axis : List ℕ → ↥coordinates) (parity : OrdinaryParity) {length level leftLevel rightLevel : ℝ}
    (positive : 0 < length) (left : leftLevel ≤ level) (right : level ≤ rightLevel)
    (divisors : Finset (List ℕ)) (mass : List ℕ → ℝ)
    (massNonnegative : ∀ word ∈ divisors, 0 ≤ mass word)
    (support : ∀ word ∈ divisors, ∀ p ∈ word, 2 < p) :
    let μ := uniformLabelDraws coordinates
    let accepted := fun sample word => ordinaryRosserPasses parity
      (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level word
    (∫ sample, ordinaryRosserSum divisors mass (accepted sample) ∂μ) ≤
      ∑ word ∈ divisors,
        if word.length % 2 = 0 then
          ((ordinaryPossibleSlabCount (axis word) parity length rightLevel word : ℝ) / 16) * mass word
        else -(((ordinaryCertainSlabCount (axis word) parity length leftLevel word : ℝ) / 16) * mass word) := by
  classical
  dsimp only
  let μ := uniformLabelDraws coordinates
  let signed := fun word : List ℕ => if word.length % 2 = 0 then mass word else -mass word
  let event := fun word : List ℕ => {sample : ↥coordinates → ℝ | ordinaryRosserPasses parity
    (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level word}
  have averaged := (ordinaryWeightedAcceptance_integral coordinates parity length level divisors id signed).2
  have identity : (∫ sample, ordinaryRosserSum divisors mass (fun word => sample ∈ event word) ∂μ) =
      ∑ word ∈ divisors, μ.real (event word) * signed word := by
    simpa only [ordinaryRosserSum, id_eq, event, signed, Set.indicator_apply, Set.mem_setOf_eq] using averaged
  change (∫ sample, ordinaryRosserSum divisors mass (fun word => sample ∈ event word) ∂μ) ≤ _
  rw [identity]
  apply Finset.sum_le_sum
  intro word member
  have enclosure := ordinaryStratifiedRosserProbability coordinates (axis word) parity positive left right
    word (support word member)
  have lower : (ordinaryCertainSlabCount (axis word) parity length leftLevel word : ℝ) / 16 ≤ μ.real (event word) :=
    enclosure.1
  have upper : μ.real (event word) ≤ (ordinaryPossibleSlabCount (axis word) parity length rightLevel word : ℝ) / 16 :=
    enclosure.2
  by_cases evenLength : word.length % 2 = 0
  · simpa only [signed, ite_eq_left evenLength] using mul_le_mul_of_nonneg_right upper (massNonnegative word member)
  · simpa only [signed, ite_eq_right evenLength, mul_neg] using
      neg_le_neg (mul_le_mul_of_nonneg_right lower (massNonnegative word member))

#print axioms ordinaryStratifiedSignedSum_upper

end

end UnifiedSievePilot
