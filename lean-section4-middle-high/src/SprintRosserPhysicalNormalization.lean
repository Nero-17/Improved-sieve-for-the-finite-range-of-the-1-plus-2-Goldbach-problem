import SprintRosserPrimeCells
import SprintRosserLargest

namespace UnifiedSievePilot

open ChenSections.UpperLabels

noncomputable section

theorem normalizedRosserFixedGap_scale (density labels : ℕ → ℝ) (capacity : ℝ)
    (primes : List ℕ) {scale : ℝ} (positive : 0 < scale) :
    normalizedRosserFixedGap density (fun p => scale * labels p) (scale * capacity) primes =
      normalizedRosserFixedGap density labels capacity primes := by
  have sumScaled (selected : List ℕ) :
      (selected.map (fun p => scale * labels p)).sum = scale * (selected.map labels).sum := by
    induction selected with
    | nil => simp
    | cons prime tail ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  have passEquals :
      actualLabelPass (fun p => scale * labels p) (scale * capacity) = actualLabelPass labels capacity := by
    funext selected p
    unfold actualLabelPass
    rw [sumScaled, ← mul_assoc, mul_comm 3 scale, mul_assoc, ← mul_add]
    have comparison : scale * ((selected.map labels).sum + 3 * labels p) < scale * capacity ↔
        (selected.map labels).sum + 3 * labels p < capacity :=
      ⟨fun h => lt_of_mul_lt_mul_left h positive.le, fun h => mul_lt_mul_of_pos_left h positive⟩
    simp only [comparison]
  simp only [normalizedRosserFixedGap, passEquals]

private theorem exists_rosserPrimeRank {prime : ℕ} {primes : List ℕ} (member : prime ∈ primes) :
    ∃ index, index < primes.length ∧ rosserPrimeByRank primes index = prime := by
  induction primes with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨index, inRange, equation⟩ := ih member
      exact ⟨index + 1, by simpa using inRange, equation⟩

/-- The original ordinary Rosser labels equal the bottom-one physical
coordinate labels after dividing by the true positive lowest label. -/
theorem ordinaryPhysicalLabel_div_floor {number : ℕ} (positive : 0 < number)
    (lengthPositive : 0 < Real.log (number : ℝ)) (sample : ℕ → ℝ) (prime : ℕ) :
    let length := Real.log (number : ℝ)
    let cutoff := Real.exp ((3 / 32 : ℝ) * length)
    let primes := (ordinaryPrimePrefix ⌊cutoff⌋₊).sort (· ≥ ·)
    let density (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)
    let product := sieveProduct density primes
    primes.Pairwise (· > ·) → prime ∈ primes →
    ordinaryPhysicalLabel length sample prime / (((3 / 32 : ℝ) * length) * product) =
      rosserCellLabel (sieveProduct density (primes.filter (fun p => decide (p < prime))))⁻¹
        (density prime) (sample prime) := by
  intro length cutoff primes density product sorted member
  have primeAbove (p : ℕ) (inList : p ∈ primes) : 2 < p := by
    exact (by decide : (2 : ℕ) ≤ 7).trans_lt
      (Finset.mem_filter.mp ((Finset.mem_sort _).mp inList)).2.1
  have densityLess (p : ℕ) (inList : p ∈ primes) : density p < 1 := by
    have above : (2 : ℝ) < p := by exact_mod_cast primeAbove p inList
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have productPositive : 0 < product := sieveProduct_pos densityLess
  obtain ⟨index, inRange, equation⟩ := exists_rosserPrimeRank member
  have label := ordinaryPhysicalLabel_eq_ranked_rosserCell positive lengthPositive sample index sorted inRange
  have endpointEquality := endpoint_eq_full_div_unused primes index primeAbove sorted inRange
  dsimp only at endpointEquality
  change ordinaryPhysicalLabel length sample (rosserPrimeByRank primes index) /
      ((3 / 32 : ℝ) * length) =
    rosserCellLabel (endpoint (rosserDensityByRank primes) (index + 1))
      (rosserDensityByRank primes index) (sample (rosserPrimeByRank primes index)) at label
  have rankDensity : rosserDensityByRank primes index = density prime := by
    unfold rosserDensityByRank
    rw [equation]
  rw [equation, rankDensity] at label
  rw [equation] at endpointEquality
  rw [← div_div, label, endpointEquality]
  unfold rosserCellLabel
  change ((product / sieveProduct density (primes.filter (fun p => decide (p < prime)))) /
      (1 - density prime * sample prime)) / product = _
  have tailPositive : 0 < sieveProduct density (primes.filter (fun p => decide (p < prime))) := by
    apply sieveProduct_pos
    intro p inTail
    exact densityLess p (List.mem_filter.mp inTail).1
  by_cases denominator : 1 - density prime * sample prime = 0
  · simp [denominator]
  · field_simp [productPositive.ne', tailPositive.ne', denominator]

#print axioms normalizedRosserFixedGap_scale
#print axioms ordinaryPhysicalLabel_div_floor

end

end UnifiedSievePilot
