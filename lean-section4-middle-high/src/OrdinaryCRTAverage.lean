import OrdinaryHead105Spectrum

namespace UnifiedSievePilot

open MeasureTheory Set Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.LowerSwitchedProofDeletion (upperCoefficient)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

def ordinaryCRTDrawEvent (coordinates : Finset ℕ) (parity : OrdinaryParity)
    (length level : ℝ) (divisor : Finset ℕ) : Set (↥coordinates → ℝ) :=
  {sample | ordinaryRosserPasses parity
    (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level
    ((divisor.filter (fun p => 7 < p)).sort (· ≥ ·))}

/-- The totient-normalized actual signed coefficient after averaging the
independent physical labels. The head has already been expanded exactly. -/
def ordinaryCRTAvgCoefficient (coordinates : Finset ℕ) (parity : OrdinaryParity)
    (length level : ℝ) (divisor : Finset ℕ) : ℝ :=
  (uniformLabelDraws coordinates).real (ordinaryCRTDrawEvent coordinates parity length level divisor) *
    ((-1 : ℝ) ^ divisor.card / ((modulus divisor).totient : ℝ))

theorem ordinaryCRTGroupedCoefficient_average (tail : Finset ℕ) (parity : OrdinaryParity)
    (length level : ℝ) (conductor : Finset ℕ) :
    let eligible := ordinarySpectrumHead ∪ tail
    let μ := uniformLabelDraws tail
    let family := fun sample => ordinaryAcceptedFamily tail parity
      (fun p => ordinaryPhysicalLabel length (sieveSample tail sample) p / length) level
    let grouped := fun sample => upperCoefficient
      (ordinaryCRTSignCoefficient (ordinarySpectrumAllowed (family sample))) eligible conductor
    Integrable grouped μ ∧ upperCoefficient (ordinaryCRTAvgCoefficient tail parity length level) eligible conductor =
      ∫ sample, grouped sample ∂μ := by
  dsimp only
  let eligible := ordinarySpectrumHead ∪ tail
  let μ := uniformLabelDraws tail
  let family := fun sample => ordinaryAcceptedFamily tail parity
    (fun p => ordinaryPhysicalLabel length (sieveSample tail sample) p / length) level
  let grouped := fun sample => upperCoefficient
    (ordinaryCRTSignCoefficient (ordinarySpectrumAllowed (family sample))) eligible conductor
  let event := ordinaryCRTDrawEvent tail parity length level
  let signed := fun d : Finset ℕ => if conductor ⊆ d then (-1 : ℝ) ^ d.card / ((modulus d).totient : ℝ) else 0
  have contained (d : Finset ℕ) (present : d ∈ eligible.powerset) : (d.filter (fun p => 7 < p)) ⊆ tail := by
    intro p selected
    obtain ⟨inDivisor, large⟩ := Finset.mem_filter.mp selected
    rcases Finset.mem_union.mp (Finset.mem_powerset.mp present inDivisor) with inHead | inTail
    · simp [ordinarySpectrumHead] at inHead
      rcases inHead with rfl | rfl | rfl <;> omega
    · exact inTail
  have pointwise (sample : ↥tail → ℝ) : grouped sample =
      ∑ d ∈ eligible.powerset, (event d).indicator (fun _ => signed d) sample := by
    unfold grouped upperCoefficient
    apply Finset.sum_congr rfl
    intro d present
    have admitted : ordinarySpectrumAllowed (family sample) d ↔ sample ∈ event d := by
      simp only [ordinarySpectrumAllowed, family, ordinaryAcceptedFamily, Finset.mem_filter, Finset.mem_powerset,
        contained d present, true_and, event, ordinaryCRTDrawEvent, Set.mem_ofPred_eq]
    by_cases inConductor : conductor ⊆ d <;> by_cases accepted : sample ∈ event d <;>
      simp [ordinaryCRTSignCoefficient, admitted, inConductor, accepted, signed]
  have weighted := ordinaryWeightedAcceptance_integral tail parity length level eligible.powerset
    (fun d => (d.filter (fun p => 7 < p)).sort (· ≥ ·)) signed
  have integrable : Integrable grouped μ := weighted.1.congr (ae_of_all _ (fun x => (pointwise x).symm))
  have total := (integral_congr_ae (ae_of_all μ pointwise)).trans weighted.2
  refine ⟨integrable, ?_⟩
  change upperCoefficient (ordinaryCRTAvgCoefficient tail parity length level) eligible conductor = ∫ sample, grouped sample ∂μ
  rw [total]
  unfold upperCoefficient ordinaryCRTAvgCoefficient
  apply Finset.sum_congr rfl
  intro d _
  by_cases member : conductor ⊆ d <;> simp [member, signed, event, μ, ordinaryCRTDrawEvent]

theorem ordinaryCRTAverageFourier_le (tail : Finset ℕ) (parity : OrdinaryParity)
    (length level : ℝ) (price : ℕ → ℝ) (nonnegative : ∀ m, 0 ≤ price m) :
    let eligible := ordinarySpectrumHead ∪ tail
    let μ := uniformLabelDraws tail
    let family := fun sample => ordinaryAcceptedFamily tail parity
      (fun p => ordinaryPhysicalLabel length (sieveSample tail sample) p / length) level
    ordinaryCRTFourierMoment eligible (ordinaryCRTAvgCoefficient tail parity length level) price ≤
      ∫ sample, ordinaryCRTFourierMoment eligible
        (ordinaryCRTSignCoefficient (ordinarySpectrumAllowed (family sample))) price ∂μ := by
  dsimp only
  let eligible := ordinarySpectrumHead ∪ tail
  let μ := uniformLabelDraws tail
  let family := fun sample => ordinaryAcceptedFamily tail parity
    (fun p => ordinaryPhysicalLabel length (sieveSample tail sample) p / length) level
  let grouped := fun conductor sample => upperCoefficient
      (ordinaryCRTSignCoefficient (ordinarySpectrumAllowed (family sample))) eligible conductor
  have swap (conductor : Finset ℕ) := ordinaryCRTGroupedCoefficient_average tail parity length level conductor
  have integrable (conductor : Finset ℕ) : Integrable (fun sample => |grouped conductor sample| *
      ((primitiveFamily (modulus conductor)).card : ℝ) * price (modulus conductor)) μ := by
    have absIntegrable : Integrable (fun sample => |grouped conductor sample|) μ := (swap conductor).1.abs
    exact (absIntegrable.mul_const _).mul_const _
  unfold ordinaryCRTFourierMoment
  rw [integral_finsetSum _ (fun conductor _ => integrable conductor)]
  apply Finset.sum_le_sum
  intro conductor _
  rw [(swap conductor).2]
  have normBound : |∫ x, grouped conductor x ∂μ| ≤ ∫ x, |grouped conductor x| ∂μ := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun x => grouped conductor x) (μ := μ))
  rw [integral_mul_const, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right normBound (Nat.cast_nonneg _)) (nonnegative _)

private theorem ordinaryCRTPointwiseMoment_integrable (tail : Finset ℕ) (parity : OrdinaryParity)
    (length level : ℝ) (price : ℕ → ℝ) :
    let eligible := ordinarySpectrumHead ∪ tail
    let family := fun sample => ordinaryAcceptedFamily tail parity
      (fun p => ordinaryPhysicalLabel length (sieveSample tail sample) p / length) level
    Integrable (fun sample => ordinaryCRTFourierMoment eligible
      (ordinaryCRTSignCoefficient (ordinarySpectrumAllowed (family sample))) price) (uniformLabelDraws tail) := by
  dsimp only [ordinaryCRTFourierMoment]
  apply integrable_finsetSum
  intro conductor _
  exact (((ordinaryCRTGroupedCoefficient_average tail parity length level conductor).1.abs).mul_const _).mul_const _

/-- The head-105 charge of the actual averaged coefficients is bounded by
the positive weighted sums of true tail acceptance probabilities. -/
theorem ordinaryPilotAverageHead105_moments {number : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ))
    (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (parity : OrdinaryParity) {level : ℝ} (levelBound : level ≤ 19 / 40) :
    let length := Real.log (number : ℝ)
    let tail := (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).toFinset
    let eligible := ordinarySpectrumHead ∪ tail
    let μ := uniformLabelDraws tail
    let coefficient := ordinaryCRTAvgCoefficient tail parity length level
    let accepted := fun d : Finset ℕ => {sample : ↥tail → ℝ | ordinaryRosserPasses parity
      (fun p => ordinaryPhysicalLabel length (sieveSample tail sample) p / length) level (d.sort (· ≥ ·))}
    let positiveMass := ∑ d ∈ tail.powerset, μ.real (accepted d) * ordinaryPositiveMass d
    let positiveLog := ∑ d ∈ tail.powerset, μ.real (accepted d) * ordinaryPositiveLogMoment d
    ordinaryCRTFourierMoment eligible coefficient (fun _ => 1) ≤ (5 / 2 : ℝ) * positiveMass ∧
      ordinaryCRTFourierMoment eligible coefficient (fun m => Real.log (m : ℝ)) ≤
        (5 / 2 : ℝ) * (positiveLog + Real.log 105 / 2 * positiveMass) := by
  dsimp only
  let length := Real.log (number : ℝ)
  let tail := (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).toFinset
  let eligible := ordinarySpectrumHead ∪ tail
  let μ := uniformLabelDraws tail
  let family := fun sample => ordinaryAcceptedFamily tail parity
    (fun p => ordinaryPhysicalLabel length (sieveSample tail sample) p / length) level
  let accepted := fun d : Finset ℕ => {sample : ↥tail → ℝ | ordinaryRosserPasses parity
    (fun p => ordinaryPhysicalLabel length (sieveSample tail sample) p / length) level (d.sort (· ≥ ·))}
  have expected (weight : Finset ℕ → ℝ) :
      Integrable (fun sample => ∑ d ∈ family sample, weight d) μ ∧
      (∫ sample, ∑ d ∈ family sample, weight d ∂μ) = ∑ d ∈ tail.powerset, μ.real (accepted d) * weight d := by
    have expansion (sample : ↥tail → ℝ) :
        ∑ d ∈ family sample, weight d = ∑ d ∈ tail.powerset, (accepted d).indicator (fun _ => weight d) sample := by
      simp only [family, ordinaryAcceptedFamily, Finset.sum_filter, accepted, Set.indicator_apply, Set.mem_ofPred_eq]
    have weighted := ordinaryWeightedAcceptance_integral tail parity length level tail.powerset
      (fun d => d.sort (· ≥ ·)) weight
    exact ⟨weighted.1.congr (ae_of_all μ (fun sample => (expansion sample).symm)),
      (integral_congr_ae (ae_of_all μ expansion)).trans weighted.2⟩
  have afterHead := (ordinaryDraws_unit_ae tail).mono (fun sample valid =>
    ordinaryPilotHead105Spectrum_bounds positive left right (sieveSample tail sample) valid parity levelBound)
  have nonnegativeLog (m : ℕ) : 0 ≤ Real.log (m : ℝ) := by
    by_cases zero : m = 0
    · simp [zero]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero zero)
  have absolute := integral_mono_ae (ordinaryCRTPointwiseMoment_integrable tail parity length level (fun _ => 1))
    ((expected ordinaryPositiveMass).1.const_mul (5 / 2 : ℝ)) (afterHead.mono fun _ h => h.1)
  have moment := integral_mono_ae (ordinaryCRTPointwiseMoment_integrable tail parity length level fun m => Real.log (m : ℝ))
    (((expected ordinaryPositiveLogMoment).1.add ((expected ordinaryPositiveMass).1.const_mul (Real.log 105 / 2))).const_mul
      (5 / 2 : ℝ)) (afterHead.mono fun _ h => h.2)
  rw [integral_const_mul, (expected ordinaryPositiveMass).2] at absolute
  have splitMoment :
      (∫ sample, ((fun sample => ∑ d ∈ family sample, ordinaryPositiveLogMoment d) +
         (fun sample => Real.log 105 / 2 * (∑ d ∈ family sample, ordinaryPositiveMass d))) sample ∂μ) =
        (∫ sample, ∑ d ∈ family sample, ordinaryPositiveLogMoment d ∂μ) +
          ∫ sample, Real.log 105 / 2 * (∑ d ∈ family sample, ordinaryPositiveMass d) ∂μ := by
    exact integral_add (expected ordinaryPositiveLogMoment).1
      ((expected ordinaryPositiveMass).1.const_mul (Real.log 105 / 2))
  rw [integral_const_mul, splitMoment, integral_const_mul, (expected ordinaryPositiveLogMoment).2,
    (expected ordinaryPositiveMass).2] at moment
  exact ⟨(ordinaryCRTAverageFourier_le tail parity length level (fun _ => 1) (fun _ => zero_le_one)).trans absolute,
    (ordinaryCRTAverageFourier_le tail parity length level (fun m => Real.log (m : ℝ)) nonnegativeLog).trans moment⟩

#print axioms ordinaryCRTGroupedCoefficient_average
#print axioms ordinaryCRTAverageFourier_le
#print axioms ordinaryPilotAverageHead105_moments

end

end UnifiedSievePilot
