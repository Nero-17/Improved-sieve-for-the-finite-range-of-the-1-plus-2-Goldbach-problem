import PilotMarkedLowPrincipal
import PilotMarkedSpectrumCost
import OrdinaryMarkedHeadSpectrum

namespace UnifiedSievePilot

open MeasureTheory Finset Real
open scoped BigOperators Classical

noncomputable section

def markedSpectrumWindowValue (band : MarkedSpectrumBand) : ℝ :=
  (band.cardinality : ℝ) * ((band.logarithmTicks : ℝ) / 100000000 +
    band.absoluteTicks * (Real.log 105 / 2 + Real.log (band.lastPrime : ℝ)))

def pilotMarkedBandSpectralCertificate {count : ℕ} (cap : ℕ)
    (bands : Fin count → MarkedBandInput) (spectrum : Fin count → MarkedSpectrumBand) : Prop :=
  ∀ index,
    let band := bands index
    let row := spectrum index
    band.certainGate ≤ band.possibleGate ∧
      row.cardinality = (markedBandCensus cap band.lowerEdge band.upperEdge).1 ∧
      row.absoluteTicks = (markedGateSample cap band.possibleGate band.certainGate).absolute ∧
      row.logarithmTicks = markedGateLogMoment cap band.possibleGate pilotMarkedLogTick ∧
      0 < row.lastPrime ∧
      ∀ mark ∈ markedBandPrimes cap band.lowerEdge band.upperEdge, mark ≤ row.lastPrime

def pilotMarkedColumnSpectrum (number mark : ℕ) : ℝ :=
  let length := log (number : ℝ)
  let tail := (rootPrimes (ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * length)))).toFinset
  let eligible := ordinarySpectrumHead ∪ tail
  let coefficient := ordinaryCRTAvgCoefficient tail .upper length (ordinaryMarkedLevel length mark / length)
  log (mark : ℝ) * ordinaryCRTFourierMoment eligible coefficient (fun _ => 1) +
    ordinaryCRTFourierMoment eligible coefficient (fun modulus => log (modulus : ℝ))

def pilotLowSpectrumCharge (number : ℕ) (marks : Finset ℕ) : ℝ :=
  let length := log (number : ℝ)
  let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * length))
  let common : ℝ := rootPrimeProduct (rootPrimes cap)
  let volume : ℝ := rootVolumeNumerator (rootPrimes cap)
  (3 * (50 / 193 : ℝ) * exp (-(length / 2)) / ((5 / 16 : ℝ) * (volume / common))) *
    ∑ mark ∈ marks, pilotMarkedColumnSpectrum number mark

private theorem lowSpectrum_strict_grid {length : ℝ} (positive : 0 < length) {mark : ℕ}
    (above : exp ((3 / 32 : ℝ) * length) < (mark : ℝ)) :
    (markedLabelScale : ℝ) * (ordinaryMarkedLevel length mark / length) < 3812500000 := by
  have mPos := (exp_pos _).trans above
  have logRatio : (3 / 32 : ℝ) < log (mark : ℝ) / length :=
    (lt_div_iff₀ positive).mpr ((lt_log_iff_exp_lt mPos).mpr above)
  unfold ordinaryMarkedLevel ordinaryUnmarkedLevel
  rw [sub_div, mul_div_cancel_right₀ _ positive.ne']
  norm_num [markedLabelScale]
  linarith

private theorem lowSpectrum_cap_lt {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ)) {mark : ℕ}
    (above : exp ((3 / 32 : ℝ) * length) < (mark : ℝ)) :
    ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * length)) < mark := by
  have floorBound := (ordinaryPilot_primeCutoff left right).1
  unfold ordinaryPilotRootCap
  split_ifs with first
  · exact_mod_cast (show (73 : ℝ) < mark by linarith)
  · exact_mod_cast ((lt_of_not_ge first).trans above)

/-- The grouped primitive-character error prices of all actual low marks are
bounded by the sum of the certified spectral windows. -/
theorem pilotLowSpectrumCharge_upper {number count : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (countPositive : 0 < count) (marks : Finset ℕ)
    (markSupport : ∀ mark ∈ marks, mark.Prime ∧ exp ((3 / 32 : ℝ) * log (number : ℝ)) < (mark : ℝ) ∧
      (mark : ℝ) ≤ exp ((21 / 80 : ℝ) * log (number : ℝ)))
    (bands : Fin count → MarkedBandInput) (spectrum : Fin count → MarkedSpectrumBand)
    (checked : pilotMarkedBandCertificate (length := log (number : ℝ))
      (markedBandPhysicalEdge (4643 / 100) (4667 / 100) count)
      (ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))) bands)
    (spectral : pilotMarkedBandSpectralCertificate
      (ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))) bands spectrum) :
    pilotLowSpectrumCharge number marks ≤
      (75 / 193 : ℝ) / (rootVolumeNumerator
        (rootPrimes (ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ))))) : ℝ) *
        exp (-(log (number : ℝ) / 2)) * ∑ index, markedSpectrumWindowValue (spectrum index) := by
  let length := log (number : ℝ)
  let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * length))
  let edge := markedBandPhysicalEdge (4643 / 100) (4667 / 100) count
  let common : ℝ := rootPrimeProduct (rootPrimes cap)
  let volume : ℝ := rootVolumeNumerator (rootPrimes cap)
  have lengthPositive : 0 < length := by linarith
  have capCases : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
  have integerCommon : 0 < rootPrimeProduct (rootPrimes cap) := by
    rcases capCases with first | second
    · rw [first, pilotRootPrimes73]; decide +kernel
    · rw [second, pilotRootPrimes79]; decide +kernel
  have integerVolume : 0 < rootVolumeNumerator (rootPrimes cap) := by
    rcases capCases with first | second
    · rw [first, pilotRootPrimes73]; decide +kernel
    · rw [second, pilotRootPrimes79]; decide +kernel
  have commonPositive : 0 < common := Nat.cast_pos.mpr integerCommon
  have volumePositive : 0 < volume := Nat.cast_pos.mpr integerVolume
  have windowEnds := markedBandPhysicalEdge_first_last (left := (4643 / 100 : ℝ))
    (right := (4667 / 100 : ℝ)) countPositive
  have cover : ∀ mark ∈ marks, edge 0 < (mark : ℝ) ∧ (mark : ℝ) ≤ edge count := by
    intro mark member
    change markedBandPhysicalEdge _ _ _ 0 < _ ∧ _ ≤ markedBandPhysicalEdge _ _ _ count
    rw [windowEnds.1, windowEnds.2]
    exact ⟨(exp_le_exp.mpr (by linarith)).trans_lt (markSupport mark member).2.1,
      (markSupport mark member).2.2.trans (exp_le_exp.mpr (by linarith))⟩
  have monotone : Monotone edge := markedBandPhysicalEdge_monotone (by norm_num) (by norm_num) _
  let window := fun index : Fin count => marks.filter
    (fun q : ℕ => edge index.val < (q : ℝ) ∧ (q : ℝ) ≤ edge (index.val + 1))
  have bandBound (index : Fin count) :
      (∑ q ∈ window index, pilotMarkedColumnSpectrum number q) ≤
        (5 / 2 : ℝ) / (16 * common) * markedSpectrumWindowValue (spectrum index) := by
    let band := bands index
    let row := spectrum index
    let primes := markedBandPrimes cap band.lowerEdge band.upperEdge
    obtain ⟨floorLow, floorHigh, possiblePositive, certainPositive, _, directed⟩ := checked index
    obtain ⟨order, cardEq, absoluteEq, logEq, lastPositive, bounded⟩ := spectral index
    have contained (q : ℕ) (member : q ∈ window index) : q ∈ primes := by
      obtain ⟨belongs, within⟩ := mem_filter.mp member
      have active := markSupport q belongs
      exact (mem_markedBandPrimes_physical (exp_pos _).le (exp_pos _).le floorLow floorHigh).mpr
        ⟨lowSpectrum_cap_lt left right active.2.1, within.1, within.2, active.1⟩
    have capacity : ((window index).card : ℝ) ≤ (row.cardinality : ℝ) := by
      have inclusion : window index ⊆ primes.toFinset := fun q member => List.mem_toFinset.mpr (contained q member)
      have distinct : primes.Nodup := by
        dsimp [primes, markedBandPrimes]
        exact List.Nodup.filter _ (List.nodup_range' 1 (by decide))
      have cardBound := card_le_card inclusion
      rw [List.toFinset_card_of_nodup distinct] at cardBound
      exact_mod_cast cardBound.trans_eq cardEq.symm
    let amount : ℝ := row.absoluteTicks
    let logarithms : ℝ := row.logarithmTicks
    let last := log (row.lastPrime : ℝ)
    let perMark := (5 / 2 : ℝ) / (16 * common) *
      (logarithms / 100000000 + amount * (log 105 / 2 + last))
    have perMarkNonnegative : 0 ≤ perMark := by
      have lastNonnegative : 0 ≤ last := log_natCast_nonneg _
      have headNonnegative : 0 ≤ log (105 : ℝ) := log_nonneg (by norm_num)
      dsimp [perMark, amount, logarithms]
      positivity
    have perMarkBound (q : ℕ) (member : q ∈ window index) :
        pilotMarkedColumnSpectrum number q ≤ perMark := by
      obtain ⟨belongs, within⟩ := mem_filter.mp member
      obtain ⟨prime, above, _⟩ := markSupport q belongs
      obtain ⟨low, high⟩ := directed q (lowSpectrum_cap_lt left right above) prime within.1 within.2
      let level := ordinaryMarkedLevel length q / length
      have levelPositive : 0 < level := (div_pos (Nat.cast_pos.mpr certainPositive)
        (by norm_num [markedLabelScale])).trans_le low
      have moments := ordinaryPilotLowMarkedSpectrum numberPositive left right levelPositive
        (lowSpectrum_strict_grid lengthPositive above) band.possibleGate band.certainGate
        possiblePositive certainPositive order low high
      dsimp only at moments
      have qLogNonnegative : 0 ≤ log (q : ℝ) := log_natCast_nonneg _
      have qLog : log (q : ℝ) ≤ last :=
        log_le_log (Nat.cast_pos.mpr prime.pos) (by exact_mod_cast bounded q (contained q member))
      unfold pilotMarkedColumnSpectrum
      dsimp only
      refine (add_le_add (mul_le_mul_of_nonneg_left moments.1 qLogNonnegative) moments.2).trans ?_
      change log (q : ℝ) *
        ((5 / 2 : ℝ) * (((markedGateSample cap band.possibleGate band.certainGate).absolute : ℝ) / (16 * common))) +
        (5 / 2 : ℝ) * ((markedGateLogMoment cap band.possibleGate pilotMarkedLogTick : ℝ) /
          (16 * (common * 100000000)) + log 105 / 2 *
          (((markedGateSample cap band.possibleGate band.certainGate).absolute : ℝ) / (16 * common))) ≤ _
      rw [← absoluteEq, ← logEq]
      have massNonnegative : 0 ≤ (5 / 2 : ℝ) * (amount / (16 * common)) := by
        dsimp [amount]
        positivity
      refine (add_le_add (mul_le_mul_of_nonneg_right qLog massNonnegative) le_rfl).trans_eq ?_
      dsimp only [perMark, amount, logarithms]
      field_simp [commonPositive.ne']
      ring
    calc
      _ ≤ ∑ q ∈ window index, perMark := sum_le_sum perMarkBound
      _ = ((window index).card : ℝ) * perMark := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (row.cardinality : ℝ) * perMark := mul_le_mul_of_nonneg_right capacity perMarkNonnegative
      _ = _ := by unfold markedSpectrumWindowValue; dsimp [perMark, row, amount, logarithms, last]; ring
  unfold pilotLowSpectrumCharge
  dsimp only
  rw [markedBand_sum_partition edge monotone marks (pilotMarkedColumnSpectrum number) cover]
  change (3 * (50 / 193 : ℝ) * exp (-(length / 2)) / ((5 / 16 : ℝ) * (volume / common))) *
    (∑ index, ∑ q ∈ window index, pilotMarkedColumnSpectrum number q) ≤ _
  have factorNonnegative : 0 ≤ (3 * (50 / 193 : ℝ) * exp (-(length / 2)) /
    ((5 / 16 : ℝ) * (volume / common))) := by positivity
  calc
    _ ≤ (3 * (50 / 193 : ℝ) * exp (-(length / 2)) / ((5 / 16 : ℝ) * (volume / common))) *
        (∑ index, (5 / 2 : ℝ) / (16 * common) * markedSpectrumWindowValue (spectrum index)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun index _ => bandBound index) factorNonnegative
    _ = _ := by
      rw [← mul_sum]
      change _ = (75 / 193 : ℝ) / volume * exp (-(length / 2)) * _
      field_simp [commonPositive.ne', volumePositive.ne']
      ring

#print axioms pilotLowSpectrumCharge_upper

end

end UnifiedSievePilot
