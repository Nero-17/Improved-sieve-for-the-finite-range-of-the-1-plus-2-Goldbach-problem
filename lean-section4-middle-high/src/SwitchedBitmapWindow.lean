import SwitchedSpacingRow
import SwitchedBitmapWeights
import SwitchedBitmapGeometry

namespace UnifiedSievePilot

open Finset Real

/-- The bitmap window uses exactly the two logarithmic cuts for a prime. -/
theorem switchedShortWindow_log_mem {p : ℕ} {startRate endRate length : ℝ} :
    p ∈ switchedShortWindow startRate endRate length ↔
      p.Prime ∧ startRate * length < log (p : ℝ) ∧ log (p : ℝ) ≤ endRate * length := by
  simp only [switchedShortWindow, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt (exp_pos _).le,
    Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨⟨lower, upper⟩, prime⟩
    have pos : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
    exact ⟨prime, (Real.lt_log_iff_exp_lt pos).mpr lower, (Real.log_le_iff_le_exp pos).mpr upper⟩
  · rintro ⟨prime, lower, upper⟩
    have pos : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
    exact ⟨⟨(Real.lt_log_iff_exp_lt pos).mp lower, (Real.log_le_iff_le_exp pos).mp upper⟩, prime⟩

private theorem switchedBitmap_window_support {start upper : ℕ} {startRate endRate length : ℝ}
    (startBound : (start : ℝ) ≤ exp (startRate * length)) (upperBound : exp (endRate * length) ≤ upper)
    (startLarge : 2 ≤ start) (p : ℕ) (member : p ∈ switchedShortWindow startRate endRate length) :
    p.Prime ∧ Odd p ∧ start < p ∧ p ≤ upper := by
  obtain ⟨interval, prime⟩ := Finset.mem_filter.mp member
  obtain ⟨after, before⟩ := Finset.mem_Ioc.mp interval
  have startFloor : start ≤ ⌊exp (startRate * length)⌋₊ :=
    (Nat.le_floor_iff (exp_pos _).le).mpr startBound
  have upperFloor : ⌊exp (endRate * length)⌋₊ ≤ upper := by
    have floored := Nat.floor_mono upperBound
    simpa using floored
  have afterStart := startFloor.trans_lt after
  exact ⟨prime, prime.odd_of_ne_two (startLarge.trans_lt afterStart).ne', afterStart, before.trans upperFloor⟩

/-- Check a single interval which covers all physical short prime windows in
the length cell. The explicit lower upper-cutoff scalar normalizes the price. -/
theorem switchedBitmap_window_spacing {start upper ticks conductor : ℕ} {startRate endRate length cap lowerUpper : ℝ}
    (startBound : (start : ℝ) ≤ exp (startRate * length)) (upperBound : exp (endRate * length) ≤ upper)
    (startLarge : 2 ≤ start) (upperLower : lowerUpper ≤ exp (endRate * length)) (capNonnegative : 0 ≤ cap)
    (certificate : ordinaryPrimeIntervalTicks (switchedBitmapSpacingTicks upper) start upper = ticks)
    (numericalCheck : (2 : ℝ) * ticks / switchedBitmapRootScale ≤ lowerUpper * cap)
    (conductorOdd : Odd conductor) :
    (conductor : ℝ) * switchedShortPairSum (switchedShortWindow startRate endRate length) conductor ≤
      exp (endRate * length) * cap := by
  have support := switchedBitmap_window_support startBound upperBound startLarge
  exact (switchedBitmap_spacing_le conductorOdd support certificate).trans
    (numericalCheck.trans (mul_le_mul_of_nonneg_right upperLower capNonnegative))

/-- Harmonic mass on a covered physical window, proved from the same bits. -/
theorem switchedBitmap_window_harmonic {start upper ticks : ℕ} {startRate endRate length cap : ℝ}
    (startBound : (start : ℝ) ≤ exp (startRate * length)) (upperBound : exp (endRate * length) ≤ upper)
    (startLarge : 2 ≤ start)
    (certificate : ordinaryPrimeIntervalTicks ordinaryReciprocalTicks start upper = ticks)
    (numericalCheck : (ticks : ℝ) / markedReciprocalScale ≤ cap) :
    (∑ p ∈ switchedShortWindow startRate endRate length, (1 : ℝ) / p) ≤ cap := by
  have support := switchedBitmap_window_support startBound upperBound startLarge
  exact (switchedBitmap_harmonic_le (fun p member => by
    obtain ⟨prime, _, above, below⟩ := support p member
    exact ⟨prime, above, below⟩) certificate).trans numericalCheck

#print axioms switchedBitmap_window_spacing
#print axioms switchedBitmap_window_harmonic
#print axioms switchedShortWindow_log_mem

end UnifiedSievePilot
