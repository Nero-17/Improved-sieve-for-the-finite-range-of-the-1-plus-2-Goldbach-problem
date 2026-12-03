import PilotPoissonPhysicalShort
import PilotPoissonWindowTriple
import SwitchedBitmapPilot

namespace UnifiedSievePilot

open Finset Real
open ChenSections.PrimitiveCharacters ChenSections.SectionFour.QuadraticMellin

noncomputable section

def pilotPoissonShortPoints (length : ℝ) (upperBand : Bool) : Finset ℕ :=
  if upperBand then switchedShortWindow (77 / 288) (17 / 48) length
    else switchedShortWindow (3 / 32) (77 / 288) length

def pilotPoissonShortHarmonicCap (upperBand : Bool) : ℝ :=
  if upperBand then 0.2831673914306 else 1.0499685558494

def pilotPoissonShortPairCap (length : ℝ) (upperBand : Bool) : ℝ :=
  if upperBand then exp ((17 / 48) * length) * (0.413 * 0.2831673914306)
    else exp ((77 / 288) * length) * (0.230 * 1.0499685558494)

private theorem pilotShortPoints_support {length : ℝ} (positive : 0 < length) (upperBand : Bool)
    {p : ℕ} (member : p ∈ pilotPoissonShortPoints length upperBand) :
    p.Prime ∧ exp ((3 / 32 : ℝ) * length) < (p : ℝ) ∧
      (if upperBand then (77 / 288 : ℝ) * length < log (p : ℝ)
       else log (p : ℝ) ≤ (77 / 288 : ℝ) * length) := by
  cases upperBand
  · obtain ⟨interval, prime⟩ := Finset.mem_filter.mp member
    obtain ⟨above, below⟩ := Finset.mem_Ioc.mp interval
    have aboveReal := (Nat.floor_lt (exp_pos _).le).1 above
    have belowReal := (Nat.le_floor_iff (exp_pos _).le).1 below
    exact ⟨prime, aboveReal, (Real.log_le_iff_le_exp (Nat.cast_pos.mpr prime.pos)).2 belowReal⟩
  · obtain ⟨interval, prime⟩ := Finset.mem_filter.mp member
    obtain ⟨above, _⟩ := Finset.mem_Ioc.mp interval
    have aboveReal := (Nat.floor_lt (exp_pos _).le).1 above
    have growth : exp ((3 / 32 : ℝ) * length) ≤ exp ((77 / 288 : ℝ) * length) :=
      Real.exp_le_exp.mpr (by linarith)
    exact ⟨prime, growth.trans_lt aboveReal,
      (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr prime.pos)).2 aboveReal⟩

/-- The concrete short-prime bitmap and the real long columns bound the
physical nonprincipal Mellin triple for either band of the pilot. -/
theorem pilotPoissonSample_chernoff_le [ChenSections.GeneralizedRiemannHypothesis] {f N : ℕ}
    [NeZero f] (conductor : 1 < f) (squarefree : Squarefree f) (odd : Odd f) (NPositive : 0 < N)
    {length k : ℝ} (upperBand : Bool) (principal : Finset ℕ)
    (left : 46.43 ≤ length) (right : length ≤ 46.67)
    (cutoff : length ≤ log (N : ℝ)) (kPos : 0 < k) (kSmall : 3 * k < 1) :
    let window := pilotPoissonWindow length upperBand (by linarith)
    let longPoints := (range N).filter Nat.Prime
    let shortPoints := pilotPoissonShortPoints length upperBand
    (∑ χ ∈ primitiveFamily f, ‖characterTriple χ N length shortPoints longPoints longPoints
      (pilotPoissonPhysicalShortWeight N length upperBand principal) window.ramp window.ramp‖) /
        (f.totient : ℝ) ≤
      sqrt (N : ℝ) * (((1 + 4 / sqrt 3) / 13) * ChenSections.SharedWindows.density f *
        sqrt ((pilotPoissonShortHarmonicCap upperBand + pilotPoissonShortPairCap length upperBand *
          ∏ p ∈ f.primeFactors, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) *
          switchedSpectralFourth k (log f) (pilotPoissonSlopeCap upperBand)
            (pilotPoissonInterceptCap upperBand) (pilotPoissonMassCap upperBand)
            (pilotPoissonChargeCap upperBand))) := by
  let shortPoints := pilotPoissonShortPoints length upperBand
  have positive : 0 < length := by linarith
  have support (p : ℕ) (member : p ∈ shortPoints) :=
    pilotShortPoints_support positive upperBand member
  have harmonic : (∑ p ∈ shortPoints, 1 / (p : ℝ)) ≤ pilotPoissonShortHarmonicCap upperBand := by
    have caps := switchedBitmapPilot_harmonic left right
    cases upperBand
    · exact caps.1
    · exact caps.2
  have spacing (m : ℕ) (mOdd : Odd m) :
      ChenSections.SharedWindows.offDiagonal shortPoints ∅ m (fun p => 1 / sqrt (p : ℝ)) ≤
        pilotPoissonShortPairCap length upperBand / m := by
    have mPos : (0 : ℝ) < m := by
      obtain ⟨t, identity⟩ := mOdd
      exact_mod_cast (show 0 < m by omega)
    apply (le_div_iff₀ mPos).2
    rw [mul_comm]
    have equality :
        ChenSections.SharedWindows.offDiagonal shortPoints ∅ m (fun p => 1 / sqrt (p : ℝ)) =
          switchedShortPairSum shortPoints m := by
      simp [ChenSections.SharedWindows.offDiagonal, ChenSections.SharedWindows.onCongruence,
        switchedShortPairSum]
    rw [equality]
    cases upperBand
    · exact (switchedBitmapPilot_spacing left right mOdd).1
    · exact switchedBitmapPilot_spacingSecondTight left right mOdd
  refine pilotPoissonWindow_chernoffTriple_le conductor squarefree odd NPositive upperBand left
    cutoff kPos kSmall shortPoints (pilotPoissonPhysicalShortWeight N length upperBand principal)
    (fun p member => (support p member).1.pos) ?_ harmonic spacing
  intro p member
  obtain ⟨nonneg, bound⟩ := pilotPoissonPhysicalShortWeight_bounds (N := N) upperBand principal
    left right (support p member).1 (support p member).2.1 (support p member).2.2
  rwa [abs_of_nonneg nonneg]

#print axioms pilotPoissonSample_chernoff_le

end

end UnifiedSievePilot
