import SwitchedLongSharpPayment

namespace UnifiedSievePilot

open Real Set Finset MeasureTheory ChenSections.MiddleRevised

noncomputable section

private theorem pilotLong_primeWindow_mem {prime : ℕ} {gate cap : ℝ} :
    prime ∈ pilotLongPrimeWindow gate cap ↔
      prime.Prime ∧ gate < log (prime : ℝ) ∧ log (prime : ℝ) ≤ cap := by
  constructor
  · intro member
    obtain ⟨bounds, primeProperty⟩ := Finset.mem_filter.mp member
    obtain ⟨lower, upper⟩ := Finset.mem_Ioc.mp bounds
    have positive : 0 < (prime : ℝ) := Nat.cast_pos.mpr primeProperty.pos
    exact ⟨primeProperty, (lt_log_iff_exp_lt positive).mpr ((Nat.floor_lt (exp_pos _).le).mp lower),
      (log_le_iff_le_exp positive).mpr ((Nat.le_floor_iff (exp_pos _).le).mp upper)⟩
  · rintro ⟨primeProperty, lower, upper⟩
    have positive : 0 < (prime : ℝ) := Nat.cast_pos.mpr primeProperty.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt (exp_pos _).le).mpr ((lt_log_iff_exp_lt positive).mp lower),
        (Nat.le_floor_iff (exp_pos _).le).mpr ((log_le_iff_le_exp positive).mp upper)⟩, primeProperty⟩

private theorem pilotLong_primePair_vanishes {length center : ℝ} {first second : ℕ}
    (outside : center ≤ log (first : ℝ) + log (second : ℝ)) :
    longQuarticPrimePairWeight length center first second = 0 := by
  unfold longQuarticPrimePairWeight longColumnQuarticWeight
  rw [max_eq_left (show center - log (second : ℝ) - log (first : ℝ) ≤ 0 by linarith only [outside])]
  simp [quarticRadialDensity]

private theorem pilotLong_sharp_truncate {length center lower firstGate secondGate cap : ℝ}
    (firstLower : lower ≤ firstGate) (secondLower : lower ≤ secondGate)
    (capBound : center - lower ≤ cap) :
    pilotLongSharpPrimeColumns length center firstGate cap secondGate cap =
      pilotLongSharpPrimeColumns length center firstGate (center - lower) secondGate (center - lower) := by
  have subset (gate : ℝ) : pilotLongPrimeWindow gate (center - lower) ⊆ pilotLongPrimeWindow gate cap := by
    intro prime member
    obtain ⟨primeProperty, above, below⟩ := pilotLong_primeWindow_mem.mp member
    exact pilotLong_primeWindow_mem.mpr ⟨primeProperty, above, below.trans capBound⟩
  have firstReplace (second : ℕ) (member : second ∈ pilotLongPrimeWindow secondGate cap) :
      (∑ first ∈ pilotLongPrimeWindow firstGate cap, longQuarticPrimePairWeight length center first second) =
        ∑ first ∈ pilotLongPrimeWindow firstGate (center - lower), longQuarticPrimePairWeight length center first second := by
    symm
    apply Finset.sum_subset (subset firstGate)
    intro first firstMember removed
    obtain ⟨primeProperty, firstAbove, _⟩ := pilotLong_primeWindow_mem.mp firstMember
    have firstHigh : center - lower < log (first : ℝ) :=
      lt_of_not_ge fun below => removed (pilotLong_primeWindow_mem.mpr ⟨primeProperty, firstAbove, below⟩)
    have secondAbove := (pilotLong_primeWindow_mem.mp member).2.1
    exact pilotLong_primePair_vanishes (by linarith only [firstHigh, secondAbove, secondLower])
  unfold pilotLongSharpPrimeColumns
  calc
    _ = ∑ second ∈ pilotLongPrimeWindow secondGate cap,
      ∑ first ∈ pilotLongPrimeWindow firstGate (center - lower), longQuarticPrimePairWeight length center first second :=
      Finset.sum_congr rfl firstReplace
    _ = _ := by
      symm
      apply Finset.sum_subset (subset secondGate)
      intro second member removed
      obtain ⟨primeProperty, secondAbove, _⟩ := pilotLong_primeWindow_mem.mp member
      have secondHigh : center - lower < log (second : ℝ) :=
        lt_of_not_ge fun below => removed (pilotLong_primeWindow_mem.mpr ⟨primeProperty, secondAbove, below⟩)
      apply Finset.sum_eq_zero
      intro first firstMember
      have firstAbove := (pilotLong_primeWindow_mem.mp firstMember).2.1
      exact pilotLong_primePair_vanishes (by linarith only [secondHigh, firstAbove, firstLower])

private theorem pilotLong_continuous_eq_zero_of_unsupported
    {length center firstGate secondGate cap : ℝ}
    (firstPositive : 0 < firstGate) (secondPositive : 0 < secondGate)
    (firstOrder : firstGate ≤ cap) (secondOrder : secondGate ≤ cap)
    (unsupported : center ≤ firstGate + secondGate) :
    switchedLongContinuousColumns length center firstGate cap secondGate cap = 0 := by
  rw [switchedLongContinuousColumns_eq_radialIntegral firstPositive secondPositive firstOrder secondOrder
    (by linarith only [unsupported, secondOrder])
    (by linarith only [unsupported, firstOrder])]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun v positive => by
    have below : ¬ firstGate + secondGate < center - v := by
      have vPositive : 0 < v := positive
      linarith only [unsupported, vPositive]
    simp [switchedLongGateDensity, below])]
  simp

/-- Above the physical support, both sharp columns vanish. Below it, any
common cap covering the active region gives the same sharp and continuous columns. -/
theorem switchedPilot_sharpLongColumns_supported_le {firstError secondError : ℝ}
    (primeDiscrepancy : SwitchedLongPrimeWindowBounds firstError secondError)
    {length short firstGate secondGate cap : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32) * 46.43 ≤ short)
    (firstLower : (31 / 96) * length ≤ firstGate) (secondLower : (31 / 96) * length ≤ secondGate)
    (firstOrder : firstGate ≤ cap) (secondOrder : secondGate ≤ cap)
    (commonCover : length - short - (31 / 96) * length ≤ cap) :
    let step := pilotLongTwoGateStep ((31 / 96) * length) ((65 / 192) * length) firstError secondError
    pilotLongSharpPrimeColumns length (length - short) firstGate cap secondGate cap ≤
      switchedLongContinuousColumns length (length - short) firstGate cap secondGate cap +
      (4 / 27) * ((step firstGate + step secondGate) * switchedLongCompanion short +
        step firstGate * step secondGate) := by
  dsimp only
  let effective := length - short - (31 / 96) * length
  let step := pilotLongTwoGateStep ((31 / 96) * length) ((65 / 192) * length) firstError secondError
  have firstPos : 0 < firstGate := by linarith only [lengthLower, firstLower]
  have secondPos : 0 < secondGate := by linarith only [lengthLower, secondLower]
  have coversFirst : length - short ≤ cap + firstGate := by linarith only [commonCover, firstLower]
  have coversSecond : length - short ≤ cap + secondGate := by linarith only [commonCover, secondLower]
  rw [pilotLong_sharp_truncate firstLower secondLower commonCover]
  by_cases supported : firstGate ≤ effective ∧ secondGate ≤ effective
  · have shortFirst : length - short ≤ effective + firstGate := by dsimp [effective]; linarith only [firstLower]
    have shortSecond : length - short ≤ effective + secondGate := by dsimp [effective]; linarith only [secondLower]
    rw [switchedLongContinuousColumns_eq_radialIntegral firstPos secondPos firstOrder secondOrder coversFirst coversSecond,
      ← switchedLongContinuousColumns_eq_radialIntegral firstPos secondPos supported.1 supported.2 shortFirst shortSecond]
    exact switchedPilot_sharpLongColumns_le primeDiscrepancy lengthLower lengthUpper shortLower
      firstLower secondLower supported.1 supported.2
  · have outside : length - short ≤ firstGate + secondGate := by
      rcases not_and_or.mp supported with firstOutside | secondOutside
      · have high := le_of_lt (lt_of_not_ge firstOutside)
        dsimp [effective] at high
        linarith only [high, secondLower]
      · have high := le_of_lt (lt_of_not_ge secondOutside)
        dsimp [effective] at high
        linarith only [high, firstLower]
    have zeroSum : pilotLongSharpPrimeColumns length (length - short)
        firstGate effective secondGate effective = 0 := by
      unfold pilotLongSharpPrimeColumns
      apply Finset.sum_eq_zero
      intro second member
      apply Finset.sum_eq_zero
      intro first firstMember
      have firstAbove := (pilotLong_primeWindow_mem.mp firstMember).2.1
      have secondAbove := (pilotLong_primeWindow_mem.mp member).2.1
      exact pilotLong_primePair_vanishes (by linarith only [outside, firstAbove, secondAbove])
    rw [zeroSum, pilotLong_continuous_eq_zero_of_unsupported firstPos secondPos firstOrder secondOrder outside, zero_add]
    have stepNonnegative (z : ℝ) : 0 ≤ step z := by
      unfold step pilotLongTwoGateStep
      split
      · exact primeDiscrepancy.first_nonneg
      · exact primeDiscrepancy.second_nonneg
    have firstNonnegative := stepNonnegative firstGate
    have secondNonnegative := stepNonnegative secondGate
    have companion := switchedLongCompanion_nonnegative short
    positivity

#print axioms switchedPilot_sharpLongColumns_supported_le

end

end UnifiedSievePilot
