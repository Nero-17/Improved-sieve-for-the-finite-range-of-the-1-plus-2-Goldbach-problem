import SprintTailSwitchedLogMeasure
import ChenSections.MiddleRevisedCentralFrequencyWeighted
import ChenSections.MiddleRevisedCentralFrequencyShortEnergy

namespace ChenSections.MiddleRevised

open Real Set Finset MeasureTheory SectionFour Section4Spectrum intervalIntegral UnifiedSievePilot

noncomputable section

/-- The short diagonal lies in a half-open prime window because its left endpoint has zero weight. -/
theorem sprintTailSwitched_shortDiagonal_le_primeMass {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (r : ℕ) :
    (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤
        reciprocalPrimeMass (exp (3 / 32 * log (N : ℝ) - 1 / 80))
          (exp ((1 - 2 * (31 / 96)) * log (N : ℝ))) := by
  classical
  let points := commonFrequencyShortEnergyPrimes N r
  let lower := 3 / 32 * log (N : ℝ) - 1 / 80
  let upper := (1 - 2 * (31 / 96)) * log (N : ℝ)
  let inside := points.filter (fun p : ℕ => lower < log (p : ℝ))
  let w := commonFrequencyShortWindow lengthLower
  have support (p : ℕ) (member : p ∈ points) : p.Prime ∧ lower ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ upper := by
    obtain ⟨shortMember, above⟩ := Finset.mem_filter.mp member
    obtain ⟨ambient, _, below⟩ := Finset.mem_filter.mp shortMember
    exact ⟨(Finset.mem_filter.mp ambient).2, above, below⟩
  have trim : (∑ p ∈ points, (w.ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) =
      ∑ p ∈ inside, (w.ramp (log (p : ℝ))) ^ 2 / (p : ℝ) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p member outside
    have below : log (p : ℝ) ≤ lower := le_of_not_gt (fun h => outside (mem_filter.mpr ⟨member, h⟩))
    have zero : w.ramp (log (p : ℝ)) = 0 := w.left_zero below
    simp only [zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  have inclusion : inside ⊆ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime := by
    intro p member
    obtain ⟨inPoints, above⟩ := mem_filter.mp member
    obtain ⟨prime, _, below⟩ := support p inPoints
    have pPos : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr ((lt_log_iff_exp_lt pPos).mp above),
      Nat.le_floor ((log_le_iff_le_exp pPos).mp below)⟩, prime⟩
  change (∑ p ∈ points, (w.ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ _
  rw [trim]
  calc
    _ ≤ ∑ p ∈ inside, 1 / (p : ℝ) := by
      apply sum_le_sum
      intro p _
      have square : w.ramp (log (p : ℝ)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) 2
      exact div_le_div_of_nonneg_right (by simpa only [one_pow] using square) (Nat.cast_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg inclusion (fun _ _ _ => by positivity)

private def commonFrequencyRiseSquare (left width x : ℝ) : ℝ := (max 0 (min 1 ((x - left) / width))) ^ 2

private theorem commonFrequency_riseSquare_continuous (left width : ℝ) :
    Continuous (commonFrequencyRiseSquare left width) := by unfold commonFrequencyRiseSquare; fun_prop

private theorem commonFrequency_riseSquare_bounds (left width x : ℝ) :
    0 ≤ commonFrequencyRiseSquare left width x ∧ commonFrequencyRiseSquare left width x ≤ 1 := by
  unfold commonFrequencyRiseSquare
  have upper : max 0 (min 1 ((x - left) / width)) ≤ (1 : ℝ) := max_le zero_le_one (min_le_left _ _)
  exact ⟨sq_nonneg _, by simpa only [one_pow] using pow_le_pow_left₀ (le_max_left _ _) upper 2⟩

private theorem commonFrequency_riseSquare_mono (left : ℝ) {width : ℝ} (widthPos : 0 < width) :
    Monotone (commonFrequencyRiseSquare left width) := by
  intro x y ordered
  unfold commonFrequencyRiseSquare
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left _ (min_le_min_left _
    (div_le_div_of_nonneg_right (sub_le_sub_right ordered _) widthPos.le))) 2

private theorem commonFrequency_riseSquare_on_ramp {left width x : ℝ} (widthPos : 0 < width)
    (lower : left ≤ x) (upper : x ≤ left + width) : commonFrequencyRiseSquare left width x = ((x - left) / width) ^ 2 := by
  unfold commonFrequencyRiseSquare
  rw [min_eq_right ((div_le_one widthPos).mpr (by linarith)), max_eq_right (div_nonneg (sub_nonneg.mpr lower) widthPos.le)]

private theorem commonFrequency_riseSquare_loss_integral {left width : ℝ} (widthPos : 0 < width) :
    (∫ x in left..(left + width), 1 - ((x - left) / width) ^ 2) = 2 * width / 3 := by
  let primitive (x : ℝ) := x - (x - left) ^ 3 / (3 * width ^ 2)
  have derivative (x : ℝ) : HasDerivAt primitive (1 - ((x - left) / width) ^ 2) x := by
    have algebra := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).sub_const left).pow 3 |>.div_const (3 * width ^ 2))
    convert algebra using 1
    dsimp
    field_simp [widthPos.ne']
  have continuous : Continuous (fun x : ℝ => 1 - ((x - left) / width) ^ 2) := by fun_prop
  calc
    _ = primitive (left + width) - primitive left := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => derivative x) (continuous.intervalIntegrable _ _)
    _ = _ := by dsimp [primitive]; field_simp [widthPos.ne']; ring

private theorem commonFrequency_riseSquare_integral_le {left width upper : ℝ} (leftPos : 0 < left)
    (widthPos : 0 < width) (afterRamp : left + width ≤ upper) :
    (∫ x in left..upper, commonFrequencyRiseSquare left width x / x) ≤
      log (upper / left) - 2 * width / (3 * (left + width)) := by
  have leftRamp : left ≤ left + width := by linarith
  have ordered := leftRamp.trans afterRamp
  let loss (x : ℝ) := (1 - commonFrequencyRiseSquare left width x) / x
  have integrable (x y : ℝ) (leftBound : left ≤ x) (ordered : x ≤ y) :
      IntervalIntegrable loss volume x y := by
    have continuous : ContinuousOn loss (Icc x y) := by
      unfold loss
      exact (continuousOn_const.sub (commonFrequency_riseSquare_continuous left width).continuousOn).div continuousOn_id
        (fun z member => (leftPos.trans_le (leftBound.trans member.1)).ne')
    exact continuous.intervalIntegrable_of_Icc ordered
  have inverse : IntervalIntegrable (fun x : ℝ => x⁻¹) volume left upper :=
    ((continuousOn_id : ContinuousOn (fun x : ℝ => x) (Icc left upper)).inv₀
      (fun _ member => (leftPos.trans_le (Set.mem_Icc.mp member).1).ne')).intervalIntegrable_of_Icc ordered
  have lossNonneg (x : ℝ) (member : x ∈ Icc (left + width) upper) : 0 ≤ loss x :=
    div_nonneg (sub_nonneg.mpr (commonFrequency_riseSquare_bounds left width x).2) (leftPos.trans_le (leftRamp.trans member.1)).le
  have lossFull : (∫ x in left..(left + width), loss x) ≤ ∫ x in left..upper, loss x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (integrable left _ le_rfl leftRamp)
      (integrable (left + width) _ leftRamp afterRamp)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg afterRamp lossNonneg)
  have polynomialContinuous : Continuous (fun x : ℝ => (1 - ((x - left) / width) ^ 2) / (left + width)) := by fun_prop
  have lossLower := intervalIntegral.integral_mono_on leftRamp (polynomialContinuous.intervalIntegrable _ _)
    (integrable left _ le_rfl leftRamp) (fun x member => by
      unfold loss
      rw [commonFrequency_riseSquare_on_ramp widthPos member.1 member.2]
      have nonnegative := (commonFrequency_riseSquare_bounds left width x).2
      rw [commonFrequency_riseSquare_on_ramp widthPos member.1 member.2] at nonnegative
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr nonnegative) (leftPos.trans_le member.1) member.2)
  rw [intervalIntegral.integral_div, commonFrequency_riseSquare_loss_integral widthPos] at lossLower
  have avoidsZero : (0 : ℝ) ∉ uIcc left upper := by rw [uIcc_of_le ordered]; exact fun h => leftPos.not_ge h.1
  have decomposition : (∫ x in left..upper, commonFrequencyRiseSquare left width x / x) =
      log (upper / left) - ∫ x in left..upper, loss x := by
    rw [← integral_inv avoidsZero, ← intervalIntegral.integral_sub inverse (integrable left _ le_rfl ordered)]
    apply intervalIntegral.integral_congr
    intro x member
    rw [uIcc_of_le ordered] at member
    have xPos := leftPos.trans_le member.1
    unfold loss
    field_simp [xPos.ne']
    ring
  rw [decomposition]
  have normalized : 2 * width / 3 / (left + width) = 2 * width / (3 * (left + width)) := by rw [div_div]
  linarith only [lossLower.trans lossFull, normalized]

private theorem commonFrequency_longMass_to_rise {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    let left := (31 / 96) * length
    let upper := (29 / 64) * length + 1 / 160 + 1 / 5
    (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc ⌊exp left⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
        commonFrequencyRiseSquare left (length / 64) (log (p : ℝ)) / (p : ℝ) := by
  classical
  intro length left upper
  let points := commonFrequencyLongDifferencePrimes N
  let inside := points.filter (fun p : ℕ => log (p : ℝ) ≤ upper)
  let H := commonFrequencyLongWindow lengthLower
  let K := commonFrequencyUpperWindow lengthLower
  let width := length / 64
  have KFirst : K.first = upper := by unfold K upper length commonFrequencyUpperWindow; ring
  have leftEq : H.left = left := rfl
  have widthEq : H.first - H.left = width := by unfold H width length commonFrequencyLongWindow; ring
  have equal : (∑ p ∈ points, (H.ramp (log (p : ℝ)) - K.ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) =
      ∑ p ∈ inside, (H.ramp (log (p : ℝ)) - K.ramp (log (p : ℝ))) ^ 2 / (p : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p member outside
    have above : upper < log (p : ℝ) := lt_of_not_ge (fun h => outside (Finset.mem_filter.mpr ⟨member, h⟩))
    have zero : H.ramp (log (p : ℝ)) - K.ramp (log (p : ℝ)) = 0 :=
      commonFrequency_longDifference_zero_after lengthLower (by change K.first ≤ _; rw [KFirst]; exact above.le)
    simp only [zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  have inclusion : inside ⊆ (Finset.Ioc ⌊exp left⌋₊ ⌊exp upper⌋₊).filter Nat.Prime := by
    intro p member
    obtain ⟨inPoints, upperBound⟩ := Finset.mem_filter.mp member
    obtain ⟨ambient, lowerBound, _⟩ := Finset.mem_filter.mp inPoints
    have prime := (Finset.mem_filter.mp ambient).2
    have pPos : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr lowerBound,
      Nat.le_floor ((log_le_iff_le_exp pPos).mp upperBound)⟩, prime⟩
  change (∑ p ∈ points, (H.ramp (log (p : ℝ)) - K.ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ _
  rw [equal]
  calc
    _ ≤ ∑ p ∈ inside, commonFrequencyRiseSquare left width (log (p : ℝ)) / (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      have HLe : H.ramp (log (p : ℝ)) ≤ max 0 (min 1 ((log (p : ℝ) - left) / width)) := by
        unfold Window.ramp
        rw [widthEq, leftEq]
        exact max_le_max_left _ (min_le_min_left _ (min_le_left _ _))
      have differenceNonneg : 0 ≤ H.ramp (log (p : ℝ)) - K.ramp (log (p : ℝ)) :=
        sub_nonneg.mpr (commonFrequency_upperRamp_le_longRamp lengthLower _)
      have differenceLe := (sub_le_self (H.ramp (log (p : ℝ))) (show 0 ≤ K.ramp (log (p : ℝ)) from le_max_left _ _)).trans HLe
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ differenceNonneg differenceLe 2) (Nat.cast_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg inclusion (fun p _ _ =>
      div_nonneg (commonFrequency_riseSquare_bounds left width (log (p : ℝ))).1 (Nat.cast_nonneg _))


/-- The actual high-frequency short diagonal at tail lengths. -/
theorem sprintTailSwitched_shortDiagonal_tail [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (r : ℕ) :
    let lower := (by norm_num : (90 : ℝ) ≤ 280).trans tail
    (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow lower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 1.33217 := by
  intro lower
  apply (sprintTailSwitched_shortDiagonal_le_primeMass lower r).trans
  have coefficient : (1 - 2 * (31 / 96 : ℝ)) = 17 / 48 := by norm_num
  rw [coefficient]
  exact sprintTailSwitched_shortReciprocal_le tail

/-- The actual high-frequency long diagonal retains the same rising-ramp
saving at the current tail cutoff. -/
theorem sprintTailSwitched_longDiagonal_tail [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) :
    let lower := (by norm_num : (90 : ℝ) ≤ 280).trans tail
    (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow lower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 0.31234 := by
  intro lower
  let length := log (N : ℝ)
  let left := (31 / 96) * length
  let upper := (29 / 64) * length + 1 / 160 + 1 / 5
  let width := length / 64
  have lengthPos : 0 < length := by unfold length; linarith only [tail]
  have leftLarge : 26 ≤ left := by unfold left length; linarith only [tail]
  have leftPos : 0 < left := (by norm_num : (0 : ℝ) < 26).trans_le leftLarge
  have widthPos : 0 < width := by unfold width; positivity
  have afterRamp : left + width ≤ upper := by unfold left width upper; linarith only [lengthPos]
  have leftUpper : left ≤ upper := (by linarith only [widthPos] : left ≤ left + width).trans afterRamp
  have mass := sprintTailSwitched_logColumn_le_integral leftLarge leftUpper
    (commonFrequency_riseSquare_continuous left width)
    (fun x _ => (commonFrequency_riseSquare_bounds left width x).1)
    (fun x _ => (commonFrequency_riseSquare_bounds left width x).2)
    (fun height _ => by
      change OrdConnected (((commonFrequencyRiseSquare left width) ⁻¹' Set.Ici height) ∩ Set.Icc left upper)
      exact ((inferInstance : OrdConnected (Set.Ici height)).preimage_mono (commonFrequency_riseSquare_mono left widthPos)).inter
        inferInstance)
  have integral := commonFrequency_riseSquare_integral_le leftPos widthPos afterRamp
  have rampLoss : 2 * width / (3 * (left + width)) = 2 / 65 := by
    unfold left width
    field_simp [lengthPos.ne']
    ring
  have ratio : upper / left ≤ 1.407 := (div_le_iff₀ leftPos).mpr (by
    unfold upper left length
    linarith only [tail])
  have expLower := (ordinaryRationalExp_sound (argument := (0.342 : ℚ)) (scale := 1) (terms := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at expLower
  have logCap : log (1.407 : ℝ) ≤ 0.342 := (log_le_iff_le_exp (by norm_num)).mpr (by linarith only [expLower])
  have ratioLog := (log_le_log (div_pos (leftPos.trans_le leftUpper) leftPos) ratio).trans logCap
  refine (commonFrequency_longMass_to_rise lower).trans ?_
  rw [rampLoss] at integral
  linarith only [mass, integral, ratioLog]

#print axioms sprintTailSwitched_shortDiagonal_tail
#print axioms sprintTailSwitched_longDiagonal_tail

end

end ChenSections.MiddleRevised
