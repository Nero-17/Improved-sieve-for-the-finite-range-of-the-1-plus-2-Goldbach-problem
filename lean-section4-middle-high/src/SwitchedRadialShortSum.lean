import SwitchedRadialStaircase
import SwitchedRadialAbelAtoms
import SwitchedRadialCutoff

namespace UnifiedSievePilot

open Finset Real
open scoped NNReal Classical

noncomputable section

def switchedRadialShortStart : ℝ := (3 / 32) * 46.43

def switchedRadialShortEnd : ℝ := (17 / 48) * 46.67

theorem switchedRadial_shortEnd_exp_lt_finiteTail : exp switchedRadialShortEnd < 15100000 := by
  have directed := switchedRadialLogTicks_sound (numerator := 15100000) (denominator := 1) (by decide) (by decide)
  have checked : 16529 * switchedRadialTick ≤ 1000 * switchedRadialLogTicks 15100000 1 := by decide +kernel
  have castChecked : (16529 : ℝ) * switchedRadialTick ≤ 1000 * (switchedRadialLogTicks 15100000 1 : ℝ) :=
    by exact_mod_cast checked
  have tickPositive : (0 : ℝ) < switchedRadialTick := by norm_num [switchedRadialTick]
  have floorBound : (16.529 : ℝ) ≤ (switchedRadialLogTicks 15100000 1 : ℝ) / switchedRadialTick := by
    apply (le_div_iff₀ tickPositive).mpr
    linarith only [castChecked]
  have logarithmic : switchedRadialShortEnd < log (15100000 : ℝ) := by
    norm_num [switchedRadialShortEnd] at directed ⊢
    linarith only [directed, floorBound]
  exact (lt_log_iff_exp_lt (by norm_num)).mp logarithmic

def switchedRadialShortIndices : Finset ℕ :=
  (range (⌊exp switchedRadialShortEnd⌋₊ + 1)).filter (fun n => n.Prime ∧ 73 < n)

private def switchedRadialAtomWeight (p : ℕ) : ℝ≥0 := 1 / (p : ℝ≥0)

private def switchedRadialRefundWeight (p : ℕ) : ℝ≥0 :=
  (switchedRadialRefundTicks p : ℝ≥0) / switchedRadialTick

private theorem switchedRadialShortStart_small : switchedRadialShortStart < 5 := by
  norm_num [switchedRadialShortStart]

private theorem switchedRadialStart_logLower : (1.47 : ℝ) ≤ log switchedRadialShortStart := by
  have directed := switchedRadialLogTicks_sound (numerator := 13929) (denominator := 3200)
    (by decide) (by decide)
  have check : 147 * switchedRadialTick ≤ 100 * switchedRadialLogTicks 13929 3200 := by decide +kernel
  have checkReal : (147 : ℝ) * switchedRadialTick ≤ 100 * (switchedRadialLogTicks 13929 3200 : ℝ) := by
    exact_mod_cast check
  have positive : (0 : ℝ) < switchedRadialTick := by norm_num [switchedRadialTick]
  have exactLower : (1.47 : ℝ) ≤ (switchedRadialLogTicks 13929 3200 : ℝ) / switchedRadialTick := by
    apply (le_div_iff₀ positive).mpr
    norm_num at checkReal ⊢
    linarith
  have result := exactLower.trans directed
  norm_num [switchedRadialShortStart] at result ⊢
  exact result

def switchedRadialStartAtom : ℝ≥0 :=
  ⟨0.2964238013 - switchedRadialShortPrimePrefix 73 + log switchedRadialShortStart, by
    have initial := switchedRadialPrefix_73_tight.2
    norm_num at initial ⊢
    have logLower := switchedRadialStart_logLower
    norm_num at logLower
    linarith only [initial, logLower]⟩

theorem switchedRadialStartAtom_upper : (switchedRadialStartAtom : ℝ) ≤ 0.010681 := by
  have two := (ordinaryRationalLogStep_sound (numerator := 2) (denominator := 1)
    (by decide) (by decide) 12).2
  have tail := (ordinaryRationalLogStep_sound (numerator := 13929) (denominator := 12800)
    (by decide) (by decide) 12).2
  have checked : 2 * (ordinaryRationalLogStep 2 1 12).2 +
      (ordinaryRationalLogStep 13929 12800 12).2 ≤ (1.47082274 : ℚ) := by decide +kernel
  have directed := (Rat.cast_le (K := ℝ)).mpr checked
  push_cast at directed
  norm_num at two tail directed
  have formula : log switchedRadialShortStart = 2 * log 2 + log (13929 / 12800 : ℝ) := by
    have same : switchedRadialShortStart = (2 : ℝ) ^ 2 * (13929 / 12800) := by
      norm_num [switchedRadialShortStart]
    rw [same, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  change 0.2964238013 - switchedRadialShortPrimePrefix 73 + log switchedRadialShortStart ≤ 0.010681
  rw [formula]
  linarith only [two, tail, directed, switchedRadialPrefix_73_tight.1]

private theorem switchedRadial_shortMass_le_fromPrefix
    {t : ℝ} (above : switchedRadialShortStart ≤ t)
    (tail : 4617 ≤ exp t → switchedRadialShortPrimePrefix ⌊exp t⌋₊ - log (log (exp t)) ≤
      (switchedRadialFiniteTailHeight (exp t) : ℝ) / switchedRadialTick) :
    switchedRadialShortPrimePrefix ⌊exp t⌋₊ - switchedRadialShortPrimePrefix 73 ≤
      log (t / switchedRadialShortStart) + 0.010681 := by
  have physicalLower : (77 : ℝ) ≤ exp t :=
    switchedRadial_left_cutoff_floor.1.trans (exp_le_exp.mpr above)
  have directed := switchedRadial_truePrefix_envelope_at physicalLower tail
  rw [log_exp] at directed
  have refunds : (0 : ℝ) ≤
      ∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ exp t),
        (switchedRadialRefundTicks n : ℝ) / switchedRadialTick := by positivity
  have positive : (0 : ℝ) < switchedRadialShortStart := by norm_num [switchedRadialShortStart]
  have startAtom := switchedRadialStartAtom_upper
  change 0.2964238013 - switchedRadialShortPrimePrefix 73 + log switchedRadialShortStart ≤
    (0.010681 : ℝ) at startAtom
  rw [log_div (positive.trans_le above).ne' positive.ne']
  have initialScaled : ((296423801300000 : ℝ) / switchedRadialTick) = 0.2964238013 := by
    norm_num [switchedRadialTick]
  rw [initialScaled] at directed
  linarith only [directed, refunds, startAtom]

theorem switchedRadial_shortMass_le
    (analyticTail : ∀ x : ℝ, 4617 ≤ x →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤ switchedRadialAnalyticHeight x)
    {t : ℝ} (above : switchedRadialShortStart ≤ t) :
    switchedRadialShortPrimePrefix ⌊exp t⌋₊ - switchedRadialShortPrimePrefix 73 ≤
      log (t / switchedRadialShortStart) + 0.010681 :=
  switchedRadial_shortMass_le_fromPrefix above fun atTail =>
    (analyticTail (exp t) atTail).trans (switchedRadial_analyticHeight_le_finiteTailHeight atTail)

theorem switchedRadial_shortMass_le_of_tailWindows
    (finiteTail : ∀ x : ℝ, 4617 ≤ x → x < 15100000 →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
        (switchedRadialFiniteTailHeight x : ℝ) / switchedRadialTick)
    {t : ℝ} (within : t ∈ Set.Icc switchedRadialShortStart switchedRadialShortEnd) :
    switchedRadialShortPrimePrefix ⌊exp t⌋₊ - switchedRadialShortPrimePrefix 73 ≤
      log (t / switchedRadialShortStart) + 0.010681 :=
  switchedRadial_shortMass_le_fromPrefix within.1 fun atTail => finiteTail (exp t) atTail
    ((exp_le_exp.mpr within.2).trans_lt switchedRadial_shortEnd_exp_lt_finiteTail)

private theorem radialShort_before79 {p : ℕ} (prime : p.Prime) (above : 73 < p) : 79 ≤ p := by
  by_contra! below
  interval_cases p <;> exact (by decide : ¬Nat.Prime _) prime

private theorem radialShort_log_le_iff {p : ℕ} {logCutoff : ℝ} (positive : 0 < p) :
    log (p : ℝ) ≤ logCutoff ↔ p ≤ ⌊exp logCutoff⌋₊ := by
  rw [Nat.le_floor_iff (exp_pos _).le, log_le_iff_le_exp (Nat.cast_pos.mpr positive)]

theorem radialShort_primePrefix_eq {t : ℝ} (within : t ∈ Set.Icc switchedRadialShortStart switchedRadialShortEnd) :
    (∑ p ∈ switchedRadialShortIndices.filter (fun p : ℕ => log (p : ℝ) ∈ Set.Icc switchedRadialShortStart t),
      (switchedRadialAtomWeight p : ℝ)) = switchedRadialShortPrimePrefix ⌊exp t⌋₊ -
        switchedRadialShortPrimePrefix 73 := by
  let small := (range (73 + 1)).filter Nat.Prime
  let all := (range (⌊exp t⌋₊ + 1)).filter Nat.Prime
  have floorUpper : ⌊exp t⌋₊ ≤ ⌊exp switchedRadialShortEnd⌋₊ :=
    Nat.floor_mono (exp_le_exp.mpr within.2)
  have cutoffLower : (73 : ℝ) ≤ exp t :=
    (by norm_num : (73 : ℝ) ≤ 77).trans
      (switchedRadial_left_cutoff_floor.1.trans (exp_le_exp.mpr within.1))
  have floorLower : 73 ≤ ⌊exp t⌋₊ := (Nat.le_floor_iff (exp_pos _).le).mpr cutoffLower
  have subset : small ⊆ all := by
    intro p member
    simp only [small, all, mem_filter, mem_range, Nat.lt_succ_iff] at member ⊢
    exact ⟨member.1.trans floorLower, member.2⟩
  have actualSet : switchedRadialShortIndices.filter
      (fun p : ℕ => log (p : ℝ) ∈ Set.Icc switchedRadialShortStart t) = all \ small := by
    ext p
    simp only [switchedRadialShortIndices, mem_filter, mem_range, Nat.lt_succ_iff,
      Set.mem_Icc, Finset.mem_sdiff, all, small]
    constructor
    · rintro ⟨⟨_, prime, after⟩, _, upper⟩
      exact ⟨⟨(radialShort_log_le_iff prime.pos).mp upper, prime⟩,
        fun below => (not_le_of_gt after) below.1⟩
    · rintro ⟨⟨under, prime⟩, notSmall⟩
      have after : 73 < p := lt_of_not_ge fun smaller => notSmall ⟨smaller, prime⟩
      have atLeast : (79 : ℝ) ≤ p := by exact_mod_cast radialShort_before79 prime after
      refine ⟨⟨under.trans floorUpper, prime, after⟩, ?_, (radialShort_log_le_iff prime.pos).mpr under⟩
      exact ((le_log_iff_exp_le (Nat.cast_pos.mpr prime.pos)).mpr
        (switchedRadial_left_cutoff_floor.2.le.trans atLeast))
  rw [actualSet]
  change (∑ p ∈ all \ small, (switchedRadialAtomWeight p : ℝ)) =
    (∑ p ∈ all, (1 : ℝ) / p) - ∑ p ∈ small, (1 : ℝ) / p
  simp only [switchedRadialAtomWeight, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
  exact (eq_sub_iff_add_eq).mpr (Finset.sum_sdiff subset)

theorem switchedRadialRefundLog_ge_start {p : ℕ} (node : p ∈ switchedRadialRefundNodes) :
    switchedRadialShortStart ≤ log (p : ℝ) := by
  have bound : 127 ≤ p := by
    simp only [switchedRadialRefundNodes, mem_insert, mem_singleton] at node
    rcases node with h | h | h | h | h | h | h | h | h | h <;> omega
  have castBound : (127 : ℝ) ≤ p := by exact_mod_cast bound
  exact (le_log_iff_exp_le (by linarith : (0 : ℝ) < p)).mpr
    (switchedRadial_left_cutoff_floor.2.le.trans (by linarith))

/- The analytic tail estimate is the only prime-distribution premise of
   this exact short-column Abel comparison. -/
theorem switchedRadial_shortSum_le_signedPrice_of_pointwise
    (tail : ∀ t ∈ Set.Icc switchedRadialShortStart switchedRadialShortEnd, 4617 ≤ exp t →
      switchedRadialShortPrimePrefix ⌊exp t⌋₊ - log (log (exp t)) ≤
        (switchedRadialFiniteTailHeight (exp t) : ℝ) / switchedRadialTick) :
    (∑ p ∈ switchedRadialShortIndices.filter (fun p : ℕ => log (p : ℝ) ∈
        Set.Icc switchedRadialShortStart switchedRadialShortEnd),
      (1 : ℝ) / p * switchedRadialFrozenKernel 46.67 (log (p : ℝ))) ≤
      (∫ u in switchedRadialShortStart..switchedRadialShortEnd, switchedRadialFrozenKernel 46.67 u / u) +
        (switchedRadialStartAtom : ℝ) * switchedRadialFrozenKernel 46.67 switchedRadialShortStart -
        ∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => log (n : ℝ) ∈
          Set.Icc switchedRadialShortStart switchedRadialShortEnd),
          ((switchedRadialRefundTicks n : ℝ) / switchedRadialTick) *
            switchedRadialFrozenKernel 46.67 (log (n : ℝ)) := by
  let kernel := switchedRadialFrozenKernel 46.67
  have startPositive : 0 < switchedRadialShortStart := by norm_num [switchedRadialShortStart]
  have ordered : switchedRadialShortStart ≤ switchedRadialShortEnd := by
    norm_num [switchedRadialShortStart, switchedRadialShortEnd]
  have kernelNonneg := switchedRadialFrozenKernel_nonnegative (length := 46.67) (by norm_num)
  have kernelOrder := switchedRadialFrozenKernel_antitone (length := 46.67) (by norm_num)
  have result := radial_signed_abel_of_prefix switchedRadialShortIndices switchedRadialRefundNodes
    (fun p : ℕ => log (p : ℝ)) (fun p : ℕ => log (p : ℝ))
    switchedRadialAtomWeight switchedRadialRefundWeight switchedRadialStartAtom
    (kernel := kernel) (height := kernel switchedRadialShortStart)
    startPositive ordered (switchedRadialFrozenKernel_continuous (by norm_num))
    (kernelNonneg _) (kernelOrder.antitoneOn _) (fun u _ => kernelNonneg u) (fun _ hu => kernelOrder hu.1)
  have bound (t : ℝ) (within : t ∈ Set.Icc switchedRadialShortStart switchedRadialShortEnd) :
      (∑ p ∈ switchedRadialShortIndices.filter
        (fun p : ℕ => log (p : ℝ) ∈ Set.Icc switchedRadialShortStart t), (switchedRadialAtomWeight p : ℝ)) +
      (∑ n ∈ switchedRadialRefundNodes.filter
        (fun n : ℕ => log (n : ℝ) ∈ Set.Icc switchedRadialShortStart t), (switchedRadialRefundWeight n : ℝ)) ≤
        log t - log switchedRadialShortStart + (switchedRadialStartAtom : ℝ) := by
    have into : (77 : ℝ) ≤ exp t :=
      switchedRadial_left_cutoff_floor.1.trans (exp_le_exp.mpr within.1)
    have root := switchedRadial_truePrefix_envelope_at into (tail t within)
    rw [log_exp] at root
    rw [radialShort_primePrefix_eq within]
    have refundSet :
        switchedRadialRefundNodes.filter (fun n : ℕ => log (n : ℝ) ∈ Set.Icc switchedRadialShortStart t) =
          switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ exp t) := by
      ext n
      simp only [mem_filter, Set.mem_Icc]
      constructor
      · rintro ⟨node, _, upper⟩
        have positive : (0 : ℝ) < n := by
          simp only [switchedRadialRefundNodes, mem_insert, mem_singleton] at node
          rcases node with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
        exact ⟨node, (log_le_iff_le_exp positive).mp upper⟩
      · rintro ⟨node, upper⟩
        have positive : (0 : ℝ) < n := by
          simp only [switchedRadialRefundNodes, mem_insert, mem_singleton] at node
          rcases node with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
        exact ⟨node, switchedRadialRefundLog_ge_start node, (log_le_iff_le_exp positive).mpr upper⟩
    rw [refundSet]
    have refundCoercion (n : ℕ) : (switchedRadialRefundWeight n : ℝ) =
        (switchedRadialRefundTicks n : ℝ) / switchedRadialTick := by
      simp [switchedRadialRefundWeight, switchedRadialTick]
    have atomCoercion : (switchedRadialStartAtom : ℝ) =
        0.2964238013 - switchedRadialShortPrimePrefix 73 + log switchedRadialShortStart := rfl
    simp only [refundCoercion, atomCoercion]
    have initialScaled : ((296423801300000 : ℝ) / switchedRadialTick) = 0.2964238013 := by
      norm_num [switchedRadialTick]
    rw [initialScaled] at root
    linear_combination root
  simpa only [kernel, switchedRadialAtomWeight, switchedRadialRefundWeight,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using result bound

theorem switchedRadial_shortSum_le_signedPrice
    (analyticTail : ∀ x : ℝ, 4617 ≤ x →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤ switchedRadialAnalyticHeight x) :
    (∑ p ∈ switchedRadialShortIndices.filter (fun p : ℕ => log (p : ℝ) ∈
        Set.Icc switchedRadialShortStart switchedRadialShortEnd),
      (1 : ℝ) / p * switchedRadialFrozenKernel 46.67 (log (p : ℝ))) ≤
      (∫ u in switchedRadialShortStart..switchedRadialShortEnd, switchedRadialFrozenKernel 46.67 u / u) +
        (switchedRadialStartAtom : ℝ) * switchedRadialFrozenKernel 46.67 switchedRadialShortStart -
        ∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => log (n : ℝ) ∈
          Set.Icc switchedRadialShortStart switchedRadialShortEnd),
          ((switchedRadialRefundTicks n : ℝ) / switchedRadialTick) *
            switchedRadialFrozenKernel 46.67 (log (n : ℝ)) :=
  switchedRadial_shortSum_le_signedPrice_of_pointwise fun t _ atTail =>
    (analyticTail (exp t) atTail).trans (switchedRadial_analyticHeight_le_finiteTailHeight atTail)

#print axioms switchedRadial_shortSum_le_signedPrice

end
end UnifiedSievePilot
