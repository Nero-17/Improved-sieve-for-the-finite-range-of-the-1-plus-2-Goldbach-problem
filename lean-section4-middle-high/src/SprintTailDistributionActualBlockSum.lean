import SprintTailDistributionBlockSum
import SprintOrdinaryAPRosser

namespace UnifiedSievePilot

open Finset MeasureTheory Real
open scoped Classical

noncomputable section

private theorem tailAcceptedWords_nodup {α : Type*} (passes : List α → α → Bool)
    {upper : Bool} {primes selected : List α} (distinct : primes.Nodup) :
    (rosserAcceptedWords passes upper primes selected).Nodup := by
  induction primes generalizing upper selected with
  | nil => simp [rosserAcceptedWords]
  | cons p rest ih =>
    obtain ⟨outside, tailDistinct⟩ := List.nodup_cons.mp distinct
    simp only [rosserAcceptedWords]
    split
    · apply List.nodup_append.mpr
      refine ⟨ih tailDistinct, (ih tailDistinct).map (fun a b equal => (List.cons.inj equal).2), ?_⟩
      intro first skipped second included equality
      subst second
      obtain ⟨word, _, rfl⟩ := List.mem_map.mp included
      exact outside ((rosserAcceptedWords_sublist passes skipped).subset (by simp))
    · simpa only [List.append_nil] using (ih (upper := upper) (selected := selected) tailDistinct)

/-- The terminal-block expansion for an arbitrary physical word valuation at a
single draw of the actual Rosser labels. -/
def tailRosserTerminalValue (parity : OrdinaryParity) (length level : ℝ) (sample : ℕ → ℝ)
    (value : List ℕ → ℝ) : ℝ :=
  let primes := (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)
  let passes := actualLabelPass (ordinaryPhysicalLabel length sample) level
  match parity with
  | .lower => value [] + (primes.map fun p => value [p]).sum +
      ((tailRosserTerminalBlocks passes false primes []).map (tailRosserBlockValue value)).sum
  | .upper => value [] +
      ((tailRosserTerminalBlocks passes true primes []).map (tailRosserBlockValue value)).sum

theorem tailRosserTerminalValue_eq_physicalFilter (parity : OrdinaryParity)
    {length level : ℝ} (lengthPositive : 0 < length) (sample : ℕ → ℝ) (value : List ℕ → ℝ) :
    tailRosserTerminalValue parity length level sample value =
      ∑ word ∈ (ordinaryPhysicalDivisors length).filter
        (ordinaryRosserPasses parity (fun p => ordinaryPhysicalLabel length sample p / length)
          (level / length)), value word := by
  let primes := (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)
  let label := ordinaryPhysicalLabel length sample
  let upper := match parity with | .lower => false | .upper => true
  let words := rosserAcceptedWords (actualLabelPass label level) upper primes []
  have wordsExact : words.toFinset =
      (ordinaryPhysicalDivisors length).filter (ordinaryRosserPasses parity
        (fun p => label p / length) (level / length)) := by
    ext word
    rw [List.mem_toFinset, mem_filter]
    change word ∈ rosserAcceptedWords (actualLabelPass label level) upper primes [] ↔ _
    rw [mem_rosserAcceptedWords]
    have gates := rosserWordPasses_at_root parity label level word
    exact and_congr (ordinaryPhysicalDivisors_iff_sublist length word).symm
      (gates.trans (ordinaryRosserPasses_normalized_iff parity label level length lengthPositive word).symm)
  have distinct : words.Nodup := tailAcceptedWords_nodup _ (Finset.sort_nodup _ _)
  have terminal : tailRosserTerminalValue parity length level sample value = (words.map value).sum := by
    have split := tail_rosserWordSum_eq_terminalBlocks (actualLabelPass label level) primes [] value
    cases parity
    · exact split.2.symm
    · exact split.1.symm
  rw [terminal, ← List.sum_toFinset _ distinct, wordsExact]

theorem tailRosserTerminalValue_eq_indicatorSum (parity : OrdinaryParity)
    {length level : ℝ} (lengthPositive : 0 < length) (coordinates : Finset ℕ)
    (sample : ↥coordinates → ℝ) (value : List ℕ → ℝ) :
    tailRosserTerminalValue parity length level (sieveSample coordinates sample) value =
      ∑ word ∈ ordinaryPhysicalDivisors length,
        {draw : ↥coordinates → ℝ | ordinaryRosserPasses parity
          (fun p => ordinaryPhysicalLabel length (sieveSample coordinates draw) p / length)
          (level / length) word}.indicator (fun _ => value word) sample := by
  rw [tailRosserTerminalValue_eq_physicalFilter parity lengthPositive, sum_filter]
  apply sum_congr rfl
  intro word _
  simp only [Set.indicator_apply, Set.mem_setOf_eq]

/-- The same pointwise regrouping gives integrability for the terminal-block
summand without having to establish separate measurability of each block. -/
theorem tailRosserTerminalValue_integrable (parity : OrdinaryParity) {length level : ℝ}
    (lengthPositive : 0 < length) (coordinates : Finset ℕ) (value : List ℕ → ℝ) :
    Integrable (fun sample => tailRosserTerminalValue parity length level (sieveSample coordinates sample) value)
      (uniformLabelDraws coordinates) := by
  apply (ordinaryWeightedAcceptance_integral coordinates parity length (level / length)
    (ordinaryPhysicalDivisors length) id value).1.congr
  exact ae_of_all _ fun sample => (tailRosserTerminalValue_eq_indicatorSum parity lengthPositive coordinates sample value).symm

/-- Exact pointwise terminal-block expansion under the same uniform label draw
used in the actual signed ordinary AP progression error. -/
theorem ordinaryRosserAPError_eq_integral_terminalBlocks {N mark : ℕ}
    (lengthPositive : 0 < log (N : ℝ)) (bases coordinates : Finset ℕ)
    (parity : OrdinaryParity) (level : ℝ) :
    ordinaryRosserAPError N mark bases coordinates parity level =
      ∫ sample, tailRosserTerminalValue parity (log (N : ℝ)) level (sieveSample coordinates sample)
        (fun word => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases)
        ∂uniformLabelDraws coordinates := by
  let length := log (N : ℝ)
  let value := fun word : List ℕ => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases
  have integral := (ordinaryWeightedAcceptance_integral coordinates parity length (level / length)
    (ordinaryPhysicalDivisors length) id value).2
  unfold ordinaryRosserAPError
  simp_rw [mul_assoc]
  exact integral.symm.trans (integral_congr_ae (ae_of_all _ fun sample =>
    (tailRosserTerminalValue_eq_indicatorSum parity lengthPositive coordinates sample value).symm))

end

end UnifiedSievePilot

#print axioms UnifiedSievePilot.ordinaryRosserAPError_eq_integral_terminalBlocks
