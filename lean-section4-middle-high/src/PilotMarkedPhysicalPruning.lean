import PilotMarkedPruningSound
import OrdinaryStratifiedAverage
import OrdinaryRootTransport

namespace UnifiedSievePilot

open scoped Classical

noncomputable section

theorem markedRootCorners_map_primes (primes : List ℕ) (prior : ℕ) :
    (rootCorners primes prior).map RootCorner.prime = primes := by
  induction primes generalizing prior with
  | nil => rfl
  | cons p ps ih => simp [rootCorners, ih]

theorem markedRootWords_primeDistinct {cap : ℕ} {word : List RootCorner}
    (subword : word.Sublist (rootCorners (rootPrimes cap) 1).reverse) :
    (word.map RootCorner.prime).Nodup := by
  apply (subword.map RootCorner.prime).nodup
  rw [List.map_reverse, markedRootCorners_map_primes, List.nodup_reverse]
  exact List.Nodup.filter _ List.nodup_range

theorem markedRootCorner_primeLarge {cap : ℕ} {item : RootCorner}
    (member : item ∈ rootCorners (rootPrimes cap) 1) : 2 < item.prime := by
  have inPrimes : item.prime ∈ rootPrimes cap := by
    rw [← markedRootCorners_map_primes (rootPrimes cap) 1]
    exact List.mem_map_of_mem member
  have witness : 7 < item.prime ∧ item.prime.Prime := by
    simpa [rootPrimes] using (List.mem_filter.mp inPrimes).2
  omega

theorem markedPhysicalSlabBounds {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (sample : ℕ → ℝ) (item : RootCorner)
    (member : item ∈ rootCorners
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))) 1)
    (step : ℕ) (bounded : step ≤ 16) (sampleEq : sample item.prime = (step : ℝ) / 16) :
    let denominator := 32 * rootPrimeProduct
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))))
    (markedSlabLower denominator item step : ℝ) ≤
        (markedLabelScale : ℝ) * (ordinaryPhysicalLabel length sample item.prime / length) ∧
      (markedLabelScale : ℝ) * (ordinaryPhysicalLabel length sample item.prime / length) ≤
        (markedSlabUpper denominator item step : ℝ) := by
  dsimp only
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  have regime : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
  have positive : 0 < 32 * rootPrimeProduct (rootPrimes cap) := by
    rcases regime with same | same
    · rw [same, pilotRootPrimes73]; decide +kernel
    · rw [same, pilotRootPrimes79]; decide +kernel
  have sampleUpper : sample item.prime ≤ 1 := by
    rw [sampleEq]
    have realBound : (step : ℝ) ≤ 16 := by exact_mod_cast bounded
    linarith
  have physical := ordinaryPilotRootCorner_exactSlabLabel left right sample item member sampleUpper
  dsimp only at physical
  rw [physical, sampleEq]
  exact markedSlab_rounds_physical_label _ _ _ positive (markedRootCorner_primeLarge member) bounded

private theorem markedPhysicalFullBounds {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (sample : ℕ → ℝ) (item : RootCorner)
    (member : item ∈ rootCorners
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))) 1)
    (sampleBound : 0 ≤ sample item.prime ∧ sample item.prime ≤ 1) :
    let denominator := 32 * rootPrimeProduct
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))))
    (markedSlabLower denominator item 0 : ℝ) ≤
        (markedLabelScale : ℝ) * (ordinaryPhysicalLabel length sample item.prime / length) ∧
      (markedLabelScale : ℝ) * (ordinaryPhysicalLabel length sample item.prime / length) ≤
        (markedSlabUpper denominator item 16 : ℝ) := by
  have lengthPositive : 0 < length := by linarith
  have scaleNonnegative : (0 : ℝ) ≤ (markedLabelScale : ℝ) := Nat.cast_nonneg _
  have primeLarge := markedRootCorner_primeLarge member
  have lower := markedPhysicalSlabBounds left right (fun _ => 0) item member 0 (by decide) (by norm_num)
  have upper := markedPhysicalSlabBounds left right (fun _ => 1) item member 16 (by decide) (by norm_num)
  dsimp only at lower upper
  exact ⟨lower.1.trans (mul_le_mul_of_nonneg_left
      (ordinaryPilot_coordinateLabel_mono lengthPositive primeLarge sampleBound.1 sampleBound.2) scaleNonnegative),
    (mul_le_mul_of_nonneg_left
      (ordinaryPilot_coordinateLabel_mono lengthPositive primeLarge sampleBound.2 le_rfl) scaleNonnegative).trans upper.2⟩

/-- The actual sample's upper Rosser words are unchanged by the numerical
pruning on the full lower corner. -/
theorem pilotMarkedPhysicalPruning {length level : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (positive : 0 < level) (strictCap : (markedLabelScale : ℝ) * level < 3812500000)
    (possible certain : ℕ) (rightGate : (markedLabelScale : ℝ) * level ≤ possible)
    (sample : ℕ → ℝ) (unit : ∀ prime, 0 ≤ sample prime ∧ sample prime ≤ 1) :
    let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
    let denominator := 32 * rootPrimeProduct (rootPrimes cap)
    let nodes := (rootCorners (rootPrimes cap) 1).reverse.map (markedScanNodeFor denominator)
    let label := fun p => ordinaryPhysicalLabel length sample p / length
    let accepts := fun word : List MarkedScanNode =>
      decide (ordinaryRosserPasses .upper label level (word.map MarkedScanNode.prime))
    ((markedSamplePaths cap possible certain).filter fun path => accepts path.1) =
      (markedAllPaths nodes (markedStartingState (rootPrimeProduct (rootPrimes cap)))).filter
        fun path => accepts path.1 := by
  classical
  dsimp only
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  let denominator := 32 * rootPrimeProduct (rootPrimes cap)
  let corners := (rootCorners (rootPrimes cap) 1).reverse
  let label := fun p => ordinaryPhysicalLabel length sample p / length
  let accepts := fun word : List MarkedScanNode =>
    decide (ordinaryRosserPasses .upper label level (word.map MarkedScanNode.prime))
  change ((markedAdmittedPaths possible certain (corners.map (markedScanNodeFor denominator))
      (markedStartingState (rootPrimeProduct (rootPrimes cap)))).filter fun path => accepts path.1) = _
  apply markedAdmittedPaths_filter_eq_all
  intro word subset accepted before node after split
  obtain ⟨chosen, selected, projected⟩ := List.sublist_map_iff.mp subset
  let initialWord := chosen.take (before.length + 1)
  have projectedPrefix : initialWord.map (markedScanNodeFor denominator) = before ++ [node] := by
    rw [show initialWord = chosen.take (before.length + 1) by rfl, List.map_take, ← projected, split]
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
      List.length_singleton] using
      (List.take_append_length (l₁ := before ++ [node]) (l₂ := after))
  have copied : ordinaryRosserPasses .upper label level (chosen.map RootCorner.prime) := by
    have trueWord := (of_decide_eq_true accepted :
      ordinaryRosserPasses .upper label level (word.map MarkedScanNode.prime))
    rw [projected, List.map_map] at trueWord
    exact trueWord
  have prefixAccepted : ordinaryRosserPasses .upper label level (initialWord.map RootCorner.prime) := by
    apply ordinaryRosserPasses_prefix .upper label level _ ((chosen.drop (before.length + 1)).map RootCorner.prime)
    rw [← List.map_append]
    simpa only [initialWord, List.take_append_drop] using copied
  have prefixSublist : initialWord.Sublist corners := (List.take_sublist _ _).trans selected
  have scalePositive : (0 : ℝ) < (markedLabelScale : ℝ) := by norm_num [markedLabelScale]
  have scaledAcceptance : ordinaryRosserPasses .upper (fun p => (markedLabelScale : ℝ) * label p)
      ((markedLabelScale : ℝ) * level) (initialWord.map RootCorner.prime) := by
    simpa only [ordinaryRosserPasses, mul_zero] using
      (ordinaryRosserPassesFrom_scale_iff .upper label level _ scalePositive _ 1 0).mpr prefixAccepted
  rw [← projectedPrefix]
  apply markedFoldWord_keeps_actual denominator _ possible certain initialWord
    (markedRootWords_primeDistinct prefixSublist) _ _ (mul_pos scalePositive positive)
    rightGate strictCap _ scaledAcceptance
  intro item itemMem
  exact markedPhysicalFullBounds left right sample item
    (List.mem_reverse.mp (prefixSublist.subset itemMem)) (unit item.prime)

#print axioms markedPhysicalSlabBounds
#print axioms pilotMarkedPhysicalPruning

end

end UnifiedSievePilot
