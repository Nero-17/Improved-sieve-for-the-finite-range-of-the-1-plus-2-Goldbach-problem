import OrdinaryPrunedHighSquare
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace UnifiedSievePilot

noncomputable section

open scoped BigOperators Classical

/-- The squarefree support in the high ordinary Selberg square, before
averaging over any missing coordinates. The exact head uses 3 and 5. -/
def sprintChordSquareSupport (radius ceiling : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊radius⌋₊ + 1)).filter fun m =>
    Squarefree m ∧ m.Coprime 30 ∧ ∀ p ∈ m.primeFactors, (p : ℝ) ≤ ceiling

def sprintChordSquareFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)

def sprintChordSquareCoefficient (radius : ℝ) (m : ℕ) : ℝ :=
  1 / sprintChordSquareFactor m - 1 / radius

def sprintChordSquareNormalizer (radius ceiling : ℝ) : ℝ :=
  ∑ m ∈ sprintChordSquareSupport radius ceiling, sprintChordSquareCoefficient radius m

def sprintChordSquareNumerator (radius ceiling : ℝ) (hit : ℕ → Prop) : ℝ := by
  classical
  exact ∑ m ∈ sprintChordSquareSupport radius ceiling, sprintChordSquareCoefficient radius m *
    ∏ p ∈ m.primeFactors, ordinaryCentered p (hit p)

theorem sprintChordSquareSupport_mono {smallRadius bigRadius smallCeiling bigCeiling : ℝ}
    (radiusOrder : smallRadius ≤ bigRadius) (ceilingOrder : smallCeiling ≤ bigCeiling) :
    sprintChordSquareSupport smallRadius smallCeiling ⊆ sprintChordSquareSupport bigRadius bigCeiling := by
  intro m member
  obtain ⟨inside, squarefree, coprime, factors⟩ := Finset.mem_filter.mp member
  have floorOrdered : ⌊smallRadius⌋₊ ≤ ⌊bigRadius⌋₊ := Nat.floor_mono radiusOrder
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp inside).trans_le (Nat.succ_le_succ floorOrdered)),
    squarefree, coprime, fun p pp => (factors p pp).trans ceilingOrder⟩

private theorem sprintChord_primeFactor_gt_two {m p : ℕ} (factor : p ∈ m.primeFactors)
    (headCoprime : m.Coprime 30) : 2 < p := by
  obtain ⟨prime, pDivides, _⟩ := Nat.mem_primeFactors.mp factor
  have pNeTwo : p ≠ 2 := by
    intro equal
    subst p
    have dividesOne := Nat.dvd_gcd pDivides (by decide : (2 : ℕ) ∣ 30)
    have gcdOne : m.gcd 30 = 1 := headCoprime
    rw [gcdOne] at dividesOne
    exact (by decide : ¬(2 : ℕ) ∣ 1) dividesOne
  exact lt_of_le_of_ne prime.two_le (Ne.symm pNeTwo)

theorem sprintChordSquareFactor_pos {m : ℕ} (headCoprime : m.Coprime 30) :
    0 < sprintChordSquareFactor m := by
  apply Finset.prod_pos
  intro p member
  have aboveTwo : (2 : ℝ) < p := by exact_mod_cast sprintChord_primeFactor_gt_two member headCoprime
  exact sub_pos.mpr aboveTwo

theorem sprintChordSquareCoefficient_nonneg {radius ceiling : ℝ} {m : ℕ}
    (radiusPositive : 0 < radius) (member : m ∈ sprintChordSquareSupport radius ceiling) :
    0 ≤ sprintChordSquareCoefficient radius m := by
  obtain ⟨inside, squarefree, coprime, _⟩ := Finset.mem_filter.mp member
  have belowRadius : (m : ℝ) ≤ radius := (Nat.le_floor_iff radiusPositive.le).mp
    (Nat.le_of_lt_succ (Finset.mem_range.mp inside))
  have factorNonnegative (p : ℕ) (pm : p ∈ m.primeFactors) : 0 ≤ (p : ℝ) - 2 := by
    have aboveTwo : (2 : ℝ) < p := by exact_mod_cast sprintChord_primeFactor_gt_two pm coprime
    exact sub_nonneg.mpr aboveTwo.le
  have prodBelow : sprintChordSquareFactor m ≤ ∏ p ∈ m.primeFactors, (p : ℝ) :=
    Finset.prod_le_prod₀ factorNonnegative (fun _ _ => by linarith)
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree squarefree] at prodBelow
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one
    (sprintChordSquareFactor_pos coprime) (prodBelow.trans belowRadius))

theorem sprintChordSquareNormalizer_mono {smallRadius bigRadius smallCeiling bigCeiling : ℝ}
    (smallPositive : 0 < smallRadius) (radiusOrder : smallRadius ≤ bigRadius)
    (ceilingOrder : smallCeiling ≤ bigCeiling) :
    sprintChordSquareNormalizer smallRadius smallCeiling ≤ sprintChordSquareNormalizer bigRadius bigCeiling := by
  have inverseOrder : 1 / bigRadius ≤ 1 / smallRadius :=
    div_le_div_of_nonneg_left zero_le_one smallPositive radiusOrder
  unfold sprintChordSquareNormalizer
  calc
    _ ≤ ∑ m ∈ sprintChordSquareSupport smallRadius smallCeiling, sprintChordSquareCoefficient bigRadius m :=
      Finset.sum_le_sum fun m _ => sub_le_sub_left inverseOrder _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (sprintChordSquareSupport_mono radiusOrder ceilingOrder) (fun _ member _ =>
        sprintChordSquareCoefficient_nonneg (smallPositive.trans_le radiusOrder) member)

theorem sprintChordSquareNormalizer_pos {radius ceiling : ℝ} (radiusLarge : 1 < radius) :
    0 < sprintChordSquareNormalizer radius ceiling := by
  have radiusPositive : 0 < radius := zero_lt_one.trans radiusLarge
  have oneInside : 1 ∈ sprintChordSquareSupport radius ceiling := by
    have floor : 1 ≤ ⌊radius⌋₊ := (Nat.le_floor_iff radiusPositive.le).mpr (by exact_mod_cast radiusLarge.le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr floor), by simp⟩
  have onePositive : 0 < sprintChordSquareCoefficient radius 1 := by
    simpa [sprintChordSquareCoefficient, sprintChordSquareFactor] using
      sub_pos.mpr ((div_lt_one radiusPositive).mpr radiusLarge)
  exact onePositive.trans_le (Finset.single_le_sum (f := sprintChordSquareCoefficient radius)
    (fun _ member => sprintChordSquareCoefficient_nonneg radiusPositive member) oneInside)

/-- The actual square allows composite squarefree indices. The indicator
that no sieving prime hits is bounded by this square for every target. -/
theorem sprintChordSquare_majorizes {radius ceiling : ℝ} (hit : ℕ → Prop)
    (nonzeroNormalizer : sprintChordSquareNormalizer radius ceiling ≠ 0) :
    (if ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ ceiling → ¬hit p then (1 : ℝ) else 0) ≤
      (sprintChordSquareNumerator radius ceiling hit / sprintChordSquareNormalizer radius ceiling) ^ 2 := by
  classical
  split_ifs with noHit
  · have numeratorEq : sprintChordSquareNumerator radius ceiling hit =
        sprintChordSquareNormalizer radius ceiling := by
      unfold sprintChordSquareNumerator sprintChordSquareNormalizer
      apply Finset.sum_congr rfl
      intro m mm
      have inside := (Finset.mem_filter.mp mm).2
      have factors : ∀ p ∈ m.primeFactors, ordinaryCentered p (hit p) = 1 := by
        intro p pp
        have prime := (Nat.mem_primeFactors.mp pp).1
        have aboveTwo := sprintChord_primeFactor_gt_two pp inside.2.1
        simp [ordinaryCentered, noHit p prime aboveTwo (inside.2.2 p pp)]
      rw [Finset.prod_eq_one factors, mul_one]
    rw [numeratorEq, div_self nonzeroNormalizer, one_pow]
  · exact sq_nonneg _

/-- The arbitrary-radius square bounds the actual pruned Mangoldt column
on the precise marked progression and head used by the paper. -/
theorem sprintChord_prunedColumn_le_square {N mark : ℕ} (bases : Finset ℕ)
    (headValid : (5 : ℝ) ≤ Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ)))
    (normalizerNonzero : sprintChordSquareNormalizer
      (ordinaryMarkedSquareRadius (Real.log (N : ℝ)) mark)
      (Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ))) ≠ 0) :
    ordinaryPrunedSievedColumn N mark bases ≤
      ∑ n ∈ ordinaryPrunedHighHeadInputs N mark bases, ordinaryMangoldtWeight N n *
        (sprintChordSquareNumerator (ordinaryMarkedSquareRadius (Real.log (N : ℝ)) mark)
          (Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ))) (fun p => p ∣ N - n) /
        sprintChordSquareNormalizer (ordinaryMarkedSquareRadius (Real.log (N : ℝ)) mark)
          (Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ)))) ^ 2 := by
  classical
  let inputs := ((ordinaryMangoldtInputs N).filter (fun n => ∀ p ∈ bases, ¬p ∣ n)).filter
    (fun n => mark ∣ N - n)
  let head := ordinaryPrunedHighHeadInputs N mark bases
  let radius := ordinaryMarkedSquareRadius (Real.log (N : ℝ)) mark
  let ceiling := Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ))
  let square (n : ℕ) := (sprintChordSquareNumerator radius ceiling (fun p => p ∣ N - n) /
    sprintChordSquareNormalizer radius ceiling) ^ 2
  have inclusion : inputs ⊆ head := by
    intro n hn
    obtain ⟨pruned, markHit⟩ := Finset.mem_filter.mp hn
    obtain ⟨original, retained⟩ := Finset.mem_filter.mp pruned
    obtain ⟨below, coprime, sifted⟩ := Finset.mem_filter.mp original
    have complement := Nat.sub_pos_of_lt (Finset.mem_range.mp below)
    refine Finset.mem_filter.mpr ⟨below, coprime, retained, markHit, ?_⟩
    intro p hp _ hit
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have excess := sifted 3 (Nat.mem_primeFactors.mpr ⟨by decide, hit, complement.ne'⟩)
      linarith only [headValid, excess]
    · have excess := sifted 5 (Nat.mem_primeFactors.mpr ⟨by decide, hit, complement.ne'⟩)
      linarith only [headValid, excess]
  have point (n : ℕ) (hn : n ∈ inputs) : 1 ≤ square n := by
    have original := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    have complement := Nat.sub_pos_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp original).1)
    have avoids : ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ ceiling → ¬p ∣ N - n := by
      intro p prime _ cutoff hit
      exact (not_lt_of_ge cutoff) ((Finset.mem_filter.mp original).2.2 p
        (Nat.mem_primeFactors.mpr ⟨prime, hit, complement.ne'⟩))
    simpa only [ite_eq_left avoids] using
      sprintChordSquare_majorizes (radius := radius) (ceiling := ceiling)
        (fun p => p ∣ N - n) normalizerNonzero
  change (∑ n ∈ inputs, ordinaryMangoldtWeight N n) ≤ ∑ n ∈ head, ordinaryMangoldtWeight N n * square n
  calc
    _ ≤ ∑ n ∈ inputs, ordinaryMangoldtWeight N n * square n := by
      apply Finset.sum_le_sum
      intro n hn
      have original := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      exact le_mul_of_one_le_right
        (ordinaryMangoldtWeight_nonneg (Finset.mem_range.mp (Finset.mem_filter.mp original).1))
        (point n hn)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg inclusion (fun n hn _ =>
      mul_nonneg (ordinaryMangoldtWeight_nonneg (Finset.mem_range.mp (Finset.mem_filter.mp hn).1))
        (sq_nonneg _))

#print axioms sprintChordSquare_majorizes
#print axioms sprintChord_prunedColumn_le_square
#print axioms sprintChordSquareCoefficient_nonneg
#print axioms sprintChordSquareNormalizer_pos
#print axioms sprintChordSquareNormalizer_mono

end

end UnifiedSievePilot
