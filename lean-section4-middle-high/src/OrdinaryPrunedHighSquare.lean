import OrdinaryPrunedRosserProjection
import OrdinarySquare

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def ordinaryPrunedHighHeadInputs (N mark : ℕ) (bases : Finset ℕ) : Finset ℕ :=
  (range N).filter fun n => n.Coprime N ∧ (∀ p ∈ bases, ¬p ∣ n) ∧ mark ∣ N - n ∧
    ∀ p ∈ ({3, 5} : Finset ℕ), ¬p ∣ N → ¬p ∣ N - n

def ordinaryPrunedHighSquareColumnOn (N mark : ℕ) (bases support : Finset ℕ) : ℝ :=
  ∑ n ∈ ordinaryPrunedHighHeadInputs N mark bases,
    ordinaryMangoldtWeight N n *
      ordinaryMarkedSquare support
        (ordinaryMarkedSquareRadius (log (N : ℝ)) mark) (fun p => p ∣ N - n)

def ordinaryPrunedHighSquareColumn (N mark : ℕ) (bases : Finset ℕ) : ℝ :=
  ordinaryPrunedHighSquareColumnOn N mark bases (ordinaryActualHighSquarePrimes (log (N : ℝ)) mark)

theorem ordinaryPrunedHighHeadInputs_coprime_squareSupport {N mark n : ℕ} {bases : Finset ℕ}
    (possible : ordinaryActualHighSquarePrimes (log (N : ℝ)) mark ⊆ bases)
    (member : n ∈ ordinaryPrunedHighHeadInputs N mark bases) :
    n.Coprime (∏ p ∈ ordinaryActualHighSquarePrimes (log (N : ℝ)) mark, p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p support
  have prime := (mem_filter.mp support).2.1
  have noDivisor := (mem_filter.mp member).2.2.1 p (possible support)
  exact (prime.coprime_iff_not_dvd.mpr noDivisor).symm

theorem ordinaryPilot_highSquareSupportSubset_bases {length : ℝ} {mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ 4667 / 100)
    (high : exp ((21 / 80) * length) < (mark : ℝ))
    (markPositive : 0 < mark) (markBound : (mark : ℝ) ≤ exp ((65 / 192) * length)) :
    ordinaryActualHighSquarePrimes length mark ⊆ ordinaryPilotPruningBases := by
  intro p member
  have radiusSmall := ordinaryPilot_highSquareRadius left right high
  have radiusPositive := zero_lt_one.trans (ordinaryPilot_highSquareRadius_gt_one left right markPositive markBound)
  have floor : ⌊ordinaryMarkedSquareRadius length mark⌋₊ < 55 :=
    (Nat.floor_lt radiusPositive.le).mpr (by exact_mod_cast radiusSmall)
  obtain ⟨inside, prime, _, _⟩ := mem_filter.mp member
  have below := (Nat.le_of_lt_succ (mem_range.mp inside)).trans_lt floor
  exact mem_filter.mpr ⟨mem_range.mpr (below.trans (by decide : 55 < 80)), prime⟩

/-- The actual high marked column is majorized by the physical Selberg
square, over precisely the retained inputs with the active 3,5 head. -/
theorem ordinaryPrunedSievedColumn_le_highSquareOn {N mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (markPositive : 0 < mark) (markUpper : (mark : ℝ) ≤ exp ((65 / 192) * log (N : ℝ)))
    (bases support : Finset ℕ)
    (validSupport : support ⊆ ordinaryActualHighSquarePrimes (log (N : ℝ)) mark) :
    ordinaryPrunedSievedColumn N mark bases ≤ ordinaryPrunedHighSquareColumnOn N mark bases support := by
  let all := ((ordinaryMangoldtInputs N).filter (fun n => ∀ p ∈ bases, ¬p ∣ n)).filter
    (fun n => mark ∣ N - n)
  let head := ordinaryPrunedHighHeadInputs N mark bases
  let length := log (N : ℝ)
  let square (n : ℕ) := ordinaryMarkedSquare support
    (ordinaryMarkedSquareRadius length mark) (fun p => p ∣ N - n)
  have z := (ordinaryPilot_primeCutoff left right).1
  have radiusLarge := ordinaryPilot_highSquareRadius_gt_one left right markPositive markUpper
  have within (p : ℕ) (member : p ∈ support) :
      2 < p ∧ (p : ℝ) ≤ ordinaryMarkedSquareRadius length mark := by
    obtain ⟨below, _, above, _⟩ := mem_filter.mp (validSupport member)
    exact ⟨(by decide : 2 < 5).trans above,
      (Nat.le_floor_iff (zero_lt_one.trans radiusLarge).le).mp
        (Nat.le_of_lt_succ (mem_range.mp below))⟩
  have allowed : all ⊆ head := by
    intro n member
    obtain ⟨pruned, markHit⟩ := mem_filter.mp member
    obtain ⟨raw, retained⟩ := mem_filter.mp pruned
    obtain ⟨inside, coprime, sifted⟩ := mem_filter.mp raw
    have complement := Nat.sub_pos_of_lt (mem_range.mp inside)
    refine mem_filter.mpr ⟨inside, coprime, retained, markHit, ?_⟩
    intro p pMember _ hit
    simp only [mem_insert, mem_singleton] at pMember
    rcases pMember with rfl | rfl
    · have excess := sifted 3 (Nat.mem_primeFactors.mpr ⟨by decide, hit, complement.ne'⟩)
      linarith only [z, excess]
    · have excess := sifted 5 (Nat.mem_primeFactors.mpr ⟨by decide, hit, complement.ne'⟩)
      linarith only [z, excess]
  have point (n : ℕ) (member : n ∈ all) : 1 ≤ square n := by
    have raw := (mem_filter.mp (mem_filter.mp member).1).1
    have complement := Nat.sub_pos_of_lt (mem_range.mp (mem_filter.mp raw).1)
    have avoid (p : ℕ) (member : p ∈ support) : ¬p ∣ N - n := by
      intro hit
      obtain ⟨_, prime, _, below⟩ := mem_filter.mp (validSupport member)
      exact (not_lt_of_ge below) ((mem_filter.mp raw).2.2 p
        (Nat.mem_primeFactors.mpr ⟨prime, hit, complement.ne'⟩))
    have pointwise := ordinaryMarkedSquare_indicator_le support radiusLarge within (fun p => p ∣ N - n)
    rw [ite_eq_left avoid] at pointwise
    exact pointwise
  have squareNonnegative (n : ℕ) : 0 ≤ square n := by
    dsimp only [square, ordinaryMarkedSquare, ordinaryMarkedSquareNumerator]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  change (∑ n ∈ all, ordinaryMangoldtWeight N n) ≤ ∑ n ∈ head, ordinaryMangoldtWeight N n * square n
  calc
    _ ≤ ∑ n ∈ all, ordinaryMangoldtWeight N n * square n := by
      apply sum_le_sum
      intro n member
      have input := (mem_filter.mp (mem_filter.mp member).1).1
      exact le_mul_of_one_le_right (ordinaryMangoldtWeight_nonneg (mem_range.mp (mem_filter.mp input).1))
        (point n member)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg allowed (fun n member _ =>
      mul_nonneg (ordinaryMangoldtWeight_nonneg (mem_range.mp (mem_filter.mp member).1)) (squareNonnegative n))

theorem ordinaryPrunedSievedColumn_le_highSquare {N mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (markPositive : 0 < mark) (markUpper : (mark : ℝ) ≤ exp ((65 / 192) * log (N : ℝ)))
    (bases : Finset ℕ) :
    ordinaryPrunedSievedColumn N mark bases ≤ ordinaryPrunedHighSquareColumn N mark bases :=
  ordinaryPrunedSievedColumn_le_highSquareOn left right markPositive markUpper bases _ (Subset.refl _)

/-- A missing generator can be removed before squaring and renormalizing.
The pointwise upper sieve remains valid on the genuine active primes. -/
theorem ordinaryPrunedSievedColumn_le_activeHighSquare {N mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (markPositive : 0 < mark) (markUpper : (mark : ℝ) ≤ exp ((65 / 192) * log (N : ℝ)))
    (bases : Finset ℕ) :
    ordinaryPrunedSievedColumn N mark bases ≤ ordinaryPrunedHighSquareColumnOn N mark bases
      ((ordinaryActualHighSquarePrimes (log (N : ℝ)) mark).filter (fun p => ¬p ∣ N)) :=
  ordinaryPrunedSievedColumn_le_highSquareOn left right markPositive markUpper bases _ (filter_subset _ _)

def ordinaryPrunedHighSquarePaymentOn (N : ℕ) (bases : Finset ℕ) (support : ℕ → Finset ℕ) : ℝ :=
  (∑ q ∈ ordinaryPrunedHighMarkIndices N,
    (1 - revisedUpperLongWeight (log (N : ℝ)) q) *
      ordinaryPrunedHighSquareColumnOn N q bases (support q)) / 2

def ordinaryPrunedHighSquarePayment (N : ℕ) (bases : Finset ℕ) : ℝ :=
  ordinaryPrunedHighSquarePaymentOn N bases (ordinaryActualHighSquarePrimes (log (N : ℝ)))

theorem ordinaryPrunedHighMarkPayment_le_highSquaresOn {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (bases : Finset ℕ) (support : ℕ → Finset ℕ)
    (valid : ∀ q ∈ ordinaryPrunedHighMarkIndices N,
      support q ⊆ ordinaryActualHighSquarePrimes (log (N : ℝ)) q) :
    ordinaryPrunedHighMarkPayment N bases ≤ ordinaryPrunedHighSquarePaymentOn N bases support := by
  unfold ordinaryPrunedHighMarkPayment ordinaryPrunedHighSquarePaymentOn
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro q member
  have marks := (mem_filter.mp (mem_filter.mp member).1).2
  exact mul_le_mul_of_nonneg_left
    (ordinaryPrunedSievedColumn_le_highSquareOn left right marks.1.pos marks.2.2 bases (support q) (valid q member))
    (sub_nonneg.mpr (revisedUpperLongWeight_le_one (log (N : ℝ)) q))

theorem ordinaryPrunedHighMarkPayment_le_highSquares {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (bases : Finset ℕ) : ordinaryPrunedHighMarkPayment N bases ≤ ordinaryPrunedHighSquarePayment N bases :=
  ordinaryPrunedHighMarkPayment_le_highSquaresOn left right bases _ (fun _ _ => Subset.refl _)

theorem ordinaryPrunedHighMarkPayment_le_activeHighSquares {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (bases : Finset ℕ) :
    ordinaryPrunedHighMarkPayment N bases ≤ ordinaryPrunedHighSquarePaymentOn N bases
      (fun q => (ordinaryActualHighSquarePrimes (log (N : ℝ)) q).filter (fun p => ¬p ∣ N)) :=
  ordinaryPrunedHighMarkPayment_le_highSquaresOn left right bases _ (fun _ _ => filter_subset _ _)

#print axioms ordinaryPrunedSievedColumn_le_highSquare
#print axioms ordinaryPrunedSievedColumn_le_activeHighSquare
#print axioms ordinaryPrunedHighMarkPayment_le_highSquares
#print axioms ordinaryPrunedHighMarkPayment_le_activeHighSquares
#print axioms ordinaryPrunedHighHeadInputs_coprime_squareSupport
#print axioms ordinaryPilot_highSquareSupportSubset_bases

end
end UnifiedSievePilot
