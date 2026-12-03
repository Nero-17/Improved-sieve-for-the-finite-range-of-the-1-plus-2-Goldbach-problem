import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

open Real Finset
open scoped BigOperators Classical

namespace UnifiedSievePilot

noncomputable section

def longColumnLowerRamp (start finish position : ℝ) : ℝ :=
  min 1 (max 0 ((position - start) / (finish - start)))

def centralOrdinaryComplementMark (length : ℝ) (p : ℕ) : ℝ :=
  (1 - longColumnLowerRamp (31 / 96) (65 / 192) (log (p : ℝ) / length)) / 2 +
    if (p : ℝ) ≤ exp ((3 / 32) * length) then 1 / 2 else 0

def centralOrdinaryComplementSquare (length : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) ≤ exp ((31 / 96) * length) then 1 / 2 else 1

/-- The long-prime weight used by R009 in the upper range. -/
def revisedUpperLongWeight (length : ℝ) (p : ℕ) : ℝ :=
  longColumnLowerRamp (31 / 96) (65 / 192) (log (p : ℝ) / length)

theorem revisedUpperLongWeight_nonneg (length : ℝ) (p : ℕ) :
    0 ≤ revisedUpperLongWeight length p := by
  unfold revisedUpperLongWeight longColumnLowerRamp
  exact le_min zero_le_one (le_max_left _ _)

theorem revisedUpperLongWeight_le_one (length : ℝ) (p : ℕ) :
    revisedUpperLongWeight length p ≤ 1 :=
  min_le_left _ _

theorem revisedUpperLongWeight_eq_zero {length : ℝ} {p : ℕ} (lengthPositive : 0 < length)
    (primePositive : 0 < p) (short : (p : ℝ) ≤ exp ((31 / 96) * length)) :
    revisedUpperLongWeight length p = 0 := by
  have logarithm := log_le_log (Nat.cast_pos.mpr primePositive) short
  rw [log_exp] at logarithm
  have before := (div_le_iff₀ lengthPositive).mpr logarithm
  unfold revisedUpperLongWeight longColumnLowerRamp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr before) (by norm_num))]
  exact min_eq_right zero_le_one

private theorem revisedUpperMark_nonneg (length : ℝ) (p : ℕ) :
    0 ≤ centralOrdinaryComplementMark length p := by
  unfold centralOrdinaryComplementMark
  have below := revisedUpperLongWeight_le_one length p
  unfold revisedUpperLongWeight at below
  split <;> linarith

private theorem revisedUpperSquare_nonneg (length : ℝ) (p : ℕ) :
    0 ≤ centralOrdinaryComplementSquare length p := by
  unfold centralOrdinaryComplementSquare
  split <;> norm_num

private theorem revisedUpperMark_ge_half {length : ℝ} {p : ℕ} (lengthPositive : 0 < length)
    (primePositive : 0 < p) (short : (p : ℝ) ≤ exp ((31 / 96) * length)) :
    (1 / 2 : ℝ) ≤ centralOrdinaryComplementMark length p := by
  have vanishes := revisedUpperLongWeight_eq_zero lengthPositive primePositive short
  unfold revisedUpperLongWeight at vanishes
  unfold centralOrdinaryComplementMark
  rw [vanishes]
  split <;> norm_num

/-- Ordinary coefficient after both prime marks and the square deduction. -/
def revisedUpperPointScore (length : ℝ) (m : ℕ) : ℝ :=
  1 - (∑ p ∈ m.primeFactors, centralOrdinaryComplementMark length p) -
    ∑ p ∈ m.primeFactors.filter (fun p => p * p ∣ m), centralOrdinaryComplementSquare length p

theorem revisedUpperPointScore_le_one (length : ℝ) (m : ℕ) :
    revisedUpperPointScore length m ≤ 1 := by
  have marks := sum_nonneg (s := m.primeFactors) (fun p _ => revisedUpperMark_nonneg length p)
  have squares := sum_nonneg (s := m.primeFactors.filter (fun p => p * p ∣ m))
    (fun p _ => revisedUpperSquare_nonneg length p)
  unfold revisedUpperPointScore
  linarith only [marks, squares]

private theorem revisedUpperPointScore_nonpos_of_square {length : ℝ} {m : ℕ}
    (lengthPositive : 0 < length) (positive : 0 < m) (repeated : ¬ Squarefree m) :
    revisedUpperPointScore length m ≤ 0 := by
  rw [Nat.squarefree_iff_prime_squarefree] at repeated
  push Not at repeated
  obtain ⟨p, prime, divides⟩ := repeated
  have member : p ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime, (dvd_mul_right p p).trans divides, positive.ne'⟩
  have squareMember : p ∈ m.primeFactors.filter (fun q => q * q ∣ m) :=
    mem_filter.mpr ⟨member, divides⟩
  have markBound := single_le_sum (s := m.primeFactors)
    (fun q _ => revisedUpperMark_nonneg length q) member
  have squareBound := single_le_sum (s := m.primeFactors.filter (fun q => q * q ∣ m))
    (fun q _ => revisedUpperSquare_nonneg length q) squareMember
  unfold revisedUpperPointScore centralOrdinaryComplementSquare at *
  by_cases short : (p : ℝ) ≤ exp ((31 / 96) * length)
  · rw [ite_eq_left short] at squareBound
    linarith only [markBound, squareBound, revisedUpperMark_ge_half lengthPositive prime.pos short]
  · rw [ite_eq_right short] at squareBound
    linarith only [markBound, squareBound, revisedUpperMark_nonneg length p]

private theorem revisedUpperPointScore_nonpos_of_small {length : ℝ} {m p : ℕ}
    (lengthPositive : 0 < length) (member : p ∈ m.primeFactors)
    (small : (p : ℝ) ≤ exp ((3 / 32) * length)) : revisedUpperPointScore length m ≤ 0 := by
  have short : (p : ℝ) ≤ exp ((31 / 96) * length) :=
    small.trans (exp_le_exp.mpr (by linarith only [lengthPositive]))
  have zero := revisedUpperLongWeight_eq_zero lengthPositive (Nat.prime_of_mem_primeFactors member).pos short
  have mark : centralOrdinaryComplementMark length p = 1 := by
    unfold revisedUpperLongWeight at zero
    norm_num [centralOrdinaryComplementMark, zero, small]
  have marks := single_le_sum (s := m.primeFactors)
    (fun q _ => revisedUpperMark_nonneg length q) member
  have squares := sum_nonneg (s := m.primeFactors.filter (fun q => q * q ∣ m))
    (fun q _ => revisedUpperSquare_nonneg length q)
  unfold revisedUpperPointScore
  linarith only [mark, marks, squares]

/-- If four or more prime factors survive the main cutoff, at least two
of them lie below the start of the long ramp. -/
private theorem revisedUpper_two_short_of_four {N m : ℕ} (lengthLower : 0 < log (N : ℝ))
    (upper : m ≤ N) (squarefree : Squarefree m) (many : 4 ≤ m.primeFactors.card)
    (survives : ∀ p ∈ m.primeFactors, exp ((3 / 32) * log (N : ℝ)) < (p : ℝ)) :
    2 ≤ (m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ exp ((31 / 96) * log (N : ℝ)))).card := by
  let long := m.primeFactors.filter (fun p : ℕ => exp ((31 / 96) * log (N : ℝ)) < (p : ℝ))
  have partition := card_filter_add_card_filter_not (s := m.primeFactors)
    (fun p : ℕ => (p : ℝ) ≤ exp ((31 / 96) * log (N : ℝ)))
  simp only [not_le] at partition
  change _ + long.card = m.primeFactors.card at partition
  by_contra! tooFew
  have longCard : 3 ≤ long.card := by omega
  obtain ⟨three, subsetLong, exactlyThree⟩ := exists_subset_card_eq longCard
  have subsetFactors : three ⊆ m.primeFactors := subsetLong.trans (filter_subset _ _)
  have notExhausted : ¬ m.primeFactors ⊆ three := by
    intro impossible
    have count := card_le_card impossible
    omega
  obtain ⟨extra, member, outside⟩ := not_subset.mp notExhausted
  have fourFactors : insert extra three ⊆ m.primeFactors :=
    insert_subset_iff.mpr ⟨member, subsetFactors⟩
  have threeBound : exp ((31 / 96) * log (N : ℝ)) ^ 3 ≤ ∏ p ∈ three, (p : ℝ) := by
    rw [← exactlyThree, ← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      (fun p hp => (mem_filter.mp (subsetLong hp)).2.le)
  have fourBound : exp ((3 / 32) * log (N : ℝ)) * exp ((31 / 96) * log (N : ℝ)) ^ 3 ≤
      ∏ p ∈ insert extra three, (p : ℝ) := by
    rw [prod_insert outside]
    exact mul_le_mul (survives extra member).le threeBound (by positivity) (by positivity)
  have across := prod_le_prod_of_subset_of_one_le₀ fourFactors
    (fun p _ => Nat.cast_nonneg (α := ℝ) p)
    (fun p hp _ => show (1 : ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
  have fullProduct : (∏ p ∈ m.primeFactors, (p : ℝ)) = (m : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree squarefree]
  rw [fullProduct] at across
  have productBound := fourBound.trans (across.trans (show (m : ℝ) ≤ N by exact_mod_cast upper))
  have NPositive : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower))
  have strict : (N : ℝ) < exp ((3 / 32) * log (N : ℝ)) *
      exp ((31 / 96) * log (N : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    calc
      (N : ℝ) = exp (log (N : ℝ)) := (Real.exp_log NPositive).symm
      _ < _ := Real.exp_lt_exp.mpr (by push_cast; linarith only [lengthLower])
  exact (not_lt_of_ge productBound) strict

private theorem revisedUpperPointScore_nonpos_of_four {N m : ℕ} (lengthLower : 0 < log (N : ℝ))
    (upper : m ≤ N) (squarefree : Squarefree m) (many : 4 ≤ m.primeFactors.card)
    (survives : ∀ p ∈ m.primeFactors, exp ((3 / 32) * log (N : ℝ)) < (p : ℝ)) :
    revisedUpperPointScore (log (N : ℝ)) m ≤ 0 := by
  have atLeastTwo := revisedUpper_two_short_of_four lengthLower upper squarefree many survives
  let short := m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ exp ((31 / 96) * log (N : ℝ)))
  have count : (2 : ℝ) ≤ short.card := by exact_mod_cast atLeastTwo
  have positive : 0 < log (N : ℝ) := by linarith
  have marks : (1 : ℝ) ≤ ∑ p ∈ m.primeFactors, centralOrdinaryComplementMark (log (N : ℝ)) p := by
    calc
      _ ≤ (short.card : ℝ) * (1 / 2) := by linarith only [count]
      _ = ∑ _p ∈ short, (1 / 2 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ short, centralOrdinaryComplementMark (log (N : ℝ)) p :=
        sum_le_sum (fun p member =>
          revisedUpperMark_ge_half positive
            (Nat.prime_of_mem_primeFactors (mem_filter.mp member).1).pos (mem_filter.mp member).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p _ _ => revisedUpperMark_nonneg (log (N : ℝ)) p)
  have squares := sum_nonneg (s := m.primeFactors.filter (fun p => p * p ∣ m))
    (fun p _ => revisedUpperSquare_nonneg (log (N : ℝ)) p)
  unfold revisedUpperPointScore
  linarith only [marks, squares]

/-- The ordered switch on the distinct factors of a squarefree survivor. -/
def revisedUpperTripleCharge (length : ℝ) (m : ℕ) : ℝ :=
  if Squarefree m ∧ m.primeFactors.card = 3 ∧
      ∀ p ∈ m.primeFactors, exp ((3 / 32) * length) < (p : ℝ) then
    (∑ q ∈ m.primeFactors, ∑ r ∈ m.primeFactors, ∑ s ∈ m.primeFactors,
      if q ≠ r ∧ q ≠ s ∧ r ≠ s then
        (1 - revisedUpperLongWeight length q / 3) * revisedUpperLongWeight length r *
          revisedUpperLongWeight length s else 0) / 4
  else 0

theorem revisedUpperTripleCharge_nonneg (length : ℝ) (m : ℕ) : 0 ≤ revisedUpperTripleCharge length m := by
  unfold revisedUpperTripleCharge
  split_ifs with survivor
  · apply div_nonneg _ (by norm_num)
    apply sum_nonneg
    intro q _
    apply sum_nonneg
    intro r _
    apply sum_nonneg
    intro s _
    split_ifs
    · exact mul_nonneg (mul_nonneg (by linarith [revisedUpperLongWeight_le_one length q])
        (revisedUpperLongWeight_nonneg length r)) (revisedUpperLongWeight_nonneg length s)
    · exact le_rfl
  · exact le_rfl

private theorem revisedUpper_three_identity {length : ℝ} {m : ℕ}
    (squarefree : Squarefree m) (three : m.primeFactors.card = 3)
    (survives : ∀ p ∈ m.primeFactors, exp ((3 / 32) * length) < (p : ℝ)) :
    revisedUpperPointScore length m - revisedUpperTripleCharge length m ≤ 0 := by
  obtain ⟨q, qMember⟩ := card_pos.mp (by omega : 0 < m.primeFactors.card)
  have eraseCount : (m.primeFactors.erase q).card = 2 := by rw [card_erase_of_mem qMember, three]
  obtain ⟨r, s, distinct, other⟩ := card_eq_two.mp eraseCount
  have factors := insert_erase qMember
  rw [other] at factors
  have qNotIn : q ∉ ({r, s} : Finset ℕ) := by rw [← other]; simp
  have qneR : q ≠ r := by intro equal; exact qNotIn (by simp [equal])
  have qneS : q ≠ s := by intro equal; exact qNotIn (by simp [equal])
  have qCut := survives q qMember
  have rCut := survives r (by rw [← factors]; simp)
  have sCut := survives s (by rw [← factors]; simp)
  have noSquares : (m.primeFactors.filter (fun p => p * p ∣ m)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p member
    obtain ⟨factor, square⟩ := mem_filter.mp member
    exact Nat.squarefree_iff_prime_squarefree.mp squarefree p (Nat.prime_of_mem_primeFactors factor) square
  have exactIdentity :
      revisedUpperPointScore length m - revisedUpperTripleCharge length m =
        -(((1 - revisedUpperLongWeight length q) *
          (1 - revisedUpperLongWeight length r) * (1 - revisedUpperLongWeight length s)) / 2) := by
    unfold revisedUpperPointScore revisedUpperTripleCharge
    rw [ite_eq_left ⟨squarefree, three, survives⟩, noSquares, sum_empty, sub_zero, ← factors]
    simp [Finset.sum_insert, qNotIn, qneR, qneS, distinct, Ne.symm qneR, Ne.symm qneS,
      Ne.symm distinct, centralOrdinaryComplementMark, qCut.not_ge, rCut.not_ge, sCut.not_ge,
      revisedUpperLongWeight]
    ring
  have sign := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (revisedUpperLongWeight_le_one length q))
      (sub_nonneg.mpr (revisedUpperLongWeight_le_one length r)))
    (sub_nonneg.mpr (revisedUpperLongWeight_le_one length s))
  have divided := div_nonneg sign (by norm_num : (0 : ℝ) ≤ 2)
  rw [exactIdentity]
  exact neg_nonpos.mpr divided

/-- A positive net coefficient must have a squarefree complement with
at most two prime factors. This is the ramp switch in R009. -/
theorem revisedUpperPointScore_sub_triple_le {N m : ℕ} (lengthLower : 0 < log (N : ℝ))
    (positive : 0 < m) (upper : m ≤ N) :
    revisedUpperPointScore (log (N : ℝ)) m - revisedUpperTripleCharge (log (N : ℝ)) m ≤
      if Squarefree m ∧ m.primeFactors.card ≤ 2 then (1 : ℝ) else 0 := by
  let length := log (N : ℝ)
  have lengthPositive : 0 < length := by dsimp [length]; linarith
  have tripleNonnegative := revisedUpperTripleCharge_nonneg length m
  by_cases good : Squarefree m ∧ m.primeFactors.card ≤ 2
  · rw [ite_eq_left good]
    linarith only [revisedUpperPointScore_le_one length m, tripleNonnegative]
  rw [ite_eq_right good]
  by_cases squarefree : Squarefree m
  · by_cases survives : ∀ p ∈ m.primeFactors, exp ((3 / 32) * length) < (p : ℝ)
    · by_cases three : m.primeFactors.card = 3
      · exact revisedUpper_three_identity squarefree three survives
      · have notSmall : ¬ m.primeFactors.card ≤ 2 := fun small => good ⟨squarefree, small⟩
        have bad := revisedUpperPointScore_nonpos_of_four lengthLower upper squarefree (by omega) survives
        linarith only [bad, tripleNonnegative]
    · push Not at survives
      obtain ⟨p, member, small⟩ := survives
      linarith only [revisedUpperPointScore_nonpos_of_small lengthPositive member small, tripleNonnegative]
  · linarith only [revisedUpperPointScore_nonpos_of_square lengthPositive positive squarefree, tripleNonnegative]

/-- Prime inputs surviving the actual moving cutoff, excluding the unit. -/
def siftedPrimeInputs (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ p.Coprime N ∧ 2 ≤ N - p ∧
    ∀ q ∈ (N - p).primeFactors, exp ((3 / 32) * log (N : ℝ)) < (q : ℝ)

def quadraticPrimeWeight (N p : ℕ) : ℝ :=
  log (p : ℝ) * ((p : ℝ) / N) * (1 - (p : ℝ) / N)

def actualOrdinaryScore (N : ℕ) : ℝ :=
  ∑ p ∈ siftedPrimeInputs N, quadraticPrimeWeight N p *
    revisedUpperPointScore (log (N : ℝ)) (N - p)

def actualSwitchedScore (N : ℕ) : ℝ :=
  ∑ p ∈ siftedPrimeInputs N, quadraticPrimeWeight N p *
    revisedUpperTripleCharge (log (N : ℝ)) (N - p)

def HasRepresentation (N : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < N ∧ 2 ≤ N - p ∧
    Squarefree (N - p) ∧ (N - p).primeFactors.card ≤ 2

/-- A strict actual weighted inequality implies the squarefree representation.
This uses the same moving cutoff and ordered switch for every interval. -/
theorem representation_of_actual_scores {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (gap : actualSwitchedScore N < actualOrdinaryScore N) : HasRepresentation N := by
  by_contra absent
  unfold actualSwitchedScore actualOrdinaryScore at gap
  apply (not_le_of_gt gap)
  apply Finset.sum_le_sum
  intro p member
  rcases Finset.mem_filter.mp member with ⟨inRange, prime, _, compound, _⟩
  have below := Finset.mem_range.mp inRange
  have good : ¬ (Squarefree (N - p) ∧ (N - p).primeFactors.card ≤ 2) := by
    intro valid
    exact absent ⟨p, prime, below, compound, valid.1, valid.2⟩
  have comparison := revisedUpperPointScore_sub_triple_le lengthPositive
    (show 0 < N - p by omega) (Nat.sub_le N p)
  rw [if_neg good] at comparison
  have positive : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ratio : (p : ℝ) / N ≤ 1 :=
    (div_le_one positive).mpr (by exact_mod_cast below.le)
  have weight : 0 ≤ quadraticPrimeWeight N p :=
    mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast prime.one_le)) (by positivity))
      (sub_nonneg.mpr ratio)
  exact mul_le_mul_of_nonneg_left (sub_nonpos.mp comparison) weight

#print axioms revisedUpperPointScore_sub_triple_le
#print axioms representation_of_actual_scores

end

end UnifiedSievePilot
