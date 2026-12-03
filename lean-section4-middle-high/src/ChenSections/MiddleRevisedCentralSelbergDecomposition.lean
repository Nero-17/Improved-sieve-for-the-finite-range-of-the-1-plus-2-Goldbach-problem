import ChenSections.MiddleRevisedCentralSelbergPhysical
import ChenSections.MiddleRevisedCentralFrequencyHead
import ChenSections.MiddleRevisedCentralFrequencyConductor
import ChenSections.SharedWindowsPrimeProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace ChenSections.MiddleRevised

open Finset DirichletCharacter SquarefreeCharacters PrimitiveCharacters
open scoped BigOperators Classical

noncomputable section

/-- Two Selberg indices and the subset of their common primes assigned to
nonprincipal local terms. -/
structure UpperSwitchSelbergPair where
  first : ℕ
  second : ℕ
  selected : Finset ℕ

namespace UpperSwitchSelbergPair

def common (pair : UpperSwitchSelbergPair) : Finset ℕ :=
  pair.first.primeFactors ∩ pair.second.primeFactors

def principalPrimes (pair : UpperSwitchSelbergPair) : Finset ℕ :=
  pair.common \ pair.selected

def firstOnly (pair : UpperSwitchSelbergPair) : Finset ℕ :=
  pair.first.primeFactors \ pair.second.primeFactors

def secondOnly (pair : UpperSwitchSelbergPair) : Finset ℕ :=
  pair.second.primeFactors \ pair.first.primeFactors

def activePrimes (pair : UpperSwitchSelbergPair) : Finset ℕ :=
  pair.selected ∪ (pair.firstOnly ∪ pair.secondOnly)

def r (pair : UpperSwitchSelbergPair) : ℕ := ∏ p ∈ pair.principalPrimes, p

def j (pair : UpperSwitchSelbergPair) : ℕ := ∏ p ∈ pair.selected, p

def u (pair : UpperSwitchSelbergPair) : ℕ := ∏ p ∈ pair.firstOnly, p

def v (pair : UpperSwitchSelbergPair) : ℕ := ∏ p ∈ pair.secondOnly, p

def primitiveModulus (pair : UpperSwitchSelbergPair) : ℕ := ∏ p ∈ pair.activePrimes, p

def weight (pair : UpperSwitchSelbergPair) : ℝ :=
  upperSwitchSelbergWeight pair.r * upperSwitchSelbergWeight pair.primitiveModulus *
    ∏ p ∈ pair.selected, (1 - 1 / ((p : ℝ) - 2))

def sign (pair : UpperSwitchSelbergPair) : ℂ :=
  (-1 : ℂ) ^ (pair.selected.card + pair.activePrimes.card)

def IsAdmissible (N : ℕ) (level : ℝ) (pair : UpperSwitchSelbergPair) : Prop :=
  pair.first ∈ upperSwitchSelbergIndices N level ∧
    pair.second ∈ upperSwitchSelbergIndices N level ∧ pair.selected ⊆ pair.common

private theorem exclusive_disjoint (pair : UpperSwitchSelbergPair) :
    Disjoint pair.firstOnly pair.secondOnly := by
  rw [Finset.disjoint_left]
  intro p first second
  simp only [firstOnly, secondOnly, mem_sdiff] at first second
  exact first.2 second.1

private theorem common_exclusive_disjoint (pair : UpperSwitchSelbergPair) :
    Disjoint pair.common (pair.firstOnly ∪ pair.secondOnly) := by
  rw [Finset.disjoint_left]
  intro p shared separate
  simp only [common, firstOnly, secondOnly, mem_inter, mem_union, mem_sdiff] at shared separate
  exact separate.elim (fun h => h.2 shared.2) (fun h => h.2 shared.1)

private theorem active_subset {pair : UpperSwitchSelbergPair}
    (selected : pair.selected ⊆ pair.common) :
    pair.activePrimes ⊆ pair.first.primeFactors ∪ pair.second.primeFactors := by
  intro p member
  rcases mem_union.mp member with shared | other
  · exact mem_union_left _ (mem_inter.mp (selected shared)).1
  · exact (mem_union.mp other).elim
      (fun left => mem_union_left _ (mem_sdiff.mp left).1)
      (fun right => mem_union_right _ (mem_sdiff.mp right).1)

private theorem primeFacts {pair : UpperSwitchSelbergPair} {N p : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level)
    (member : p ∈ pair.first.primeFactors ∪ pair.second.primeFactors) :
    p.Prime ∧ 7 < p ∧ ¬ p ∣ N ∧ (p : ℝ) ≤ level := by
  exact (mem_union.mp member).elim (upperSwitchSelbergIndex_primeFacts admissible.1)
    (upperSwitchSelbergIndex_primeFacts admissible.2.1)

theorem primitiveModulus_eq {pair : UpperSwitchSelbergPair}
    (selected : pair.selected ⊆ pair.common) : pair.primitiveModulus = pair.j * pair.u * pair.v := by
  rw [primitiveModulus, activePrimes, prod_union ((common_exclusive_disjoint pair).mono_left selected),
    prod_union (exclusive_disjoint pair), j, u, v, mul_assoc]

end UpperSwitchSelbergPair

private theorem product_coprime_iff {primes : Finset ℕ} {m : ℕ}
    (prime : ∀ p ∈ primes, p.Prime) :
    m.Coprime (∏ p ∈ primes, p) ↔ ∀ p ∈ primes, ¬ p ∣ m := by
  rw [Nat.coprime_prod_right_iff]
  exact forall_congr' (fun p => forall_congr' fun member =>
    Nat.coprime_comm.trans (prime p member).coprime_iff_not_dvd)

private theorem product_totient {primes : Finset ℕ} (prime : ∀ p ∈ primes, p.Prime) :
    (((∏ p ∈ primes, p : ℕ).totient : ℕ) : ℂ) = ∏ p ∈ primes, ((p : ℂ) - 1) := by
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert p rest outside previous =>
    have head := prime p (mem_insert_self _ _)
    have tail (q : ℕ) (member : q ∈ rest) := prime q (mem_insert_of_mem member)
    have coprime : p.Coprime (∏ q ∈ rest, q) := by
      exact Nat.coprime_prod_right_iff.mpr fun q member =>
        (Nat.coprime_primes head (tail q member)).mpr (fun equal => outside (equal ▸ member))
    rw [prod_insert outside, Nat.totient_mul coprime, Nat.totient_prime head, Nat.cast_mul,
      Nat.cast_sub head.one_le, Nat.cast_one, prod_insert outside, previous tail]

private theorem selberg_difference_dvd {p N m : ℕ} (ordered : m ≤ N) :
    (p : ℤ) ∣ (m : ℤ) - N ↔ p ∣ N - m := by
  rw [← dvd_neg, neg_sub, ← Nat.cast_sub ordered]
  exact Int.natCast_dvd_natCast

private theorem complex_ofReal_ite {condition : Prop} [Decidable condition] (x y : ℝ) :
    ((if condition then x else y : ℝ) : ℂ) = if condition then (x : ℂ) else (y : ℂ) := by
  split_ifs <;> rfl

/-- The exact primitive expansion of the product of the active local Selberg
polynomials, including the zero value at a nonunit. -/
theorem upperSwitchSelbergProduct_eq_primitive {N m : ℕ} (primes : Finset ℕ)
    (ordered : m ≤ N) (prime : ∀ p ∈ primes, p.Prime) (unitN : ∀ p ∈ primes, ¬ p ∣ N) :
    ((∏ p ∈ primes, upperSwitchSelbergB N m p : ℝ) : ℂ) =
      (-1 : ℂ) ^ primes.card *
        ∑ χ ∈ primitiveFamily (∏ p ∈ primes, p), star (χ N) * χ m := by
  by_cases unitM : m.Coprime (∏ p ∈ primes, p)
  · have coprimeN := (product_coprime_iff prime).mpr unitN
    have projector := SharedWindows.primitiveInner_prime_product primes (N : ℤ) (m : ℤ) prime
      (Nat.isCoprime_iff_coprime.mpr coprimeN) (Nat.isCoprime_iff_coprime.mpr unitM)
    rw [primitiveInner] at projector
    simp only [Int.cast_natCast, selberg_difference_dvd ordered] at projector
    have totientNe : (((∏ p ∈ primes, p : ℕ).totient : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (prod_pos fun p member => (prime p member).pos)).ne'
    have characterSum := (div_eq_iff totientNe).mp projector
    rw [Complex.ofReal_prod, characterSum, product_totient prime, ← prod_const, ← prod_mul_distrib,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro p member
    have nonunit := (product_coprime_iff prime).mp unitM p member
    have denominator : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (prime p member).ne_one)
    simp only [upperSwitchSelbergB, ite_eq_right nonunit, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one, complex_ofReal_ite, Complex.ofReal_zero]
    field_simp [denominator]
    ring
  · have someNonunit : ∃ p ∈ primes, p ∣ m := by
      simpa only [product_coprime_iff prime, not_forall, not_not, exists_prop] using unitM
    obtain ⟨p, member, divides⟩ := someNonunit
    rw [prod_eq_zero member (show upperSwitchSelbergB N m p = 0 by simp [upperSwitchSelbergB, divides]),
      Complex.ofReal_zero]
    have nonunit : ¬ IsUnit (m : ZMod (∏ p ∈ primes, p)) :=
      fun h => unitM ((ZMod.isUnit_iff_coprime _ _).mp h)
    symm
    rw [sum_eq_zero (fun χ _ => by rw [MulChar.map_nonunit χ nonunit, mul_zero]), mul_zero]

namespace UpperSwitchSelbergPair

private theorem common_firstOnly (pair : UpperSwitchSelbergPair) :
    pair.common ∪ pair.firstOnly = pair.first.primeFactors := by
  ext p
  simp only [common, firstOnly, mem_union, mem_inter, mem_sdiff]
  tauto

private theorem common_secondOnly (pair : UpperSwitchSelbergPair) :
    pair.common ∪ pair.secondOnly = pair.second.primeFactors := by
  ext p
  simp only [common, secondOnly, mem_union, mem_inter, mem_sdiff]
  tauto

private theorem union_partition (pair : UpperSwitchSelbergPair) :
    pair.common ∪ (pair.firstOnly ∪ pair.secondOnly) = pair.first.primeFactors ∪ pair.second.primeFactors := by
  ext p
  simp only [common, firstOnly, secondOnly, mem_union, mem_inter, mem_sdiff]
  tauto

private theorem principalPrimes_selected_disjoint (pair : UpperSwitchSelbergPair) :
    Disjoint pair.principalPrimes pair.selected := by
  rw [Finset.disjoint_left]
  exact fun _ h => (mem_sdiff.mp h).2

private theorem principalPrimes_union_selected {pair : UpperSwitchSelbergPair}
    (selected : pair.selected ⊆ pair.common) : pair.principalPrimes ∪ pair.selected = pair.common := by
  ext p
  simp only [principalPrimes, mem_union, mem_sdiff]
  constructor
  · exact fun h => h.elim And.left (fun member => selected member)
  · intro h
    by_cases member : p ∈ pair.selected
    · exact Or.inr member
    · exact Or.inl ⟨h, member⟩

theorem factorization {pair : UpperSwitchSelbergPair} {N : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) :
    pair.first = pair.r * pair.j * pair.u ∧ pair.second = pair.r * pair.j * pair.v := by
  have commonProduct : pair.r * pair.j = ∏ p ∈ pair.common, p := by
    rw [r, j, ← prod_union (principalPrimes_selected_disjoint pair),
      principalPrimes_union_selected admissible.2.2]
  constructor
  · rw [commonProduct, u, ← prod_union ((common_exclusive_disjoint pair).mono_right (subset_union_left)),
      common_firstOnly pair, Nat.prod_primeFactors_of_squarefree (mem_upperSwitchSelbergIndices.mp admissible.1).2.2.1]
  · rw [commonProduct, v, ← prod_union ((common_exclusive_disjoint pair).mono_right (subset_union_right)),
      common_secondOnly pair, Nat.prod_primeFactors_of_squarefree (mem_upperSwitchSelbergIndices.mp admissible.2.1).2.2.1]

theorem primitiveModulus_squarefree {pair : UpperSwitchSelbergPair} {N : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) : Squarefree pair.primitiveModulus :=
  SharedWindows.squarefree_prime_product pair.activePrimes
    (fun _ member => (primeFacts admissible (active_subset admissible.2.2 member)).1)

private theorem subproduct_mem_indices {S : Finset ℕ} {N d : ℕ} {level : ℝ}
    (index : d ∈ upperSwitchSelbergIndices N level) (subset : S ⊆ d.primeFactors) :
    (∏ p ∈ S, p) ∈ upperSwitchSelbergIndices N level := by
  obtain ⟨one, bound, squarefree, coprime⟩ := mem_upperSwitchSelbergIndices.mp index
  have productSquarefree := SharedWindows.squarefree_prime_product S
    (fun _ member => Nat.prime_of_mem_primeFactors (subset member))
  have divides : (∏ p ∈ S, p) ∣ d := by
    rw [← Nat.prod_primeFactors_of_squarefree squarefree, ← prod_sdiff subset]
    exact dvd_mul_left _ _
  have positive := Nat.pos_of_ne_zero productSquarefree.ne_zero
  have below : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd one divides
  exact mem_upperSwitchSelbergIndices.mpr ⟨positive, below.trans bound, productSquarefree,
    coprime.of_dvd_left divides⟩

/-- The four factors inherit the original squarefree support, level bound,
and exclusion of the prime factors of 210N. -/
theorem components_mem {pair : UpperSwitchSelbergPair} {N : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) :
    pair.r ∈ upperSwitchSelbergIndices N level ∧ pair.j ∈ upperSwitchSelbergIndices N level ∧
    pair.u ∈ upperSwitchSelbergIndices N level ∧ pair.v ∈ upperSwitchSelbergIndices N level :=
  ⟨subproduct_mem_indices admissible.1
      (fun _ member => (mem_inter.mp (mem_sdiff.mp member).1).1),
    subproduct_mem_indices admissible.1 (fun _ member => (mem_inter.mp (admissible.2.2 member)).1),
    subproduct_mem_indices admissible.1 (fun _ member => (mem_sdiff.mp member).1),
    subproduct_mem_indices admissible.2.1 (fun _ member => (mem_sdiff.mp member).1)⟩

private theorem product_coprime_of_disjoint {S T : Finset ℕ}
    (primeS : ∀ p ∈ S, p.Prime) (primeT : ∀ p ∈ T, p.Prime) (disjoint : Disjoint S T) :
    (∏ p ∈ S, p).Coprime (∏ p ∈ T, p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q member
  apply Nat.Coprime.symm
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact (Nat.coprime_primes (primeT q member) (primeS p hp)).mpr
    (fun equal => Finset.disjoint_left.mp disjoint hp (equal ▸ member))

theorem components_coprime {pair : UpperSwitchSelbergPair} {N : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) :
    pair.r.Coprime pair.j ∧ pair.r.Coprime pair.u ∧ pair.r.Coprime pair.v ∧
      pair.j.Coprime pair.u ∧ pair.j.Coprime pair.v ∧ pair.u.Coprime pair.v := by
  have first (p : ℕ) (member : p ∈ pair.firstOnly) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp member).1
  have second (p : ℕ) (member : p ∈ pair.secondOnly) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp member).1
  have shared (p : ℕ) (member : p ∈ pair.common) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_inter.mp member).1
  have kept (p : ℕ) (member : p ∈ pair.principalPrimes) : p.Prime :=
    shared p (mem_sdiff.mp member).1
  have selected (p : ℕ) (member : p ∈ pair.selected) : p.Prime :=
    shared p (admissible.2.2 member)
  have left := (common_exclusive_disjoint pair).mono_right (subset_union_left)
  have right := (common_exclusive_disjoint pair).mono_right (subset_union_right)
  exact ⟨product_coprime_of_disjoint kept selected (principalPrimes_selected_disjoint pair),
    product_coprime_of_disjoint kept first (left.mono_left sdiff_subset),
    product_coprime_of_disjoint kept second (right.mono_left sdiff_subset),
    product_coprime_of_disjoint selected first (left.mono_left admissible.2.2),
    product_coprime_of_disjoint selected second (right.mono_left admissible.2.2),
    product_coprime_of_disjoint first second (exclusive_disjoint pair)⟩

theorem weight_nonneg {pair : UpperSwitchSelbergPair} {N : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) : 0 ≤ pair.weight := by
  refine mul_nonneg (mul_nonneg (upperSwitchSelbergWeight_nonneg _) (upperSwitchSelbergWeight_nonneg _))
    (prod_nonneg fun p member => ?_)
  have lower : (7 : ℝ) < p := by
    exact_mod_cast (primeFacts admissible (mem_union_left _ (mem_inter.mp (admissible.2.2 member)).1)).2.1
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))

theorem reconstruct_selected {pair : UpperSwitchSelbergPair} {N : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) : pair.j.primeFactors = pair.selected := by
  apply Nat.primeFactors_prod
  intro p member
  exact Nat.prime_of_mem_primeFactors (mem_inter.mp (admissible.2.2 member)).1

private def localWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) - 2)

private def localLinear (N m p : ℕ) : ℝ := localWeight p * upperSwitchSelbergB N m p

private def localCommonPrincipal (m p : ℕ) : ℝ := if p ∣ m then 0 else localWeight p

private def localCommonActive (N m p : ℕ) : ℝ :=
  -(localWeight p * (1 - localWeight p)) * upperSwitchSelbergB N m p

private theorem localWeighted_square {N m p : ℕ} (ordered : m ≤ N) (above : 7 < p) :
    localLinear N m p * localLinear N m p = localCommonActive N m p + localCommonPrincipal m p := by
  by_cases nonunit : p ∣ m
  · simp [localLinear, localCommonActive, localCommonPrincipal, upperSwitchSelbergB, nonunit]
  have twoNot : (p : ℝ) - 2 ≠ 0 := by
    have castAbove : (7 : ℝ) < p := by exact_mod_cast above
    linarith
  simp only [localLinear, localCommonActive, localCommonPrincipal,
    upperSwitchSelbergB_eq_unit N m p ordered, ite_eq_right nonunit]
  rw [← pow_two, mul_pow, upperSwitchSelbergUnitB_sq]
  unfold localWeight
  field_simp [twoNot]
  ring

private theorem weighted_union_product (N m d e : ℕ) :
    upperSwitchSelbergWeight d * upperSwitchSelbergWeight e *
      (∏ p ∈ d.primeFactors ∪ e.primeFactors,
        (if p ∈ d.primeFactors then upperSwitchSelbergB N m p else 1) *
        (if p ∈ e.primeFactors then upperSwitchSelbergB N m p else 1)) =
      ∏ p ∈ d.primeFactors ∪ e.primeFactors,
        (if p ∈ d.primeFactors then localLinear N m p else 1) *
        (if p ∈ e.primeFactors then localLinear N m p else 1) := by
  have first : ((d.primeFactors ∪ e.primeFactors).filter (· ∈ d.primeFactors)) = d.primeFactors := by
    ext p
    simp only [mem_filter, mem_union]
    tauto
  have second : ((d.primeFactors ∪ e.primeFactors).filter (· ∈ e.primeFactors)) = e.primeFactors := by
    ext p
    simp only [mem_filter, mem_union]
    tauto
  calc
    _ = (∏ p ∈ d.primeFactors ∪ e.primeFactors, if p ∈ d.primeFactors then localWeight p else 1) *
        (∏ p ∈ d.primeFactors ∪ e.primeFactors, if p ∈ e.primeFactors then localWeight p else 1) *
        (∏ p ∈ d.primeFactors ∪ e.primeFactors,
          (if p ∈ d.primeFactors then upperSwitchSelbergB N m p else 1) *
          (if p ∈ e.primeFactors then upperSwitchSelbergB N m p else 1)) := by
      rw [← prod_filter, first, ← prod_filter, second]
      rfl
    _ = _ := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p _
      unfold localLinear
      split_ifs <;> ring

private theorem weighted_partition {pair : UpperSwitchSelbergPair} {N m : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) (ordered : m ≤ N) :
    (∏ p ∈ pair.first.primeFactors ∪ pair.second.primeFactors,
      (if p ∈ pair.first.primeFactors then localLinear N m p else 1) *
      (if p ∈ pair.second.primeFactors then localLinear N m p else 1)) =
      (∏ p ∈ pair.common, (localCommonActive N m p + localCommonPrincipal m p)) *
        ∏ p ∈ pair.firstOnly ∪ pair.secondOnly, localLinear N m p := by
  rw [← union_partition pair, prod_union (common_exclusive_disjoint pair)]
  congr 1
  · apply prod_congr rfl
    intro p member
    obtain ⟨first, second⟩ := mem_inter.mp member
    rw [ite_eq_left first, ite_eq_left second]
    exact localWeighted_square ordered (primeFacts admissible (mem_union_left _ first)).2.1
  · apply prod_congr rfl
    intro p member
    rcases mem_union.mp member with first | second
    · obtain ⟨inside, outside⟩ := mem_sdiff.mp first
      simp [inside, outside]
    · obtain ⟨inside, outside⟩ := mem_sdiff.mp second
      simp [inside, outside]

private theorem project_principal_product {pair : UpperSwitchSelbergPair} {m : ℕ} :
    (∏ p ∈ pair.principalPrimes, localCommonPrincipal m p) =
      (if m.Coprime pair.r then 1 else 0 : ℝ) * upperSwitchSelbergWeight pair.r := by
  have prime (p : ℕ) (member : p ∈ pair.principalPrimes) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_inter.mp (mem_sdiff.mp member).1).1
  have factors : pair.r.primeFactors = pair.principalPrimes := Nat.primeFactors_prod prime
  rw [upperSwitchSelbergWeight, factors]
  by_cases coprime : m.Coprime pair.r
  · rw [ite_eq_left coprime, one_mul]
    apply prod_congr rfl
    intro p member
    exact ite_eq_right ((product_coprime_iff prime).mp coprime p member)
  · rw [ite_eq_right coprime, zero_mul]
    have some : ∃ p ∈ pair.principalPrimes, p ∣ m := by
      simpa only [r, product_coprime_iff prime, not_forall, not_not, exists_prop] using coprime
    obtain ⟨p, member, divides⟩ := some
    exact prod_eq_zero member (ite_eq_left divides)

private theorem project_active_product (pair : UpperSwitchSelbergPair) (N m : ℕ) :
    (∏ p ∈ pair.selected, localCommonActive N m p) =
      (-1 : ℝ) ^ pair.selected.card * (∏ p ∈ pair.selected, (1 - localWeight p)) *
        ∏ p ∈ pair.selected, localLinear N m p := by
  rw [← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  unfold localCommonActive localLinear
  ring

private theorem selected_packet {pair : UpperSwitchSelbergPair} {N m : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) :
    (∏ p ∈ pair.selected, localCommonActive N m p) *
      (∏ p ∈ pair.principalPrimes, localCommonPrincipal m p) *
      (∏ p ∈ pair.firstOnly ∪ pair.secondOnly, localLinear N m p) =
      (-1 : ℝ) ^ pair.selected.card * pair.weight * (if m.Coprime pair.r then 1 else 0) *
        ∏ p ∈ pair.activePrimes, upperSwitchSelbergB N m p := by
  have active : (∏ p ∈ pair.selected, localLinear N m p) *
      (∏ p ∈ pair.firstOnly ∪ pair.secondOnly, localLinear N m p) =
      upperSwitchSelbergWeight pair.primitiveModulus *
        ∏ p ∈ pair.activePrimes, upperSwitchSelbergB N m p := by
    rw [← prod_union ((common_exclusive_disjoint pair).mono_left admissible.2.2)]
    change (∏ p ∈ pair.activePrimes, localLinear N m p) = _
    simp only [localLinear, prod_mul_distrib, upperSwitchSelbergWeight,
      show pair.primitiveModulus.primeFactors = pair.activePrimes from Nat.primeFactors_prod
        (fun p member => (primeFacts admissible (active_subset admissible.2.2 member)).1)]
    rfl
  rw [project_active_product, project_principal_product]
  calc
    _ = (-1 : ℝ) ^ pair.selected.card * (∏ p ∈ pair.selected, (1 - localWeight p)) *
        ((if m.Coprime pair.r then 1 else 0) * upperSwitchSelbergWeight pair.r) *
        ((∏ p ∈ pair.selected, localLinear N m p) *
          (∏ p ∈ pair.firstOnly ∪ pair.secondOnly, localLinear N m p)) := by ring
    _ = _ := by
      rw [active, weight]
      simp only [localWeight]
      ring

/-- The signed contribution of one selected common subset, before multiplying
the head polynomial or dividing by the squared denominator. -/
def primitiveTerm (pair : UpperSwitchSelbergPair) (N m : ℕ) : ℂ :=
  pair.sign * (pair.weight : ℂ) * (if m.Coprime pair.r then 1 else 0) *
    ∑ χ ∈ primitiveFamily pair.primitiveModulus, star (χ N) * χ m

theorem pairProduct_eq_primitiveTerms {N m d e : ℕ} {level : ℝ}
    (first : d ∈ upperSwitchSelbergIndices N level) (second : e ∈ upperSwitchSelbergIndices N level)
    (ordered : m ≤ N) :
    (↑(upperSwitchSelbergWeight d * upperSwitchSelbergWeight e *
      (∏ p ∈ d.primeFactors ∪ e.primeFactors,
        (if p ∈ d.primeFactors then upperSwitchSelbergB N m p else 1) *
        (if p ∈ e.primeFactors then upperSwitchSelbergB N m p else 1))) : ℂ) =
      ∑ selected ∈ (d.primeFactors ∩ e.primeFactors).powerset,
        (UpperSwitchSelbergPair.mk d e selected).primitiveTerm N m := by
  let pair : UpperSwitchSelbergPair := ⟨d, e, ∅⟩
  have admissible : pair.IsAdmissible N level := ⟨first, second, empty_subset _⟩
  rw [weighted_union_product, weighted_partition admissible ordered, Finset.prod_add, sum_mul, Complex.ofReal_sum]
  apply sum_congr rfl
  intro selected member
  let packet : UpperSwitchSelbergPair := ⟨d, e, selected⟩
  have packetAdmissible : packet.IsAdmissible N level := ⟨first, second, mem_powerset.mp member⟩
  change (↑((∏ p ∈ packet.selected, localCommonActive N m p) *
    (∏ p ∈ packet.principalPrimes, localCommonPrincipal m p) *
    (∏ p ∈ packet.firstOnly ∪ packet.secondOnly, localLinear N m p)) : ℂ) = packet.primitiveTerm N m
  rw [selected_packet packetAdmissible]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    complex_ofReal_ite, Complex.ofReal_zero]
  have prime (p : ℕ) (contains : p ∈ packet.activePrimes) :=
    primeFacts packetAdmissible (active_subset packetAdmissible.2.2 contains)
  rw [upperSwitchSelbergProduct_eq_primitive packet.activePrimes ordered
    (fun p member => (prime p member).1) (fun p member => (prime p member).2.2.1)]
  unfold primitiveTerm sign primitiveModulus
  rw [pow_add]
  ring

end UpperSwitchSelbergPair

private def selbergPairEmbedding : (Σ _ : ℕ × ℕ, Finset ℕ) ↪ UpperSwitchSelbergPair where
  toFun pair := ⟨pair.1.1, pair.1.2, pair.2⟩
  inj' := by
    rintro ⟨⟨d, e⟩, selected⟩ ⟨⟨d', e'⟩, selected'⟩ equal
    cases equal
    rfl

/-- The finite family of exact pair contributions in the square. -/
def upperSwitchSelbergPairs (N : ℕ) (level : ℝ) : Finset UpperSwitchSelbergPair :=
  (((upperSwitchSelbergIndices N level) ×ˢ (upperSwitchSelbergIndices N level)).sigma
    (fun pair => (pair.1.primeFactors ∩ pair.2.primeFactors).powerset)).map selbergPairEmbedding

theorem mem_upperSwitchSelbergPairs {N : ℕ} {level : ℝ} {pair : UpperSwitchSelbergPair} :
    pair ∈ upperSwitchSelbergPairs N level ↔ pair.IsAdmissible N level := by
  constructor
  · intro member
    obtain ⟨⟨⟨d, e⟩, selected⟩, input, rfl⟩ := mem_map.mp member
    obtain ⟨indices, chosen⟩ := mem_sigma.mp input
    exact ⟨(mem_product.mp indices).1, (mem_product.mp indices).2, mem_powerset.mp chosen⟩
  · intro admissible
    exact mem_map.mpr ⟨⟨(pair.first, pair.second), pair.selected⟩,
      mem_sigma.mpr ⟨mem_product.mpr ⟨admissible.1, admissible.2.1⟩,
        mem_powerset.mpr admissible.2.2⟩, by cases pair; rfl⟩

theorem upperSwitchSelbergPairs_injOn (N : ℕ) (level : ℝ) :
    Set.InjOn (fun pair : UpperSwitchSelbergPair => (pair.r, pair.j, pair.v, pair.u))
      (↑(upperSwitchSelbergPairs N level) : Set UpperSwitchSelbergPair) := by
  intro a aMember b bMember equal
  have admissibleA := mem_upperSwitchSelbergPairs.mp aMember
  have admissibleB := mem_upperSwitchSelbergPairs.mp bMember
  have rEq : a.r = b.r := congrArg Prod.fst equal
  have jEq : a.j = b.j := congrArg (fun value => value.2.1) equal
  have vEq : a.v = b.v := congrArg (fun value => value.2.2.1) equal
  have uEq : a.u = b.u := congrArg (fun value => value.2.2.2) equal
  have selectedEq := congrArg Nat.primeFactors jEq
  rw [UpperSwitchSelbergPair.reconstruct_selected admissibleA,
    UpperSwitchSelbergPair.reconstruct_selected admissibleB] at selectedEq
  have firstEq : a.first = b.first := by
    rw [(UpperSwitchSelbergPair.factorization admissibleA).1,
      (UpperSwitchSelbergPair.factorization admissibleB).1, rEq, jEq, uEq]
  have secondEq : a.second = b.second := by
    rw [(UpperSwitchSelbergPair.factorization admissibleA).2,
      (UpperSwitchSelbergPair.factorization admissibleB).2, rEq, jEq, vEq]
  cases a
  cases b
  simpa only [UpperSwitchSelbergPair.mk.injEq] using And.intro firstEq (And.intro secondEq selectedEq)

theorem upperSwitchSelbergPairs_sum {E : Type*} [AddCommMonoid E] (N : ℕ) (level : ℝ)
    (term : UpperSwitchSelbergPair → E) :
    (∑ pair ∈ upperSwitchSelbergPairs N level, term pair) =
      ∑ d ∈ upperSwitchSelbergIndices N level, ∑ e ∈ upperSwitchSelbergIndices N level,
        ∑ selected ∈ (d.primeFactors ∩ e.primeFactors).powerset, term ⟨d, e, selected⟩ := by
  rw [upperSwitchSelbergPairs, sum_map, sum_sigma, sum_product]
  rfl

/-- The exact expansion of the physical Selberg square on the genuine
primitive families attached to the selected common primes. -/
theorem upperSwitchSelbergSquare_eq_primitiveTerms {N m : ℕ} (level : ℝ) (ordered : m ≤ N) :
    (upperSwitchSelbergSquare N level m : ℂ) =
      (∑ d ∈ upperSwitchSelbergIndices N level, ∑ e ∈ upperSwitchSelbergIndices N level,
        ∑ selected ∈ (d.primeFactors ∩ e.primeFactors).powerset,
          (UpperSwitchSelbergPair.mk d e selected).primitiveTerm N m) /
        (upperSwitchSelbergDenominator N level : ℂ) ^ 2 := by
  rw [upperSwitchSelbergSquare_eq_pairSum]
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun d first => sum_congr rfl fun e second => ?_
  exact UpperSwitchSelbergPair.pairProduct_eq_primitiveTerms first second ordered

/-- The head sign records one minus sign at each nonprincipal local character. -/
def upperSwitchSelbergHeadSign {D : ℕ} (ξ : DirichletCharacter ℂ D) : ℂ :=
  (-1 : ℂ) ^ ξ.conductor.primeFactors.card

def upperSwitchSelbergHeadAverage (D : ℕ) (a b : ℤ) : ℂ :=
  (∑ ξ : DirichletCharacter ℂ D, upperSwitchSelbergHeadSign ξ *
    (star (ξ (a : ZMod D)) * ξ (b : ZMod D))) / (D.totient : ℂ)

@[simp] theorem upperSwitchSelbergHeadSign_one (D : ℕ) [NeZero D] :
    upperSwitchSelbergHeadSign (1 : DirichletCharacter ℂ D) = 1 := by
  simp [upperSwitchSelbergHeadSign, conductor_one]

@[simp] theorem upperSwitchSelbergHeadSign_norm {D : ℕ} (ξ : DirichletCharacter ℂ D) :
    ‖upperSwitchSelbergHeadSign ξ‖ = 1 := by
  simp [upperSwitchSelbergHeadSign, norm_pow]

private theorem headSign_glue {a b : ℕ} [NeZero a] [NeZero b] (coprime : a.Coprime b)
    (ξ : DirichletCharacter ℂ a) (χ : DirichletCharacter ℂ b) :
    upperSwitchSelbergHeadSign (glue a b (ξ, χ)) =
      upperSwitchSelbergHeadSign ξ * upperSwitchSelbergHeadSign χ := by
  have conductors := (coprime.of_dvd_left ξ.conductor_dvd_level).of_dvd_right χ.conductor_dvd_level
  have disjoint : Disjoint ξ.conductor.primeFactors χ.conductor.primeFactors := by
    rw [Finset.disjoint_left]
    intro p first second
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp first
    exact (prime.coprime_iff_not_dvd.mp (conductors.of_dvd_left divides))
      (Nat.dvd_of_mem_primeFactors second)
  unfold upperSwitchSelbergHeadSign
  rw [conductor_glue coprime, Nat.primeFactors_mul ξ.conductor_ne_zero χ.conductor_ne_zero,
    Finset.card_union_of_disjoint disjoint, pow_add]

private theorem headAverage_mul {a b : ℕ} [NeZero a] [NeZero b] (coprime : a.Coprime b) (N m : ℤ)
    (unitN : IsCoprime N ((a * b : ℕ) : ℤ)) (unitM : IsCoprime m ((a * b : ℕ) : ℤ)) :
    upperSwitchSelbergHeadAverage (a * b) N m =
      upperSwitchSelbergHeadAverage a N m * upperSwitchSelbergHeadAverage b N m := by
  have full : (((univ : Finset (DirichletCharacter ℂ a)) ×ˢ (univ : Finset (DirichletCharacter ℂ b))).image
      (glue a b)) = univ := by
    apply eq_univ_of_forall
    intro η
    obtain ⟨pair, rfl⟩ := (glue_bijective coprime).surjective η
    exact mem_image.mpr ⟨pair, mem_product.mpr ⟨mem_univ _, mem_univ _⟩, rfl⟩
  unfold upperSwitchSelbergHeadAverage
  rw [← full, sum_image (fun _ _ _ _ equal => (glue_bijective coprime).injective equal), sum_product,
    Nat.totient_mul coprime, Nat.cast_mul, div_mul_div_comm]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro ξ _
  rw [mul_sum]
  apply sum_congr rfl
  intro χ _
  rw [headSign_glue coprime, glue_apply _ _ N unitN, glue_apply _ _ m unitM, star_mul]
  ring

private theorem headAverage_prime {p : ℕ} [prime : Fact p.Prime] {N m : ℕ}
    (ordered : m ≤ N) (unitN : N.Coprime p) (unitM : m.Coprime p) :
    upperSwitchSelbergHeadAverage p (N : ℤ) (m : ℤ) =
      2 / ((p : ℂ) - 1) - (if p ∣ N - m then 1 else 0) := by
  have headN : IsUnit (N : ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr unitN
  have headM : IsUnit (m : ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr unitM
  have term (ξ : DirichletCharacter ℂ p) :
      upperSwitchSelbergHeadSign ξ * (star (ξ (N : ZMod p)) * ξ (m : ZMod p)) =
        (if ξ = 1 then 2 else 0) - star (ξ (N : ZMod p)) * ξ (m : ZMod p) := by
    by_cases principal : ξ = 1
    · subst ξ
      norm_num [MulChar.one_apply headN, MulChar.one_apply headM]
    · have conductor : ξ.conductor = p := (primitive_iff_nonprincipal ξ).mpr principal
      simp [upperSwitchSelbergHeadSign, conductor, prime.out.primeFactors, principal]
  have count : (∑ ξ : DirichletCharacter ℂ p, if ξ = 1 then (2 : ℂ) else 0) = 2 := by
    rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · simp
    · exact fun ξ _ different => ite_eq_right different
  have ortho := SquarefreeCharacters.allCharactersInner (n := p) (N : ℤ) (m : ℤ)
    (Nat.isCoprime_iff_coprime.mpr unitN)
  rw [familyInner, Nat.totient_prime prime.out, Nat.cast_sub prime.out.one_le, Nat.cast_one] at ortho
  simp only [Int.cast_natCast, selberg_difference_dvd ordered] at ortho
  unfold upperSwitchSelbergHeadAverage
  simp only [Int.cast_natCast, term, sum_sub_distrib, count, sub_div, ortho,
    Nat.totient_prime prime.out, Nat.cast_sub prime.out.one_le, Nat.cast_one]

private theorem headAverage_primes {N m : ℕ} (ordered : m ≤ N) (primes : Finset ℕ)
    (prime : ∀ p ∈ primes, p.Prime)
    (unitN : N.Coprime (∏ p ∈ primes, p)) (unitM : m.Coprime (∏ p ∈ primes, p)) :
    upperSwitchSelbergHeadAverage (∏ p ∈ primes, p) (N : ℤ) (m : ℤ) =
      ∏ p ∈ primes, (2 / ((p : ℂ) - 1) - (if p ∣ N - m then 1 else 0)) := by
  induction primes using Finset.induction_on with
  | empty =>
    have family : (univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
      ext χ
      simp only [mem_univ, mem_singleton, true_iff]
      exact DirichletCharacter.level_one χ
    rw [prod_empty, prod_empty, upperSwitchSelbergHeadAverage, family, sum_singleton]
    have unitN : (N : ZMod 1) = 1 := Subsingleton.elim _ _
    have unitM : (m : ZMod 1) = 1 := Subsingleton.elim _ _
    simp [unitN, unitM]
  | @insert p rest outside previous =>
    have head := prime p (mem_insert_self _ _)
    have tail (q : ℕ) (member : q ∈ rest) := prime q (mem_insert_of_mem member)
    have coprime : p.Coprime (∏ q ∈ rest, q) := Nat.coprime_prod_right_iff.mpr fun q member =>
      (Nat.coprime_primes head (tail q member)).mpr (fun eq => outside (eq ▸ member))
    let : Fact p.Prime := ⟨head⟩
    let : NeZero p := ⟨head.ne_zero⟩
    let : NeZero (∏ q ∈ rest, q) := ⟨(prod_pos fun q member => (tail q member).pos).ne'⟩
    rw [prod_insert outside] at unitN unitM
    obtain ⟨unitNHead, unitNTail⟩ := Nat.coprime_mul_iff_right.mp unitN
    obtain ⟨unitMHead, unitMTail⟩ := Nat.coprime_mul_iff_right.mp unitM
    rw [prod_insert outside, prod_insert outside, headAverage_mul coprime _ _
      (Nat.isCoprime_iff_coprime.mpr unitN) (Nat.isCoprime_iff_coprime.mpr unitM),
      headAverage_prime ordered unitNHead unitMHead, previous tail unitNTail unitMTail]

private def headUnused (N p : ℕ) : ℝ :=
  if p ∣ N then 1 else 2 * upperSwitchSelbergSurvival p - 1

private theorem head_scaled_weight (N : ℕ) {selected : Finset ℕ}
    (member : selected ∈ upperSwitchSelbergHeadPrimes.powerset) :
    (8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N selected =
      (∏ p ∈ selected, if p ∣ N then (0 : ℝ) else 1) *
        ∏ p ∈ upperSwitchSelbergHeadPrimes \ selected, headUnused N p := by
  have scale : (8 * upperSwitchSelbergHeadDensity N) =
      ∏ p ∈ upperSwitchSelbergHeadPrimes, if p ∣ N then (2 : ℝ) else 2 * upperSwitchSelbergSurvival p := by
    rw [upperSwitchSelbergHeadDensity, prod_filter]
    by_cases three : 3 ∣ N <;> by_cases five : 5 ∣ N <;> by_cases seven : 7 ∣ N <;>
      norm_num [upperSwitchSelbergHeadPrimes, upperSwitchSelbergSurvival, three, five, seven, prod_insert]
  rw [scale, commonFrequencyHeadWeight, ← prod_mul_distrib]
  calc
    _ = ∏ p ∈ upperSwitchSelbergHeadPrimes,
        if p ∈ selected then (if p ∣ N then (0 : ℝ) else 1) else headUnused N p := by
      apply prod_congr rfl
      intro p head
      have survivalNe := (upperSwitchSelbergSurvival_pos (upperSwitchSelbergHeadPrimes_facts head).2.1).ne'
      by_cases chosen : p ∈ selected <;> by_cases divides : p ∣ N <;>
        simp [chosen, divides, headUnused] <;> field_simp [survivalNe]
    _ = _ := by
      rw [← prod_sdiff (mem_powerset.mp member), mul_comm]
      congr 1
      · apply prod_congr rfl
        intro p chosen
        simp [chosen]
      · apply prod_congr rfl
        intro p other
        simp [(mem_sdiff.mp other).2]

private theorem head_mixture_product (N : ℕ) (value : ℕ → ℂ) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N selected : ℝ) : ℂ) *
        ∏ p ∈ selected, value p) =
      ∏ p ∈ upperSwitchSelbergHeadPrimes, ((if p ∣ N then 0 else value p) + (headUnused N p : ℂ)) := by
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro selected member
  rw [head_scaled_weight N member, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod, mul_right_comm,
    ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro p _
  by_cases divides : p ∣ N <;> simp [divides]

private theorem head_scaled_zero {N p : ℕ} {selected : Finset ℕ}
    (member : selected ∈ upperSwitchSelbergHeadPrimes.powerset) (chosen : p ∈ selected)
    (divides : p ∣ N) : (8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N selected = 0 := by
  rw [head_scaled_weight N member]
  rw [prod_eq_zero (f := fun p => if p ∣ N then (0 : ℝ) else 1) chosen (ite_eq_left divides), zero_mul]

/-- The physical head indicator is the exact signed sum of the full head
character averages and the positive head weights used in the conductor bounds. -/
theorem upperSwitchSelbergHeadIndicator_eq_headAverages {N m : ℕ} (ordered : m ≤ N)
    (unitM : m.Coprime 105) :
    (upperSwitchSelbergHeadIndicator N m : ℂ) =
      ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
        (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N selected : ℝ) : ℂ) *
          upperSwitchSelbergHeadAverage (commonFrequencyHeadModulus selected) (N : ℤ) (m : ℤ) := by
  let value (p : ℕ) : ℂ := 2 / ((p : ℂ) - 1) - (if p ∣ N - m then 1 else 0)
  calc
    _ = ∏ p ∈ upperSwitchSelbergHeadPrimes, ((if p ∣ N then 0 else value p) + (headUnused N p : ℂ)) := by
      rw [upperSwitchSelbergHeadIndicator, prod_filter, Complex.ofReal_prod]
      apply prod_congr rfl
      intro p head
      by_cases divides : p ∣ N
      · simp [divides, headUnused]
      · simp only [divides, not_false_eq_true, ite_true, ite_false, headUnused, value, complex_ofReal_ite,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
          upperSwitchSelbergSurvival, Complex.ofReal_div, Complex.ofReal_natCast]
        split_ifs <;> ring
    _ = _ := by
      rw [← head_mixture_product]
      apply sum_congr rfl
      intro selected member
      have prime (p : ℕ) (chosen : p ∈ selected) : p.Prime :=
        (upperSwitchSelbergHeadPrimes_facts (mem_powerset.mp member chosen)).1
      by_cases unitN : N.Coprime (commonFrequencyHeadModulus selected)
      · rw [commonFrequencyHeadModulus, headAverage_primes ordered selected prime unitN
          (unitM.of_dvd_right (commonFrequency_head_modulus_dvd member))]
      · have some : ∃ p ∈ selected, p ∣ N := by
          simpa only [commonFrequencyHeadModulus, product_coprime_iff prime, not_forall, not_not, exists_prop]
            using unitN
        obtain ⟨p, chosen, divides⟩ := some
        rw [head_scaled_zero member chosen divides, Complex.ofReal_zero, zero_mul, zero_mul]

/-- The principal terms across the full head averages recombine to the
original head density. -/
theorem upperSwitchSelbergHeadPrincipal_sum (N : ℕ) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N selected : ℝ) : ℂ) /
        ((commonFrequencyHeadModulus selected).totient : ℂ)) =
      (upperSwitchSelbergHeadDensity N : ℂ) := by
  calc
    _ = ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
        (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N selected : ℝ) : ℂ) *
          ∏ p ∈ selected, 1 / ((p : ℂ) - 1) := by
      apply sum_congr rfl
      intro selected member
      have prime (p : ℕ) (chosen : p ∈ selected) :=
        (upperSwitchSelbergHeadPrimes_facts (mem_powerset.mp member chosen)).1
      rw [commonFrequencyHeadModulus, product_totient prime, div_eq_mul_inv, ← prod_inv_distrib]
      simp only [one_div]
    _ = _ := by
      rw [head_mixture_product, upperSwitchSelbergHeadDensity, prod_filter, Complex.ofReal_prod]
      apply prod_congr rfl
      intro p _
      by_cases divides : p ∣ N
      · simp [divides, headUnused]
      · simp [divides, headUnused, upperSwitchSelbergSurvival]
        ring

abbrev UpperSwitchSelbergCharacters (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) :=
  DirichletCharacter ℂ (commonFrequencyHeadModulus selected) × DirichletCharacter ℂ pair.primitiveModulus

def upperSwitchSelbergCharacterFamily (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) :
    Finset (UpperSwitchSelbergCharacters selected pair) := univ ×ˢ primitiveFamily pair.primitiveModulus

def upperSwitchSelbergGluedCharacter {selected : Finset ℕ} {pair : UpperSwitchSelbergPair}
    (characters : UpperSwitchSelbergCharacters selected pair) :
    DirichletCharacter ℂ (commonFrequencyHeadModulus selected * pair.primitiveModulus) :=
  glue (commonFrequencyHeadModulus selected) pair.primitiveModulus characters

private theorem selberg_glue_apply_nat {D f n : ℕ}
    (ξ : DirichletCharacter ℂ D) (χ : DirichletCharacter ℂ f) :
    glue D f (ξ, χ) (n : ZMod (D * f)) = ξ (n : ZMod D) * χ (n : ZMod f) := by
  by_cases coprime : n.Coprime (D * f)
  · simpa only [Int.cast_natCast] using glue_apply ξ χ (n : ℤ) (Nat.isCoprime_iff_coprime.mpr coprime)
  · have notUnit := fun (h : IsUnit (n : ZMod (D * f))) =>
      coprime ((ZMod.isUnit_iff_coprime _ _).mp h)
    rw [(glue D f (ξ, χ)).map_nonunit notUnit]
    by_cases left : n.Coprime D
    · have rightNotUnit : ¬ IsUnit (n : ZMod f) := fun h =>
        coprime (Nat.coprime_mul_iff_right.mpr ⟨left, (ZMod.isUnit_iff_coprime _ _).mp h⟩)
      rw [χ.map_nonunit rightNotUnit, mul_zero]
    · have leftNotUnit : ¬ IsUnit (n : ZMod D) := fun h => left ((ZMod.isUnit_iff_coprime _ _).mp h)
      rw [ξ.map_nonunit leftNotUnit, zero_mul]

theorem upperSwitchSelbergGluedCharacter_apply {selected : Finset ℕ} {pair : UpperSwitchSelbergPair}
    (characters : UpperSwitchSelbergCharacters selected pair) (n : ℕ) :
    upperSwitchSelbergGluedCharacter characters n = characters.1 n * characters.2 n :=
  selberg_glue_apply_nat characters.1 characters.2

theorem upperSwitchSelbergHeadPrimitive_coprime {N : ℕ} {level : ℝ} {selected : Finset ℕ}
    {pair : UpperSwitchSelbergPair} (selectedMember : selected ∈ upperSwitchSelbergHeadPrimes.powerset)
    (pairMember : pair ∈ upperSwitchSelbergPairs N level) :
    (commonFrequencyHeadModulus selected).Coprime pair.primitiveModulus := by
  have admissible := mem_upperSwitchSelbergPairs.mp pairMember
  apply UpperSwitchSelbergPair.product_coprime_of_disjoint
  · exact fun p member => (upperSwitchSelbergHeadPrimes_facts (mem_powerset.mp selectedMember member)).1
  · exact fun p member =>
      (UpperSwitchSelbergPair.primeFacts admissible (UpperSwitchSelbergPair.active_subset admissible.2.2 member)).1
  · rw [Finset.disjoint_left]
    intro p first second
    exact (not_lt_of_ge (upperSwitchSelbergHeadPrimes_facts (mem_powerset.mp selectedMember first)).2.2)
      (UpperSwitchSelbergPair.primeFacts admissible (UpperSwitchSelbergPair.active_subset admissible.2.2 second)).2.1

theorem upperSwitchSelbergGluedCharacter_conductor {N : ℕ} {level : ℝ} {selected : Finset ℕ}
    {pair : UpperSwitchSelbergPair} (selectedMember : selected ∈ upperSwitchSelbergHeadPrimes.powerset)
    (pairMember : pair ∈ upperSwitchSelbergPairs N level)
    {characters : UpperSwitchSelbergCharacters selected pair}
    (characterMember : characters ∈ upperSwitchSelbergCharacterFamily selected pair) :
    (upperSwitchSelbergGluedCharacter characters).conductor = characters.1.conductor * (pair.j * pair.u * pair.v) := by
  have admissible := mem_upperSwitchSelbergPairs.mp pairMember
  have coprime := upperSwitchSelbergHeadPrimitive_coprime selectedMember pairMember
  let : NeZero (commonFrequencyHeadModulus selected) := ⟨(commonFrequency_head_modulus_pos selectedMember).ne'⟩
  let : NeZero pair.primitiveModulus := ⟨(UpperSwitchSelbergPair.primitiveModulus_squarefree admissible).ne_zero⟩
  have primitive : characters.2.IsPrimitive := by
    have member := (mem_product.mp characterMember).2
    simpa [primitiveFamily] using member
  unfold upperSwitchSelbergGluedCharacter
  rw [conductor_glue coprime, show characters.2.conductor = pair.primitiveModulus from primitive]
  exact congrArg (fun f => characters.1.conductor * f)
    (UpperSwitchSelbergPair.primitiveModulus_eq admissible.2.2)

/-- The phase of the coefficient depends on N and the characters. Its
absolute value is bounded by one. -/
def upperSwitchSelbergSpectralPhase (N : ℕ) {selected : Finset ℕ} {pair : UpperSwitchSelbergPair}
    (characters : UpperSwitchSelbergCharacters selected pair) : ℂ :=
  pair.sign * upperSwitchSelbergHeadSign characters.1 * star (upperSwitchSelbergGluedCharacter characters N)

theorem upperSwitchSelbergSpectralPhase_norm_le (N : ℕ) {selected : Finset ℕ} {pair : UpperSwitchSelbergPair}
    (characters : UpperSwitchSelbergCharacters selected pair) :
    ‖upperSwitchSelbergSpectralPhase N characters‖ ≤ 1 := by
  simpa [upperSwitchSelbergSpectralPhase, UpperSwitchSelbergPair.sign, norm_mul, norm_pow] using
    (upperSwitchSelbergGluedCharacter characters).norm_le_one (N : ZMod _)

def upperSwitchSelbergSpectralBlock (N m : ℕ) (selected : Finset ℕ) (pair : UpperSwitchSelbergPair)
    (family : Finset (UpperSwitchSelbergCharacters selected pair)) : ℂ :=
  (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N selected : ℝ) : ℂ) /
      ((commonFrequencyHeadModulus selected).totient : ℂ) * (pair.weight : ℂ) *
    ∑ characters ∈ family, upperSwitchSelbergSpectralPhase N characters *
      upperSwitchSelbergGluedCharacter characters m * (if m.Coprime pair.r then 1 else 0)

private theorem spectralBlock_full (N m : ℕ) (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) :
    upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergCharacterFamily selected pair) =
      (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N selected : ℝ) : ℂ) *
        upperSwitchSelbergHeadAverage (commonFrequencyHeadModulus selected) (N : ℤ) (m : ℤ) *
        pair.primitiveTerm N m := by
  unfold upperSwitchSelbergSpectralBlock upperSwitchSelbergCharacterFamily upperSwitchSelbergSpectralPhase
    upperSwitchSelbergHeadAverage UpperSwitchSelbergPair.primitiveTerm
  simp only [sum_product, upperSwitchSelbergGluedCharacter_apply, Int.cast_natCast, star_mul]
  simp_rw [div_eq_mul_inv, mul_sum, sum_mul]
  simp_rw [mul_sum, sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro ξ _
  apply sum_congr rfl
  intro χ _
  ring

/-- The exact switched physical coefficient, expanded into full head
characters and genuine primitive characters at the active tail level. -/
theorem upperSwitchSelbergPhysicalCoefficient_eq_spectralSum {N m : ℕ} (level : ℝ)
    (ordered : m ≤ N) (headUnit : m.Coprime 105) :
    (↑(upperSwitchSelbergHeadIndicator N m * upperSwitchSelbergSquare N level m) : ℂ) =
      (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergPairs N level,
        upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergCharacterFamily selected pair)) /
        (upperSwitchSelbergDenominator N level : ℂ) ^ 2 := by
  rw [Complex.ofReal_mul, upperSwitchSelbergHeadIndicator_eq_headAverages ordered headUnit,
    upperSwitchSelbergSquare_eq_primitiveTerms level ordered,
    ← upperSwitchSelbergPairs_sum N level (fun pair => pair.primitiveTerm N m),
    ← mul_div_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro selected _
  rw [mul_sum]
  exact sum_congr rfl fun pair _ => (spectralBlock_full N m selected pair).symm

namespace UpperSwitchSelbergPair

theorem primitiveModulus_eq_one_iff {pair : UpperSwitchSelbergPair} {N : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) :
    pair.primitiveModulus = 1 ↔ pair.first = pair.second ∧ pair.selected = ∅ := by
  constructor
  · intro levelOne
    have activeEmpty : pair.activePrimes = ∅ := by
      rw [← Nat.primeFactors_prod (fun p member =>
        (primeFacts admissible (active_subset admissible.2.2 member)).1)]
      change pair.primitiveModulus.primeFactors = _
      simp [levelOne]
    have empty (p : ℕ) : p ∉ pair.activePrimes := by simp [activeEmpty]
    have sameFactors : pair.first.primeFactors = pair.second.primeFactors := by
      ext p
      constructor
      · intro first
        by_contra absent
        exact empty p (mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨first, absent⟩)))
      · intro second
        by_contra absent
        exact empty p (mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨second, absent⟩)))
    have same : pair.first = pair.second := by
      rw [← Nat.prod_primeFactors_of_squarefree (mem_upperSwitchSelbergIndices.mp admissible.1).2.2.1,
        sameFactors, Nat.prod_primeFactors_of_squarefree (mem_upperSwitchSelbergIndices.mp admissible.2.1).2.2.1]
    refine ⟨same, ?_⟩
    ext p
    simp only [notMem_empty, iff_false]
    exact fun member => empty p (mem_union_left _ member)
  · rcases pair with ⟨d, e, selected⟩
    change d = e ∧ selected = ∅ → _
    rintro ⟨rfl, rfl⟩
    simp [primitiveModulus, activePrimes, firstOnly, secondOnly]

private theorem principal_shape {pair : UpperSwitchSelbergPair} {N : ℕ} {level : ℝ}
    (admissible : pair.IsAdmissible N level) (levelOne : pair.primitiveModulus = 1) :
    pair.r = pair.first ∧ pair.sign = 1 ∧ pair.weight = upperSwitchSelbergWeight pair.first := by
  have diagonal := (primitiveModulus_eq_one_iff admissible).mp levelOne
  have squarefree := (mem_upperSwitchSelbergIndices.mp admissible.1).2.2.1
  rcases pair with ⟨d, e, selected⟩
  change d = e ∧ selected = ∅ at diagonal
  change Squarefree d at squarefree
  obtain ⟨rfl, rfl⟩ := diagonal
  simp [r, principalPrimes, common, Nat.prod_primeFactors_of_squarefree squarefree,
    sign, activePrimes, firstOnly, secondOnly, weight, levelOne, upperSwitchSelbergWeight]

end UpperSwitchSelbergPair

private theorem primitiveFamily_one_iff (f : ℕ) [NeZero f] :
    (1 : DirichletCharacter ℂ f) ∈ primitiveFamily f ↔ f = 1 := by
  simp [primitiveFamily, DirichletCharacter.isPrimitive_def, conductor_one, eq_comm]

def upperSwitchSelbergPrincipalCharacters (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) :
    Finset (UpperSwitchSelbergCharacters selected pair) :=
  (upperSwitchSelbergCharacterFamily selected pair).filter (fun characters => characters = (1, 1))

private def selbergPrincipalPairValue (m : ℕ) (pair : UpperSwitchSelbergPair) : ℂ :=
  if pair.primitiveModulus = 1 then
    (upperSwitchSelbergWeight pair.first : ℂ) * (if m.Coprime pair.first then 1 else 0)
  else 0

private theorem spectralBlock_principal {N m : ℕ} {level : ℝ} {selected : Finset ℕ}
    (selectedMember : selected ∈ upperSwitchSelbergHeadPrimes.powerset)
    {pair : UpperSwitchSelbergPair} (pairMember : pair ∈ upperSwitchSelbergPairs N level)
    (headUnit : m.Coprime 105) :
    upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergPrincipalCharacters selected pair) =
      (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N selected : ℝ) : ℂ) /
        ((commonFrequencyHeadModulus selected).totient : ℂ) * selbergPrincipalPairValue m pair := by
  have admissible := mem_upperSwitchSelbergPairs.mp pairMember
  let : NeZero (commonFrequencyHeadModulus selected) := ⟨(commonFrequency_head_modulus_pos selectedMember).ne'⟩
  let : NeZero pair.primitiveModulus := ⟨(UpperSwitchSelbergPair.primitiveModulus_squarefree admissible).ne_zero⟩
  by_cases unitN : N.Coprime (commonFrequencyHeadModulus selected)
  · unfold upperSwitchSelbergSpectralBlock
    by_cases tailOne : pair.primitiveModulus = 1
    · have member : ((1, 1) : UpperSwitchSelbergCharacters selected pair) ∈
          upperSwitchSelbergPrincipalCharacters selected pair := by
        simp [upperSwitchSelbergPrincipalCharacters, upperSwitchSelbergCharacterFamily, primitiveFamily_one_iff,
          tailOne]
      rw [sum_eq_single_of_mem _ member]
      · obtain ⟨mask, phase, weight⟩ := UpperSwitchSelbergPair.principal_shape admissible tailOne
        have unitOnD := headUnit.of_dvd_right (commonFrequency_head_modulus_dvd selectedMember)
        have valueOne (a : ℕ) (unitA : a.Coprime (commonFrequencyHeadModulus selected)) :
            upperSwitchSelbergGluedCharacter (selected := selected) (pair := pair) (1, 1) a = 1 := by
          have unitF : a.Coprime pair.primitiveModulus := by simp [tailOne]
          rw [upperSwitchSelbergGluedCharacter_apply,
            MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr unitA),
            MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr unitF), mul_one]
        simp [tailOne, selbergPrincipalPairValue, upperSwitchSelbergSpectralPhase,
          valueOne N unitN, valueOne m unitOnD, mask, phase, weight]
      · intro characters member other
        simp only [upperSwitchSelbergPrincipalCharacters, mem_filter] at member
        exact (other member.2).elim
    · have empty : upperSwitchSelbergPrincipalCharacters selected pair = ∅ := by
        ext characters
        simp only [upperSwitchSelbergPrincipalCharacters, mem_filter, notMem_empty, iff_false]
        rintro ⟨member, rfl⟩
        exact tailOne ((primitiveFamily_one_iff _).mp (mem_product.mp member).2)
      rw [empty, sum_empty]
      simp [selbergPrincipalPairValue, tailOne]
  · have prime (p : ℕ) (chosen : p ∈ selected) : p.Prime :=
      (upperSwitchSelbergHeadPrimes_facts (mem_powerset.mp selectedMember chosen)).1
    have some : ∃ p ∈ selected, p ∣ N := by
      simpa only [commonFrequencyHeadModulus, product_coprime_iff prime, not_forall, not_not, exists_prop]
        using unitN
    obtain ⟨p, chosen, divides⟩ := some
    simp [upperSwitchSelbergSpectralBlock, head_scaled_zero selectedMember chosen divides]

private theorem principalPairs_sum (N m : ℕ) (level : ℝ) :
    (∑ pair ∈ upperSwitchSelbergPairs N level, selbergPrincipalPairValue m pair) =
      ∑ d ∈ upperSwitchSelbergIndices N level,
        ((if ∀ p ∈ d.primeFactors, ¬ p ∣ m then upperSwitchSelbergWeight d else 0 : ℝ) : ℂ) := by
  rw [upperSwitchSelbergPairs_sum]
  apply sum_congr rfl
  intro d first
  rw [sum_eq_single_of_mem d first]
  · rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · have admissible : (UpperSwitchSelbergPair.mk d d ∅).IsAdmissible N level :=
        ⟨first, first, empty_subset _⟩
      have tailOne := (UpperSwitchSelbergPair.primitiveModulus_eq_one_iff admissible).mpr ⟨rfl, rfl⟩
      have squarefree := (mem_upperSwitchSelbergIndices.mp first).2.2.1
      have mask : m.Coprime d ↔ ∀ p ∈ d.primeFactors, ¬ p ∣ m := by
        simpa only [Nat.prod_primeFactors_of_squarefree squarefree] using
          (product_coprime_iff (m := m) (primes := d.primeFactors) (fun _ => Nat.prime_of_mem_primeFactors))
      rw [selbergPrincipalPairValue, ite_eq_left tailOne]
      change _ * (if m.Coprime d then 1 else 0) = _
      by_cases coprime : m.Coprime d
      · rw [ite_eq_left coprime, ite_eq_left (mask.mp coprime), mul_one]
      · rw [ite_eq_right coprime, ite_eq_right (fun divides => coprime (mask.mpr divides)),
          mul_zero, Complex.ofReal_zero]
    · intro selected chosen different
      have admissible : (UpperSwitchSelbergPair.mk d d selected).IsAdmissible N level :=
        ⟨first, first, mem_powerset.mp chosen⟩
      exact ite_eq_right (fun equal => different ((UpperSwitchSelbergPair.primitiveModulus_eq_one_iff admissible).mp equal).2)
  · intro e second different
    apply sum_eq_zero
    intro selected chosen
    have admissible : (UpperSwitchSelbergPair.mk d e selected).IsAdmissible N level :=
      ⟨first, second, mem_powerset.mp chosen⟩
    exact ite_eq_right (fun equal => different ((UpperSwitchSelbergPair.primitiveModulus_eq_one_iff admissible).mp equal).1.symm)

theorem upperSwitchSelbergSpectralPrincipal_eq {N m : ℕ} (level : ℝ) (headUnit : m.Coprime 105) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergPairs N level,
      upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergPrincipalCharacters selected pair)) /
        (upperSwitchSelbergDenominator N level : ℂ) ^ 2 =
      (upperSwitchSelbergPrincipalCoefficient N level m : ℂ) := by
  have numerator :
      (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergPairs N level,
        upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergPrincipalCharacters selected pair)) =
        (upperSwitchSelbergHeadDensity N : ℂ) *
          (∑ pair ∈ upperSwitchSelbergPairs N level, selbergPrincipalPairValue m pair) := by
    rw [← upperSwitchSelbergHeadPrincipal_sum N, sum_mul]
    apply sum_congr rfl
    intro selected selectedMember
    rw [mul_sum]
    exact sum_congr rfl fun pair pairMember => spectralBlock_principal selectedMember pairMember headUnit
  rw [numerator, principalPairs_sum, upperSwitchSelbergPrincipalCoefficient_eq]
  push_cast
  rfl

/-- Remove precisely the pair that glues to the principal character. -/
def upperSwitchSelbergNonprincipalCharacters (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) :
    Finset (UpperSwitchSelbergCharacters selected pair) :=
  (upperSwitchSelbergCharacterFamily selected pair).filter (fun characters => characters ≠ (1, 1))

theorem upperSwitchSelbergNonprincipalCharacters_conductor_ne_one {N : ℕ} {level : ℝ}
    {selected : Finset ℕ} {pair : UpperSwitchSelbergPair}
    (selectedMember : selected ∈ upperSwitchSelbergHeadPrimes.powerset)
    (pairMember : pair ∈ upperSwitchSelbergPairs N level)
    {characters : UpperSwitchSelbergCharacters selected pair}
    (characterMember : characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair) :
    (upperSwitchSelbergGluedCharacter characters).conductor ≠ 1 := by
  have admissible := mem_upperSwitchSelbergPairs.mp pairMember
  let : NeZero (commonFrequencyHeadModulus selected) := ⟨(commonFrequency_head_modulus_pos selectedMember).ne'⟩
  let : NeZero pair.primitiveModulus := ⟨(UpperSwitchSelbergPair.primitiveModulus_squarefree admissible).ne_zero⟩
  let : NeZero (commonFrequencyHeadModulus selected * pair.primitiveModulus) :=
    ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  simp only [upperSwitchSelbergNonprincipalCharacters, mem_filter] at characterMember
  intro conductorOne
  have principal := (upperSwitchSelbergGluedCharacter characters).eq_one_iff_conductor_eq_one.mpr conductorOne
  apply characterMember.2
  apply (glue_bijective (upperSwitchSelbergHeadPrimitive_coprime selectedMember pairMember)).injective
  exact principal.trans (map_one (glue (commonFrequencyHeadModulus selected) pair.primitiveModulus)).symm

theorem upperSwitchSelbergPhysicalCoefficient_eq_principal_add_nonprincipal {N m : ℕ} (level : ℝ)
    (ordered : m ≤ N) (headUnit : m.Coprime 105) :
    (↑(upperSwitchSelbergHeadIndicator N m * upperSwitchSelbergSquare N level m) : ℂ) =
      (upperSwitchSelbergPrincipalCoefficient N level m : ℂ) +
      (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergPairs N level,
        upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)) /
        (upperSwitchSelbergDenominator N level : ℂ) ^ 2 := by
  have split (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) :
      upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergCharacterFamily selected pair) =
        upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergPrincipalCharacters selected pair) +
        upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergNonprincipalCharacters selected pair) := by
    unfold upperSwitchSelbergSpectralBlock upperSwitchSelbergPrincipalCharacters
      upperSwitchSelbergNonprincipalCharacters
    rw [← mul_add, sum_filter_add_sum_filter_not]
  rw [upperSwitchSelbergPhysicalCoefficient_eq_spectralSum level ordered headUnit]
  simp only [split, sum_add_distrib, add_div, upperSwitchSelbergSpectralPrincipal_eq level headUnit]

def upperSwitchSelbergBelowCut (length : ℝ) (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) : Prop :=
  (pair.u : ℝ) * Real.sqrt ((commonFrequencyHeadModulus selected * pair.j * pair.v : ℕ) : ℝ) ≤
    commonFrequencyCut length

def upperSwitchSelbergLowPairs (N : ℕ) (length : ℝ) (selected : Finset ℕ) :
    Finset UpperSwitchSelbergPair :=
  (upperSwitchSelbergPairs N (upperSwitchSelbergLevel length)).filter (upperSwitchSelbergBelowCut length selected)

def upperSwitchSelbergHighPairs (N : ℕ) (length : ℝ) (selected : Finset ℕ) :
    Finset UpperSwitchSelbergPair :=
  (upperSwitchSelbergPairs N (upperSwitchSelbergLevel length)).filter
    (fun pair => ¬ upperSwitchSelbergBelowCut length selected pair)

theorem upperSwitchSelbergLowPairs_mem {N : ℕ} {length : ℝ} {selected : Finset ℕ} {pair : UpperSwitchSelbergPair} :
    pair ∈ upperSwitchSelbergLowPairs N length selected ↔
      pair.IsAdmissible N (upperSwitchSelbergLevel length) ∧ upperSwitchSelbergBelowCut length selected pair := by
  rw [upperSwitchSelbergLowPairs, mem_filter, mem_upperSwitchSelbergPairs]

theorem upperSwitchSelbergHighPairs_mem {N : ℕ} {length : ℝ} {selected : Finset ℕ} {pair : UpperSwitchSelbergPair} :
    pair ∈ upperSwitchSelbergHighPairs N length selected ↔
      pair.IsAdmissible N (upperSwitchSelbergLevel length) ∧
        commonFrequencyCut length <
          (pair.u : ℝ) * Real.sqrt ((commonFrequencyHeadModulus selected * pair.j * pair.v : ℕ) : ℝ) := by
  rw [upperSwitchSelbergHighPairs, mem_filter, mem_upperSwitchSelbergPairs, upperSwitchSelbergBelowCut, not_le]

/-- The principal tail mask deletes short primes dividing r. Both long
primes are larger than the original Selberg level. -/
theorem upperSwitchSelbergPrincipalMask_product_iff {N q p t : ℕ} {level : ℝ}
    {pair : UpperSwitchSelbergPair} (admissible : pair.IsAdmissible N level)
    (firstPrime : p.Prime) (secondPrime : t.Prime) (firstLarge : level < (p : ℝ))
    (secondLarge : level < (t : ℝ)) :
    (q * p * t).Coprime pair.r ↔ q.Coprime pair.r := by
  obtain ⟨positive, below, _, _⟩ :=
    mem_upperSwitchSelbergIndices.mp (UpperSwitchSelbergPair.components_mem admissible).1
  have coprime {n : ℕ} (prime : n.Prime) (large : level < (n : ℝ)) : n.Coprime pair.r := by
    apply prime.coprime_iff_not_dvd.mpr
    intro divides
    have bounded : (n : ℝ) ≤ pair.r := by exact_mod_cast Nat.le_of_dvd positive divides
    exact (not_lt_of_ge (bounded.trans below)) large
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
  exact ⟨fun h => h.1.1, fun h => ⟨⟨h, coprime firstPrime firstLarge⟩, coprime secondPrime secondLarge⟩⟩

/-- The physical nonprincipal part splits at the R009 conductor cut, retaining
the same exact signed coefficients on both ranges. -/
theorem upperSwitchSelbergPhysicalCoefficient_eq_principal_low_high {N m : ℕ} (length : ℝ)
    (ordered : m ≤ N) (headUnit : m.Coprime 105) :
    (↑(upperSwitchSelbergHeadIndicator N m * upperSwitchSelbergSquare N (upperSwitchSelbergLevel length) m) : ℂ) =
      (upperSwitchSelbergPrincipalCoefficient N (upperSwitchSelbergLevel length) m : ℂ) +
        ((∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergLowPairs N length selected,
            upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)) +
          ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergHighPairs N length selected,
            upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)) /
          (upperSwitchSelbergDenominator N (upperSwitchSelbergLevel length) : ℂ) ^ 2 := by
  have split (selected : Finset ℕ) :
      (∑ pair ∈ upperSwitchSelbergPairs N (upperSwitchSelbergLevel length),
        upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)) =
        (∑ pair ∈ upperSwitchSelbergLowPairs N length selected,
          upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)) +
          ∑ pair ∈ upperSwitchSelbergHighPairs N length selected,
            upperSwitchSelbergSpectralBlock N m selected pair (upperSwitchSelbergNonprincipalCharacters selected pair) := by
    symm
    exact sum_filter_add_sum_filter_not _ _ _
  rw [upperSwitchSelbergPhysicalCoefficient_eq_principal_add_nonprincipal _ ordered headUnit]
  simp only [split, sum_add_distrib]

/-- The nonnegative coefficient outside the complex Dirichlet-character sum,
including the head average. -/
def upperSwitchSelbergSpectralAmplitude (N : ℕ) (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) : ℝ :=
  (8 * upperSwitchSelbergHeadDensity N * commonFrequencyHeadWeight N selected) /
      ((commonFrequencyHeadModulus selected).totient : ℝ) * pair.weight

def upperSwitchSelbergSpectralBlockValue (N : ℕ) (selected : Finset ℕ) (pair : UpperSwitchSelbergPair)
    (family : Finset (UpperSwitchSelbergCharacters selected pair))
    (value : DirichletCharacter ℂ (commonFrequencyHeadModulus selected * pair.primitiveModulus) → ℂ) : ℂ :=
  (upperSwitchSelbergSpectralAmplitude N selected pair : ℂ) *
    ∑ characters ∈ family, upperSwitchSelbergSpectralPhase N characters *
      value (upperSwitchSelbergGluedCharacter characters)

theorem upperSwitchSelbergSpectralBlockValue_norm_le {N : ℕ} {level : ℝ}
    (selected : Finset ℕ) {pair : UpperSwitchSelbergPair} (admissible : pair.IsAdmissible N level)
    (family : Finset (UpperSwitchSelbergCharacters selected pair))
    (value : DirichletCharacter ℂ (commonFrequencyHeadModulus selected * pair.primitiveModulus) → ℂ) :
    ‖upperSwitchSelbergSpectralBlockValue N selected pair family value‖ ≤
      upperSwitchSelbergSpectralAmplitude N selected pair *
        ∑ characters ∈ family, ‖value (upperSwitchSelbergGluedCharacter characters)‖ := by
  have nonnegative : 0 ≤ upperSwitchSelbergSpectralAmplitude N selected pair := by
    exact mul_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (upperSwitchSelbergHeadDensity_pos N).le)
        (commonFrequency_head_weight_nonneg N selected))
      (Nat.cast_nonneg _)) (UpperSwitchSelbergPair.weight_nonneg admissible)
  unfold upperSwitchSelbergSpectralBlockValue
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonnegative]
  apply mul_le_mul_of_nonneg_left _ nonnegative
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro characters _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (upperSwitchSelbergSpectralPhase_norm_le N characters)

private theorem spectralBlock_sum {ι : Type*} (N : ℕ) (selected : Finset ℕ)
    (pair : UpperSwitchSelbergPair) (family : Finset (UpperSwitchSelbergCharacters selected pair))
    (points : Finset ι) (product : ι → ℕ) (weight : ι → ℂ) :
    (∑ i ∈ points, weight i * upperSwitchSelbergSpectralBlock N (product i) selected pair family) =
      upperSwitchSelbergSpectralBlockValue N selected pair family (fun η =>
        ∑ i ∈ points, weight i * η (product i) * (if (product i).Coprime pair.r then 1 else 0)) := by
  unfold upperSwitchSelbergSpectralBlock upperSwitchSelbergSpectralBlockValue upperSwitchSelbergSpectralAmplitude
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro characters _
  apply sum_congr rfl
  intro i _
  ring

/-- Apply the exact physical decomposition to finite prime weights. The
character sum is taken with the original signed coefficient and with one
coprimality mask on the product of the prime columns. -/
theorem upperSwitchSelbergWeightedSum_eq_principal_low_high {ι : Type*} {N : ℕ} (length : ℝ)
    (points : Finset ι) (product : ι → ℕ) (weight : ι → ℂ)
    (support : ∀ i ∈ points, weight i ≠ 0 → product i ≤ N ∧ (product i).Coprime 105) :
    (∑ i ∈ points, weight i *
      (↑(upperSwitchSelbergHeadIndicator N (product i) *
        upperSwitchSelbergSquare N (upperSwitchSelbergLevel length) (product i)) : ℂ)) =
      (∑ i ∈ points, weight i *
        (upperSwitchSelbergPrincipalCoefficient N (upperSwitchSelbergLevel length) (product i) : ℂ)) +
      (((∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergLowPairs N length selected,
        upperSwitchSelbergSpectralBlockValue N selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
          (fun η => ∑ i ∈ points, weight i * η (product i) * (if (product i).Coprime pair.r then 1 else 0))) +
          ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergHighPairs N length selected,
            upperSwitchSelbergSpectralBlockValue N selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
              (fun η => ∑ i ∈ points, weight i * η (product i) * (if (product i).Coprime pair.r then 1 else 0))) /
        (upperSwitchSelbergDenominator N (upperSwitchSelbergLevel length) : ℂ) ^ 2) := by
  let short := upperSwitchSelbergLevel length
  let row (i : ι) (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) : ℂ :=
    upperSwitchSelbergSpectralBlock N (product i) selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
  let low := upperSwitchSelbergLowPairs N length
  let high := upperSwitchSelbergHighPairs N length
  let denom := (upperSwitchSelbergDenominator N short : ℂ) ^ 2
  have distributed (pairs : Finset ℕ → Finset UpperSwitchSelbergPair) :
      (∑ i ∈ points, weight i * (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
        ∑ pair ∈ pairs selected, row i selected pair)) =
        ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ pairs selected,
          upperSwitchSelbergSpectralBlockValue N selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
            (fun η => ∑ i ∈ points, weight i * η (product i) * (if (product i).Coprime pair.r then 1 else 0)) := by
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro selected _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro pair _
    exact spectralBlock_sum N selected pair _ points product weight
  calc
    _ = ∑ i ∈ points, (weight i *
          (upperSwitchSelbergPrincipalCoefficient N short (product i) : ℂ) +
          (weight i * (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
              ∑ pair ∈ low selected, row i selected pair) +
            weight i * (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
              ∑ pair ∈ high selected, row i selected pair)) / denom) := by
      apply sum_congr rfl
      intro i member
      by_cases zero : weight i = 0
      · simp [zero]
      · obtain ⟨ordered, headUnit⟩ := support i member zero
        rw [upperSwitchSelbergPhysicalCoefficient_eq_principal_low_high length ordered headUnit]
        unfold row low high denom short
        ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_div, sum_add_distrib, distributed low, distributed high]

#print axioms UpperSwitchSelbergPair.primitiveModulus_eq
#print axioms upperSwitchSelbergProduct_eq_primitive
#print axioms UpperSwitchSelbergPair.factorization
#print axioms UpperSwitchSelbergPair.components_mem
#print axioms UpperSwitchSelbergPair.components_coprime
#print axioms upperSwitchSelbergSquare_eq_primitiveTerms
#print axioms upperSwitchSelbergHeadSign_norm
#print axioms upperSwitchSelbergPairs_injOn
#print axioms upperSwitchSelbergHeadIndicator_eq_headAverages
#print axioms upperSwitchSelbergHeadPrincipal_sum
#print axioms upperSwitchSelbergPhysicalCoefficient_eq_spectralSum
#print axioms upperSwitchSelbergGluedCharacter_conductor
#print axioms upperSwitchSelbergSpectralPrincipal_eq
#print axioms upperSwitchSelbergNonprincipalCharacters_conductor_ne_one
#print axioms upperSwitchSelbergPhysicalCoefficient_eq_principal_low_high
#print axioms upperSwitchSelbergWeightedSum_eq_principal_low_high
#print axioms upperSwitchSelbergSpectralBlockValue_norm_le

end

end ChenSections.MiddleRevised
