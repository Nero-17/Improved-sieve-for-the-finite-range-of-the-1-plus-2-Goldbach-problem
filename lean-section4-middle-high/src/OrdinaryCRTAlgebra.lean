import OrdinarySpectrum
import ChenSections.LowerOrdinaryProofCharacters
import ChenSections.LowerSwitchedProofDeletion

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters ChenSections.LowerSwitchedProofDeletion ChenSections.LowerSwitchedProofProjection
open ChenSections.LowerOrdinaryProof ChenSections.PrimitiveCharacters
open scoped Classical

noncomputable section

/-- The coefficient table used by the actual squarefree-conductor unfolding. -/
def ordinaryCRTSignCoefficient (allowed : Finset ℕ → Prop) [DecidablePred allowed] (divisor : Finset ℕ) : ℝ :=
  if allowed divisor then (-1 : ℝ)^divisor.card / ((modulus divisor).totient : ℝ) else 0

/-- Gross moments indexed by actual primitive Dirichlet-character families. -/
def ordinaryCRTFourierMoment (eligible : Finset ℕ) (coeff : Finset ℕ → ℝ) (price : ℕ → ℝ) : ℝ :=
  ∑ conductor ∈ eligible.powerset,
    |upperCoefficient coeff eligible conductor| * ((primitiveFamily (modulus conductor)).card : ℝ) *
      price (modulus conductor)

theorem ordinaryCRTSumSupersetProducts {α : Type*} [DecidableEq α]
    {primes selected : Finset α} (subset : selected ⊆ primes) (factor : α → ℝ) :
    (∑ hits ∈ primes.powerset with selected ⊆ hits, ∏ p ∈ hits, factor p) =
      (∏ p ∈ selected, factor p) * ∑ hits ∈ (primes \ selected).powerset, ∏ p ∈ hits, factor p := by
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun hits _ => hits \ selected)
  · intro hits member
    obtain ⟨small, _⟩ := mem_filter.mp member
    apply mem_powerset.mpr
    intro p belongs
    exact mem_sdiff.mpr ⟨mem_powerset.mp small (mem_sdiff.mp belongs).1, (mem_sdiff.mp belongs).2⟩
  · intro first firstMember second secondMember equality
    have firstSelected := (mem_filter.mp firstMember).2
    have secondSelected := (mem_filter.mp secondMember).2
    have firstEq := Finset.sdiff_union_of_subset firstSelected
    have secondEq := Finset.sdiff_union_of_subset secondSelected
    exact firstEq.symm.trans ((congrArg (· ∪ selected) equality).trans secondEq)
  · intro hits member
    have small := mem_powerset.mp member
    refine ⟨hits ∪ selected, mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      (small.trans sdiff_subset) subset), subset_union_right⟩, ?_⟩
    ext p
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, (mem_sdiff.mp (small h)).2⟩⟩
  · intro hits member
    have small := (mem_filter.mp member).2
    rw [mul_comm, Finset.prod_sdiff small]

private theorem ordinaryCRT_intersect_pieces {h t head tail : Finset ℕ} (headSubset : h ⊆ head)
    (tailSubset : t ⊆ tail) (apart : Disjoint head tail) : (h ∪ t) ∩ head = h ∧ (h ∪ t) ∩ tail = t := by
  constructor <;> ext p <;> simp only [Finset.mem_inter, Finset.mem_union]
  · exact ⟨fun member => member.1.elim id (fun inTail => (Finset.disjoint_left.mp apart member.2 (tailSubset inTail)).elim),
      fun member => ⟨Or.inl member, headSubset member⟩⟩
  · exact ⟨fun member => member.1.elim (fun inHead => (Finset.disjoint_left.mp apart (headSubset inHead) member.2).elim) id,
      fun member => ⟨Or.inr member, tailSubset member⟩⟩

theorem ordinaryCRTPowersetUnion_sum {R : Type*} [AddCommMonoid R]
    (head tail : Finset ℕ) (separated : Disjoint head tail) (f : Finset ℕ → R) :
    (∑ d ∈ (head ∪ tail).powerset, f d) = ∑ h ∈ head.powerset, ∑ t ∈ tail.powerset, f (h ∪ t) := by
  suffices equality : (∑ pair ∈ head.powerset ×ˢ tail.powerset, f (pair.1 ∪ pair.2)) =
      ∑ d ∈ (head ∪ tail).powerset, f d by simpa only [Finset.sum_product] using equality.symm
  apply sum_bij (fun pair _ => pair.1 ∪ pair.2)
  · intro pair member
    obtain ⟨left, right⟩ := mem_product.mp member
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp left) (mem_powerset.mp right))
  · intro a aMember b bMember equal
    obtain ⟨aLeft, aRight⟩ := mem_product.mp aMember
    obtain ⟨bLeft, bRight⟩ := mem_product.mp bMember
    have first := ordinaryCRT_intersect_pieces (mem_powerset.mp aLeft) (mem_powerset.mp aRight) separated
    have second := ordinaryCRT_intersect_pieces (mem_powerset.mp bLeft) (mem_powerset.mp bRight) separated
    exact Prod.ext (first.1.symm.trans ((congrArg (· ∩ head) equal).trans second.1))
      (first.2.symm.trans ((congrArg (· ∩ tail) equal).trans second.2))
  · intro divisor member
    refine ⟨(divisor ∩ head, divisor ∩ tail), mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩, ?_⟩
    ext p
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨belongs, _⟩ | ⟨belongs, _⟩) <;> exact belongs
    · intro belongs
      exact (mem_union.mp (mem_powerset.mp member belongs)).elim (fun left => Or.inl ⟨belongs, left⟩)
        (fun right => Or.inr ⟨belongs, right⟩)
  · intro _ _
    rfl

theorem ordinaryCRTSignCoefficient_eq_product (d : Finset ℕ) (prime : ∀ p ∈ d, p.Prime)
    (allowed : Finset ℕ → Prop) [DecidablePred allowed] :
    ordinaryCRTSignCoefficient allowed d = if allowed d then ∏ p ∈ d, -ordinaryPrimeDensity p else 0 := by
  have totient : ((modulus d).totient : ℝ) = ∏ p ∈ d, ((p : ℝ) - 1) := by
    exact_mod_cast totient_modulus d prime
  unfold ordinaryCRTSignCoefficient ordinaryPrimeDensity
  rw [totient]
  by_cases permitted : allowed d
  · have signed (p : ℕ) : -(1 / ((p : ℝ) - 1)) = (-1 : ℝ) * (((p : ℝ) - 1)⁻¹) := by
      rw [one_div, neg_one_mul]
    simp only [ite_eq_left permitted]
    simp_rw [signed]
    rw [div_eq_mul_inv, prod_mul_distrib, prod_const, prod_inv_distrib]
  · simp only [ite_eq_right permitted]

theorem ordinaryCRTPrimitiveCard_eq_product (primes : Finset ℕ) (admissible : ∀ p ∈ primes, p.Prime ∧ 3 ≤ p) :
    ((primitiveFamily (modulus primes)).card : ℝ) = ∏ p ∈ primes, ((p : ℝ) - 2) := by
  have positive : 0 < modulus primes := prod_pos fun p member => (admissible p member).1.pos
  have totient : (0 : ℝ) < (modulus primes).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr positive)
  have mass : ((primitiveFamily (modulus primes)).card : ℝ) / ((modulus primes).totient : ℝ) =
      ∏ p ∈ primes, (1 - 1 / ((p : ℝ) - 1)) := primitive_family_mass primes (fun p member => (admissible p member).1)
  rw [div_eq_iff totient.ne'] at mass
  rw [mass]
  have explicitTotient : ((modulus primes).totient : ℝ) = ∏ p ∈ primes, ((p : ℝ) - 1) := by
    exact_mod_cast totient_modulus primes (fun p member => (admissible p member).1)
  rw [explicitTotient, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p member
  have above : (3 : ℝ) ≤ p := by exact_mod_cast (admissible p member).2
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [above]]
  ring

private theorem contains_union_iff {head tail headConductor tailConductor left right : Finset ℕ}
    (separate : Disjoint head tail) (hConductor : headConductor ⊆ head) (tConductor : tailConductor ⊆ tail)
    (hSub : left ⊆ head) (tSub : right ⊆ tail) :
    headConductor ∪ tailConductor ⊆ left ∪ right ↔ headConductor ⊆ left ∧ tailConductor ⊆ right := by
  constructor
  · intro containing
    constructor
    · intro p member
      rcases mem_union.mp (containing (mem_union_left _ member)) with left | right
      · exact left
      · exact (disjoint_left.mp separate (hConductor member) (tSub right)).elim
    · intro p member
      rcases mem_union.mp (containing (mem_union_right _ member)) with left | right
      · exact (disjoint_left.mp separate (hSub left) (tConductor member)).elim
      · exact right
  · exact fun containing => union_subset_union containing.1 containing.2

private theorem exactHeadCoeff (head conductor : Finset ℕ) (included : conductor ⊆ head) :
    (∑ selected ∈ head.powerset, if conductor ⊆ selected then ∏ p ∈ selected, -ordinaryPrimeDensity p else 0) =
      (∏ p ∈ conductor, -ordinaryPrimeDensity p) * ∏ p ∈ head \ conductor, (1 - ordinaryPrimeDensity p) := by
  rw [← sum_filter, ordinaryCRTSumSupersetProducts included, ← Finset.prod_one_add]
  simp only [sub_eq_add_neg]

private theorem tailCoeff (tail conductor : Finset ℕ) (family : Finset (Finset ℕ))
    (supported : ∀ d ∈ family, d ⊆ tail) :
    (∑ selected ∈ tail.powerset, if conductor ⊆ selected ∧ selected ∈ family then ∏ p ∈ selected, -ordinaryPrimeDensity p else 0) =
      (∏ p ∈ conductor, -ordinaryPrimeDensity p) * ordinaryConductorPolynomial family conductor ordinaryPrimeDensity 1 := by
  rw [← sum_filter]
  have equal : tail.powerset.filter (fun d => conductor ⊆ d ∧ d ∈ family) = family.filter (conductor ⊆ ·) := by
    ext d
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨supported d h.1, h.2, h.1⟩⟩
  rw [equal, ordinaryConductorPolynomial, Finset.mul_sum]
  apply sum_congr rfl
  intro selected member
  have subset := (mem_filter.mp member).2
  simp only [neg_one_mul]
  rw [mul_comm, Finset.prod_sdiff subset]

/-- Exact head factor in a physical Fourier coefficient. All remaining
cancellation occurs in the actual tail family. -/
theorem ordinaryCRTExactHead_factor (head tail headConductor tailConductor : Finset ℕ)
    (separate : Disjoint head tail) (headed : headConductor ⊆ head) (tailed : tailConductor ⊆ tail)
    (prime : ∀ p ∈ head ∪ tail, p.Prime) (family : Finset (Finset ℕ)) (supported : ∀ d ∈ family, d ⊆ tail)
    (allowed : Finset ℕ → Prop) [DecidablePred allowed]
    (exactHead : ∀ h ⊆ head, ∀ t ⊆ tail, allowed (h ∪ t) ↔ t ∈ family) :
    upperCoefficient (ordinaryCRTSignCoefficient allowed) (head ∪ tail) (headConductor ∪ tailConductor) =
      ((∏ p ∈ headConductor, -ordinaryPrimeDensity p) * (∏ p ∈ head \ headConductor, (1 - ordinaryPrimeDensity p))) *
        ((∏ p ∈ tailConductor, -ordinaryPrimeDensity p) * ordinaryConductorPolynomial family tailConductor ordinaryPrimeDensity 1) := by
  unfold upperCoefficient
  rw [ordinaryCRTPowersetUnion_sum head tail separate]
  let headTerm (h : Finset ℕ) : ℝ := if headConductor ⊆ h then ∏ p ∈ h, -ordinaryPrimeDensity p else 0
  let tailTerm (t : Finset ℕ) : ℝ := if tailConductor ⊆ t ∧ t ∈ family then ∏ p ∈ t, -ordinaryPrimeDensity p else 0
  calc
    _ = ∑ h ∈ head.powerset, ∑ t ∈ tail.powerset, headTerm h * tailTerm t := by
      apply sum_congr rfl
      intro h hMember
      apply sum_congr rfl
      intro t tMember
      have hSub := mem_powerset.mp hMember
      have tSub := mem_powerset.mp tMember
      have unionPrime : ∀ p ∈ h ∪ t, p.Prime := fun p member => prime p ((union_subset_union hSub tSub) member)
      rw [ordinaryCRTSignCoefficient_eq_product _ unionPrime]
      simp only [contains_union_iff separate headed tailed hSub tSub, exactHead h hSub t tSub,
        prod_union (separate.mono hSub tSub)]
      by_cases left : headConductor ⊆ h <;> by_cases right : tailConductor ⊆ t <;> by_cases kept : t ∈ family <;>
        simp [headTerm, tailTerm, left, right, kept]
    _ = (∑ h ∈ head.powerset, headTerm h) * ∑ t ∈ tail.powerset, tailTerm t := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ = _ := by rw [show (∑ h ∈ head.powerset, headTerm h) = _ from exactHeadCoeff head headConductor headed,
      show (∑ t ∈ tail.powerset, tailTerm t) = _ from tailCoeff tail tailConductor family supported]

private theorem absFiniteProduct (primes : Finset ℕ) (factor : ℕ → ℝ) :
    |∏ p ∈ primes, factor p| = ∏ p ∈ primes, |factor p| := by
  induction primes using Finset.induction_on with
  | empty => simp
  | insert p rest fresh inductionHypothesis => rw [prod_insert fresh, prod_insert fresh, abs_mul, inductionHypothesis]

/-- The true number of primitive characters cancels the reciprocal factor
of each selected prime. Every head conductor has the same head mass. -/
theorem ordinaryCRTExactHead_primitiveMass (head tail headConductor tailConductor : Finset ℕ)
    (separate : Disjoint head tail) (headed : headConductor ⊆ head) (tailed : tailConductor ⊆ tail)
    (admissible : ∀ p ∈ head ∪ tail, p.Prime ∧ 3 ≤ p) (family : Finset (Finset ℕ)) (supported : ∀ d ∈ family, d ⊆ tail)
    (allowed : Finset ℕ → Prop) [DecidablePred allowed]
    (exactHead : ∀ h ⊆ head, ∀ t ⊆ tail, allowed (h ∪ t) ↔ t ∈ family) :
    |upperCoefficient (ordinaryCRTSignCoefficient allowed) (head ∪ tail) (headConductor ∪ tailConductor)| *
        ((primitiveFamily (modulus (headConductor ∪ tailConductor))).card : ℝ) =
      (∏ p ∈ head, (1 - ordinaryPrimeDensity p)) * (∏ p ∈ tailConductor, (1 - ordinaryPrimeDensity p)) *
        |ordinaryConductorPolynomial family tailConductor ordinaryPrimeDensity 1| := by
  have lower (p : ℕ) (member : p ∈ head ∪ tail) : (3 : ℝ) ≤ p := by exact_mod_cast (admissible p member).2
  have densityPositive (p : ℕ) (member : p ∈ head ∪ tail) : 0 ≤ ordinaryPrimeDensity p := by
    unfold ordinaryPrimeDensity
    exact div_nonneg zero_le_one (by linarith only [lower p member])
  have survivalPositive (p : ℕ) (member : p ∈ head ∪ tail) : 0 ≤ 1 - ordinaryPrimeDensity p := by
    unfold ordinaryPrimeDensity
    exact sub_nonneg.mpr ((div_le_one (by linarith only [lower p member])).2 (by linarith only [lower p member]))
  have densityAbs (primes : Finset ℕ) (subset : primes ⊆ head ∪ tail) :
      |∏ p ∈ primes, -ordinaryPrimeDensity p| = ∏ p ∈ primes, ordinaryPrimeDensity p := by
    rw [absFiniteProduct]
    exact prod_congr rfl (fun p member => by rw [abs_neg, abs_of_nonneg (densityPositive p (subset member))])
  have headAbs : |∏ p ∈ head \ headConductor, (1 - ordinaryPrimeDensity p)| = ∏ p ∈ head \ headConductor, (1 - ordinaryPrimeDensity p) :=
    abs_of_nonneg (prod_nonneg (fun p member => survivalPositive p (mem_union_left _ (mem_sdiff.mp member).1)))
  have cancel (primes : Finset ℕ) (subset : primes ⊆ head ∪ tail) :
      (∏ p ∈ primes, ordinaryPrimeDensity p) * (∏ p ∈ primes, ((p : ℝ) - 2)) = ∏ p ∈ primes, (1 - ordinaryPrimeDensity p) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun p member => LowerOrdinary.conductor_mass_identity (by linarith only [lower p (subset member)]))
  rw [ordinaryCRTExactHead_factor head tail headConductor tailConductor separate headed tailed
      (fun p member => (admissible p member).1) family supported allowed exactHead,
    ordinaryCRTPrimitiveCard_eq_product _ (fun p member => admissible p ((union_subset_union headed tailed) member)),
    prod_union (separate.mono headed tailed)]
  simp only [abs_mul, densityAbs _ (headed.trans subset_union_left), densityAbs _ (tailed.trans subset_union_right), headAbs]
  calc
    _ = ((∏ p ∈ head \ headConductor, (1 - ordinaryPrimeDensity p)) *
          ((∏ p ∈ headConductor, ordinaryPrimeDensity p) * (∏ p ∈ headConductor, ((p : ℝ) - 2)))) *
        (((∏ p ∈ tailConductor, ordinaryPrimeDensity p) * (∏ p ∈ tailConductor, ((p : ℝ) - 2))) *
          |ordinaryConductorPolynomial family tailConductor ordinaryPrimeDensity 1|) := by ring
    _ = _ := by
      rw [cancel headConductor (headed.trans subset_union_left), cancel tailConductor (tailed.trans subset_union_right),
        prod_sdiff headed, mul_assoc]

/-- Fourier amplification of an allowed downward-closed tail family is
bounded by its positive polynomial with the prescribed cancellation factor. -/
theorem ordinaryCRTExactHead_absoluteMoment_le (head tail : Finset ℕ) (separate : Disjoint head tail)
    (admissible : ∀ p ∈ head ∪ tail, p.Prime ∧ 3 ≤ p) (family : Finset (Finset ℕ))
    (supported : ∀ d ∈ family, d ⊆ tail) (degree : ∀ d ∈ family, d.card ≤ 8)
    (downward : ∀ d ∈ family, ∀ smaller ⊆ d, smaller ∈ family)
    (allowed : Finset ℕ → Prop) [DecidablePred allowed]
    (exactHead : ∀ h ⊆ head, ∀ t ⊆ tail, allowed (h ∪ t) ↔ t ∈ family)
    {eta : ℝ} (etaNonnegative : 0 ≤ eta) (etaUpper : eta ≤ 1)
    (budget : (1 + eta) * (∑ p ∈ tail, ordinaryPrimeDensity p) ≤ 2) :
    ordinaryCRTFourierMoment (head ∪ tail) (ordinaryCRTSignCoefficient allowed) (fun _ => 1) ≤
      ((∏ p ∈ head, (1 - ordinaryPrimeDensity p)) * (2 : ℝ)^head.card) *
        ∑ d ∈ family, ∏ p ∈ d, (1 - ordinaryPrimeDensity p - eta * ordinaryPrimeDensity p) := by
  let headVolume := ∏ p ∈ head, (1 - ordinaryPrimeDensity p)
  let survival (p : ℕ) : ℝ := 1 - ordinaryPrimeDensity p
  have densityBounds (p : ℕ) (member : p ∈ head ∪ tail) : 0 ≤ ordinaryPrimeDensity p ∧ 0 ≤ survival p := by
    have lower : (3 : ℝ) ≤ p := by exact_mod_cast (admissible p member).2
    unfold survival ordinaryPrimeDensity
    exact ⟨div_nonneg zero_le_one (by linarith only [lower]),
      sub_nonneg.mpr ((div_le_one (by linarith only [lower])).2 (by linarith only [lower]))⟩
  have headNonnegative : 0 ≤ headVolume := prod_nonneg (fun p member => (densityBounds p (mem_union_left _ member)).2)
  unfold ordinaryCRTFourierMoment
  simp only [mul_one]
  rw [ordinaryCRTPowersetUnion_sum head tail separate]
  calc
    _ ≤ ∑ h ∈ head.powerset, ∑ t ∈ tail.powerset, headVolume * ((∏ p ∈ t, survival p) *
        ordinaryConductorPolynomial family t ordinaryPrimeDensity eta) := by
      apply sum_le_sum
      intro h hMember
      apply sum_le_sum
      intro t tMember
      rw [ordinaryCRTExactHead_primitiveMass head tail h t separate (mem_powerset.mp hMember)
        (mem_powerset.mp tMember) admissible family supported allowed exactHead, mul_assoc]
      have dominance := ordinaryConductorPolynomial_dominance tail family t ordinaryPrimeDensity supported degree downward
        (fun p member => (densityBounds p (mem_union_right _ member)).1) etaNonnegative etaUpper budget
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dominance
        (prod_nonneg (fun p member => (densityBounds p (mem_union_right _ (mem_powerset.mp tMember member))).2))) headNonnegative
    _ = _ := by
      have tailMass : (∑ t ∈ tail.powerset, (∏ p ∈ t, survival p) *
          ordinaryConductorPolynomial family t ordinaryPrimeDensity eta) =
          ∑ d ∈ family, ∏ p ∈ d, (survival p - eta * ordinaryPrimeDensity p) := by
        calc
          _ = ∑ t ∈ tail.powerset, ordinaryConductorPolynomial family t ordinaryPrimeDensity eta *
              ∏ p ∈ t, survival p := sum_congr rfl (fun _ _ => mul_comm _ _)
          _ = _ := ordinaryConductorPolynomial_mass tail family ordinaryPrimeDensity survival eta supported
      simp_rw [← Finset.mul_sum, tailMass]
      rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      unfold survival headVolume
      ring

theorem ordinaryCRTLogModulus_eq_primeLogs (primes : Finset ℕ) (prime : ∀ p ∈ primes, p.Prime) :
    log (modulus primes : ℝ) = ∑ p ∈ primes, log (p : ℝ) := by
  unfold modulus
  push_cast
  exact log_prod (fun p member => Nat.cast_ne_zero.mpr (prime p member).ne_zero)

/-- The true logarithmic-conductor charge is covered by the marked
positive polynomial with the original exact head. -/
theorem ordinaryCRTExactHead_logMoment_le (head tail : Finset ℕ) (separate : Disjoint head tail)
    (admissible : ∀ p ∈ head ∪ tail, p.Prime ∧ 3 ≤ p) (family : Finset (Finset ℕ))
    (supported : ∀ d ∈ family, d ⊆ tail) (degree : ∀ d ∈ family, d.card ≤ 8)
    (downward : ∀ d ∈ family, ∀ smaller ⊆ d, smaller ∈ family)
    (allowed : Finset ℕ → Prop) [DecidablePred allowed]
    (exactHead : ∀ h ⊆ head, ∀ t ⊆ tail, allowed (h ∪ t) ↔ t ∈ family)
    {eta : ℝ} (etaNonnegative : 0 ≤ eta) (etaUpper : eta ≤ 1)
    (budget : (1 + eta) * (∑ p ∈ tail, ordinaryPrimeDensity p) ≤ 2) :
    ordinaryCRTFourierMoment (head ∪ tail) (ordinaryCRTSignCoefficient allowed) (fun m => log (m : ℝ)) ≤
      (∏ p ∈ head, (1 - ordinaryPrimeDensity p)) *
        ((∑ h ∈ head.powerset, log (modulus h : ℝ)) * (∑ d ∈ family, ∏ p ∈ d, (1 - ordinaryPrimeDensity p - eta * ordinaryPrimeDensity p)) +
          (2 : ℝ)^head.card * ∑ d ∈ family, ∑ p ∈ d, ((1 - ordinaryPrimeDensity p) * log (p : ℝ)) *
            ∏ q ∈ d.erase p, (1 - ordinaryPrimeDensity q - eta * ordinaryPrimeDensity q)) := by
  let headVolume := ∏ p ∈ head, (1 - ordinaryPrimeDensity p)
  let survival (p : ℕ) : ℝ := 1 - ordinaryPrimeDensity p
  let tailTerm (t : Finset ℕ) := (∏ p ∈ t, survival p) * ordinaryConductorPolynomial family t ordinaryPrimeDensity eta
  let tailValue := ∑ d ∈ family, ∏ p ∈ d, (survival p - eta * ordinaryPrimeDensity p)
  let tailMark := ∑ d ∈ family, ∑ p ∈ d, (survival p * log (p : ℝ)) * ∏ q ∈ d.erase p, (survival q - eta * ordinaryPrimeDensity q)
  have densityBounds (p : ℕ) (member : p ∈ head ∪ tail) : 0 ≤ ordinaryPrimeDensity p ∧ 0 ≤ survival p := by
    have lower : (3 : ℝ) ≤ p := by exact_mod_cast (admissible p member).2
    unfold survival ordinaryPrimeDensity
    exact ⟨div_nonneg zero_le_one (by linarith only [lower]),
      sub_nonneg.mpr ((div_le_one (by linarith only [lower])).2 (by linarith only [lower]))⟩
  have headNonnegative : 0 ≤ headVolume := prod_nonneg (fun p member => (densityBounds p (mem_union_left _ member)).2)
  have logUnion (h : Finset ℕ) (hSub : h ⊆ head) (t : Finset ℕ) (tSub : t ⊆ tail) :
      log (modulus (h ∪ t) : ℝ) = log (modulus h : ℝ) + ∑ p ∈ t, log (p : ℝ) := by
    have primeH (p : ℕ) (member : p ∈ h) := (admissible p (mem_union_left _ (hSub member))).1
    rw [ordinaryCRTLogModulus_eq_primeLogs _ (fun p member => (admissible p ((union_subset_union hSub tSub) member)).1),
      ordinaryCRTLogModulus_eq_primeLogs _ primeH, sum_union (separate.mono hSub tSub)]
  have fullTail : (∑ t ∈ tail.powerset, tailTerm t) = tailValue := by
    calc
      _ = ∑ t ∈ tail.powerset, ordinaryConductorPolynomial family t ordinaryPrimeDensity eta *
          ∏ p ∈ t, survival p := sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := ordinaryConductorPolynomial_mass tail family ordinaryPrimeDensity survival eta supported
  have fullTailLog : (∑ t ∈ tail.powerset, tailTerm t * ∑ p ∈ t, log (p : ℝ)) = tailMark := by
    calc
      _ = ∑ t ∈ tail.powerset, ordinaryConductorPolynomial family t ordinaryPrimeDensity eta *
          ((∏ p ∈ t, survival p) * ∑ p ∈ t, log (p : ℝ)) := sum_congr rfl (fun t _ => by unfold tailTerm; ring)
      _ = _ := ordinaryConductorPolynomial_logMoment tail family ordinaryPrimeDensity survival (fun p => log (p : ℝ)) eta supported
  have headFold (h : Finset ℕ) :
      (∑ t ∈ tail.powerset, headVolume * (tailTerm t * (log (modulus h : ℝ) + ∑ p ∈ t, log (p : ℝ)))) =
        headVolume * (log (modulus h : ℝ) * tailValue + tailMark) := by
    rw [← Finset.mul_sum]
    apply congrArg (fun value : ℝ => headVolume * value)
    calc
      _ = ∑ t ∈ tail.powerset, (log (modulus h : ℝ) * tailTerm t + tailTerm t * ∑ p ∈ t, log (p : ℝ)) :=
        sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [sum_add_distrib, ← Finset.mul_sum, fullTail, fullTailLog]
  unfold ordinaryCRTFourierMoment
  rw [ordinaryCRTPowersetUnion_sum head tail separate]
  calc
    _ ≤ ∑ h ∈ head.powerset, ∑ t ∈ tail.powerset, headVolume *
        (tailTerm t * (log (modulus h : ℝ) + ∑ p ∈ t, log (p : ℝ))) := by
      apply sum_le_sum
      intro h hMember
      apply sum_le_sum
      intro t tMember
      have hSub := mem_powerset.mp hMember
      have tSub := mem_powerset.mp tMember
      rw [ordinaryCRTExactHead_primitiveMass head tail h t separate hSub tSub admissible family supported allowed exactHead,
        mul_assoc]
      dsimp only
      rw [logUnion h hSub t tSub]
      have dominance := ordinaryConductorPolynomial_dominance tail family t ordinaryPrimeDensity supported degree downward
        (fun p member => (densityBounds p (mem_union_right _ member)).1) etaNonnegative etaUpper budget
      have price : 0 ≤ log (modulus h : ℝ) + ∑ p ∈ t, log (p : ℝ) := by
        rw [← logUnion h hSub t tSub]
        have positive : 0 < modulus (h ∪ t) := prod_pos (fun p member =>
          (admissible p ((union_subset_union hSub tSub) member)).1.pos)
        exact log_nonneg (Nat.one_le_cast.mpr positive)
      simpa only [tailTerm, mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dominance (prod_nonneg
          (fun p member => (densityBounds p (mem_union_right _ (tSub member))).2))) headNonnegative) price
    _ = _ := by
      simp_rw [headFold]
      rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul, sum_const, nsmul_eq_mul,
        card_powerset, Nat.cast_pow, Nat.cast_ofNat]

#print axioms ordinaryCRTExactHead_factor
#print axioms ordinaryCRTExactHead_primitiveMass
#print axioms ordinaryCRTExactHead_absoluteMoment_le
#print axioms ordinaryCRTExactHead_logMoment_le

end

end UnifiedSievePilot

