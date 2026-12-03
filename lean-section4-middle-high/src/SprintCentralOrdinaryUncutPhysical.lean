import SprintCentralOrdinaryUncutFirstOrder

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def centralUncutFullPrimes (radius : ℝ) : Finset ℕ :=
  (Icc 3 ⌊radius⌋₊).filter fun p => p.Prime ∧ p.Coprime 30

theorem centralUncutFullPrimes_spec {radius : ℝ} {p : ℕ} :
    p ∈ centralUncutFullPrimes radius ↔ CentralUncutAdmissible p ∧ (p : ℝ) ≤ radius := by
  unfold centralUncutFullPrimes CentralUncutAdmissible
  constructor
  · rintro member
    obtain ⟨bounds, prime, coprime⟩ := mem_filter.mp member
    have lower := (mem_Icc.mp bounds).1
    exact ⟨⟨prime, lower, coprime⟩, (Nat.le_floor_iff' prime.ne_zero).mp (mem_Icc.mp bounds).2⟩
  · rintro ⟨⟨prime, lower, coprime⟩, upper⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lower, Nat.le_floor upper⟩, prime, coprime⟩

private theorem centralUncutFullPrimes_of_dvd {radius : ℝ} {n p : ℕ}
    (nPos : 0 < n) (nUpper : (n : ℝ) ≤ radius) (coprime : n.Coprime 30)
    (prime : p.Prime) (factor : p ∣ n) : p ∈ centralUncutFullPrimes radius := by
  have stillCoprime := coprime.of_dvd_left factor
  have notTwo : p ≠ 2 := by
    intro same
    subst p
    exact (by decide : ¬(2 : ℕ).Coprime 30) stillCoprime
  exact centralUncutFullPrimes_spec.mpr ⟨⟨prime, lt_of_le_of_ne prime.two_le (Ne.symm notTwo), stillCoprime⟩,
    (Nat.cast_le.mpr (Nat.le_of_dvd nPos factor)).trans nUpper⟩

private theorem centralUncut_support_eq (radius : ℝ) : sprintChordSquareSupport radius radius =
    (Icc 1 ⌊radius⌋₊).filter (fun n => Squarefree n ∧ n.Coprime 30) := by
  ext n
  simp only [sprintChordSquareSupport, mem_filter, mem_range, Nat.lt_succ_iff, mem_Icc]
  constructor
  · rintro ⟨inside, squarefree, coprime, _⟩
    exact ⟨⟨Nat.pos_of_ne_zero squarefree.ne_zero, inside⟩, squarefree, coprime⟩
  · rintro ⟨⟨positive, inside⟩, squarefree, coprime⟩
    refine ⟨inside, squarefree, coprime, ?_⟩
    intro p factor
    exact (Nat.cast_le.mpr (Nat.le_of_dvd positive (Nat.dvd_of_mem_primeFactors factor))).trans
      ((Nat.le_floor_iff' (by omega : n ≠ 0)).mp inside)

open private centralUncutStageAllowed from SprintCentralOrdinaryUncutStage

/-- At the full prime support, the staged positive harmonic mass is the
exact squarefree reciprocal sum before the uniform coefficient deduction. -/
theorem centralUncut_fullStage_eq (radius : ℝ) :
    centralUncutStageHarmonic (centralUncutFullPrimes radius) radius =
      ∑ n ∈ sprintChordSquareSupport radius radius, 1 / sprintChordSquareFactor n := by
  unfold centralUncutStageHarmonic
  rw [centralUncut_support_eq, sum_filter]
  apply sum_congr rfl
  intro n member
  have positive : 0 < n := (mem_Icc.mp member).1
  have nonzero : n ≠ 0 := by omega
  have upper : (n : ℝ) ≤ radius := (Nat.le_floor_iff' nonzero).mp (mem_Icc.mp member).2
  have valid : centralUncutStageAllowed (centralUncutFullPrimes radius) n ↔ Squarefree n ∧ n.Coprime 30 := by
    unfold centralUncutStageAllowed
    constructor
    · rintro ⟨coprime, noSquares⟩
      refine ⟨Nat.squarefree_iff_prime_squarefree.mpr (fun p prime factor => ?_), coprime⟩
      have hit : p ∣ n := (dvd_mul_right p p).trans factor
      exact noSquares p (centralUncutFullPrimes_of_dvd positive upper coprime prime hit) (by simpa only [pow_two] using factor)
    · rintro ⟨squarefree, coprime⟩
      exact ⟨coprime, fun p member repeated => (Nat.squarefree_iff_prime_squarefree.mp squarefree) p
        (centralUncutFullPrimes_spec.mp member).1.1 (by simpa only [pow_two] using repeated)⟩
  unfold centralUncutStageWeight
  rw [valid]
  by_cases supported : Squarefree n ∧ n.Coprime 30
  · rw [ite_eq_left supported, ite_eq_left supported]
    have factors : (centralUncutFullPrimes radius).filter (fun p => p ∣ n) = n.primeFactors := by
      ext p
      rw [mem_filter, Nat.mem_primeFactors]
      exact ⟨fun ⟨inside, hit⟩ => ⟨(centralUncutFullPrimes_spec.mp inside).1.1, hit, nonzero⟩,
        fun ⟨prime, hit, _⟩ => ⟨centralUncutFullPrimes_of_dvd positive upper supported.2 prime hit, hit⟩⟩
    rw [← prod_filter, factors, prod_div_distrib, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree supported.1]
    change (n : ℝ)⁻¹ * ((n : ℝ) / sprintChordSquareFactor n) = _
    field_simp [(Nat.cast_pos.mpr positive : (0 : ℝ) < n).ne', (sprintChordSquareFactor_pos supported.2).ne']
  · rw [ite_eq_right supported, ite_eq_right supported]

private def centralUncutWheel (radius : ℝ) : Finset ℕ :=
  (Icc 1 ⌊radius⌋₊).filter fun n => n.Coprime 30

private theorem centralUncutWheel_card (radius : ℝ) : (centralUncutWheel radius).card = tailThirtyCount radius := by
  have same : (Icc 0 ⌊radius⌋₊).filter (fun n => n.Coprime 30) = centralUncutWheel radius := by
    ext n
    simp only [centralUncutWheel, mem_filter, mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨inside, coprime⟩
      have positive : 0 < n := by
        apply Nat.pos_of_ne_zero
        rintro rfl
        exact (by decide : ¬(0 : ℕ).Coprime 30) coprime
      exact ⟨⟨positive, inside⟩, coprime⟩
    · rintro ⟨⟨_, inside⟩, coprime⟩
      exact ⟨inside, coprime⟩
  unfold tailThirtyCount
  rw [← sum_filter, same]
  simp

private theorem centralUncutWheel_49_image (radius : ℝ) :
    (centralUncutWheel radius).filter (fun n => 49 ∣ n) =
      (centralUncutWheel (radius / 49)).image (fun n => 49 * n) := by
  ext n
  rw [mem_filter, mem_image]
  have coprime49 : (49 : ℕ).Coprime 30 := by decide
  constructor
  · rintro ⟨member, factor, rfl⟩
    obtain ⟨range, coprime⟩ := mem_filter.mp member
    obtain ⟨positive, inside⟩ := mem_Icc.mp range
    have factorPos : 0 < factor := by cases factor <;> simp_all
    have bound := (Nat.le_floor_iff' (by positivity : (49 * factor : ℕ) ≠ 0)).mp inside
    have factorBound : (factor : ℝ) ≤ radius / 49 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 49)).mpr
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using bound
    exact ⟨factor, mem_filter.mpr ⟨mem_Icc.mpr ⟨factorPos, Nat.le_floor factorBound⟩, (Nat.coprime_mul_iff_left.mp coprime).2⟩, rfl⟩
  · rintro ⟨factor, member, rfl⟩
    obtain ⟨range, coprime⟩ := mem_filter.mp member
    obtain ⟨positive, inside⟩ := mem_Icc.mp range
    have bound := (Nat.le_floor_iff' (Nat.pos_of_ne_zero (by omega : factor ≠ 0)).ne').mp inside
    have whole : ((49 * factor : ℕ) : ℝ) ≤ radius := by
      have target := (le_div_iff₀ (by norm_num : (0 : ℝ) < 49)).mp bound
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using target
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor whole⟩,
      Nat.coprime_mul_iff_left.mpr ⟨coprime49, coprime⟩⟩, dvd_mul_right _ _⟩

/-- Removing just the multiples of 49 already gives the uniform counting
charge needed for the first-order lower approximation. -/
theorem centralUncut_card_le {radius : ℝ} (nonnegative : 0 ≤ radius) :
    ((sprintChordSquareSupport radius radius).card : ℝ) ≤ (4 / 15) * (1 - 1 / 49) * radius + 2 := by
  let wheel := centralUncutWheel radius
  let multiples := wheel.filter (fun n => 49 ∣ n)
  have subset : multiples ⊆ wheel := filter_subset _ _
  have contained : sprintChordSquareSupport radius radius ⊆ wheel \ multiples := by
    intro n before
    rw [centralUncut_support_eq] at before
    obtain ⟨inside, squarefree, coprime⟩ := mem_filter.mp before
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨inside, coprime⟩, ?_⟩
    intro wrong
    exact (Nat.squarefree_iff_prime_squarefree.mp squarefree) 7 (by decide)
      (show (7 : ℕ) * 7 ∣ n from (mem_filter.mp wrong).2)
  have squareCard := (Nat.cast_le (α := ℝ)).mpr (card_le_card contained)
  rw [card_sdiff_of_subset subset, Nat.cast_sub (card_le_card subset)] at squareCard
  have remove : (multiples.card : ℝ) = tailThirtyCount (radius / 49) := by
    unfold multiples wheel
    rw [centralUncutWheel_49_image, card_image_of_injOn (fun _ _ _ _ equal => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 49) equal),
      centralUncutWheel_card]
  rw [remove, show (wheel.card : ℝ) = tailThirtyCount radius from centralUncutWheel_card radius] at squareCard
  have atRadius := (abs_le.mp (tailThirtyCount_error nonnegative)).2
  have atSmaller := (abs_le.mp (tailThirtyCount_error (show 0 ≤ radius / 49 by positivity))).1
  linarith only [squareCard, atRadius, atSmaller]

theorem centralUncutNormalizer_eq {radius : ℝ} :
    sprintChordSquareNormalizer radius radius =
      centralUncutStageHarmonic (centralUncutFullPrimes radius) radius -
        ((sprintChordSquareSupport radius radius).card : ℝ) / radius := by
  rw [centralUncut_fullStage_eq]
  unfold sprintChordSquareNormalizer sprintChordSquareCoefficient
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

#print axioms centralUncut_fullStage_eq
#print axioms centralUncut_card_le
#print axioms centralUncutNormalizer_eq

end

end UnifiedSievePilot
