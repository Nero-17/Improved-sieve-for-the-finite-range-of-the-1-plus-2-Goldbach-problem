import SprintTailOrdinaryWheelHarmonic
import SprintTailOrdinaryWheel
import SprintTailOrdinaryWheelBounds
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Real Finset
open scoped Classical

noncomputable section

private def quotientCorrectionPrime (p : ℕ) : ℝ := 2 / ((p : ℝ) * ((p : ℝ) - 2))

private def quotientCorrection (factors : Finset ℕ) : ℝ := ∏ p ∈ factors, quotientCorrectionPrime p

private theorem correctionPrime_nonneg {p : ℕ} (large : 5 < p) : 0 ≤ quotientCorrectionPrime p := by
  have lower : (5 : ℝ) < p := by exact_mod_cast large
  exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith only [lower]))

private theorem correction_mass_le (primes : Finset ℕ) (large : ∀ p ∈ primes, p.Prime ∧ 5 < p) :
    (∑ factors ∈ primes.powerset.erase ∅, quotientCorrection factors) ≤ 0.164 := by
  have point (p : ℕ) (member : p ∈ primes) : quotientCorrectionPrime p ≤ (14 / 5) * (1 / (p : ℝ)^2) := by
    have pLarge : (7 : ℝ) ≤ p := by
      have facts := large p member
      have prime := facts.1
      have above := facts.2
      have notSix : ¬Nat.Prime 6 := by decide
      have pLarge : 7 ≤ p := by
        by_contra! below
        have equal : p = 6 := by omega
        exact notSix (equal ▸ prime)
      exact_mod_cast pLarge
    have pPos : (0 : ℝ) < p := by linarith only [pLarge]
    have denominator : 0 < (p : ℝ) - 2 := by linarith only [pLarge]
    have ratio : (p : ℝ) / ((p : ℝ) - 2) ≤ 7 / 5 := by
      apply (div_le_iff₀ denominator).mpr
      linarith only [pLarge]
    calc
      _ = (2 * ((p : ℝ) / ((p : ℝ) - 2))) * (1 / (p : ℝ)^2) := by
        unfold quotientCorrectionPrime
        field_simp [pPos.ne', denominator.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [ratio]) (by positivity)
  have exponent : (∑ p ∈ primes, quotientCorrectionPrime p) ≤ 0.1512 := by
    refine (sum_le_sum point).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (sprintTail_primeInverseSquare_le large) (by norm_num)).trans_eq (by norm_num)
  have before : (∏ p ∈ primes, (1 + quotientCorrectionPrime p)) ≤ exp 0.1512 := by
    calc
      _ ≤ ∏ p ∈ primes, exp (quotientCorrectionPrime p) := prod_le_prod₀
        (fun p member => add_nonneg zero_le_one (correctionPrime_nonneg (large p member).2))
        (fun p _ => by simpa only [add_comm] using add_one_le_exp (quotientCorrectionPrime p))
      _ = exp (∑ p ∈ primes, quotientCorrectionPrime p) := (exp_sum ..).symm
      _ ≤ _ := exp_le_exp.mpr exponent
  have directed : exp 0.1512 ≤ (1.164 : ℝ) := by
    have approximation := ordinaryRationalExp_sound (argument := 189 / 1250) (scale := 1) (terms := 8)
      (by norm_num) (by norm_num) (by decide) (by decide)
    have check : (ordinaryRationalExp (189 / 1250) 1 8).2 ≤ (291 / 250 : ℚ) := by decide +kernel
    have exact := approximation.2.trans ((Rat.cast_le (K := ℝ)).mpr check)
    norm_num at exact ⊢
    exact exact
  rw [prod_one_add] at before
  have expanded := sum_erase_add (s := primes.powerset) (f := quotientCorrection) (mem_powerset.mpr (empty_subset primes))
  change (∑ factors ∈ primes.powerset.erase ∅, quotientCorrection factors) + quotientCorrection ∅ =
    ∑ factors ∈ primes.powerset, quotientCorrection factors at expanded
  simp only [quotientCorrection, prod_empty] at expanded
  change (∑ factors ∈ primes.powerset.erase ∅, quotientCorrection factors) + 1 =
    ∑ factors ∈ primes.powerset, quotientCorrection factors at expanded
  change (∑ factors ∈ primes.powerset, quotientCorrection factors) ≤ exp 0.1512 at before
  rw [← expanded] at before
  linarith only [before.trans directed]

private theorem wheel_harmonic_eq (bound : ℝ) :
    (∑ q ∈ sprintTailWheelThirty bound, (q : ℝ)⁻¹) = tailThirtyHarmonic bound := by
  have sets : sprintTailWheelThirty bound = (Icc 1 ⌊bound⌋₊).filter (fun q : ℕ => q.Coprime 30) := by
    ext q
    simp only [sprintTailWheelThirty, mem_filter, mem_range, Nat.lt_succ_iff, mem_Icc]
    constructor
    · rintro ⟨below, coprime⟩
      have positive : 1 ≤ q := by
        by_contra! zero
        have eq : q = 0 := by omega
        rw [eq] at coprime
        exact (by decide : ¬(0 : ℕ).Coprime 30) coprime
      exact ⟨⟨positive, below⟩, coprime⟩
    · rintro ⟨⟨_, below⟩, coprime⟩
      exact ⟨below,coprime⟩
  rw [sets, sum_filter]
  rfl

private theorem tailWheelHarmonic_small {bound : ℝ} (nonnegative : 0 ≤ bound) (small : bound < 7) :
    tailThirtyHarmonic bound ≤ 1 := by
  have included : sprintTailWheelThirty bound ⊆ {1} := by
    intro n member
    obtain ⟨within, unit⟩ := mem_filter.mp member
    have nBound : n < 7 := by
      have floor := (Nat.floor_lt nonnegative).mpr small
      exact (Nat.lt_succ_iff.mp (mem_range.mp within)).trans_lt floor
    have check : ∀ n : Fin 7, n.val.Coprime 30 → n.val = 1 := by decide +kernel
    exact mem_singleton.mpr (check ⟨n,nBound⟩ unit)
  rw [← wheel_harmonic_eq]
  refine (sum_le_sum_of_subset_of_nonneg included (fun j _ _ => inv_nonneg.mpr (Nat.cast_nonneg j))).trans_eq ?_
  simp

private theorem wheelHarmonic_transport {bound : ℝ} (large : (7 : ℝ) ≤ bound) {factor : ℕ}
    (factorLarge : 7 ≤ factor) : tailThirtyHarmonic (bound / factor) ≤ 1 + (4 / 15) * log (bound / 7) := by
  have factorPositive : (0 : ℝ) < factor := Nat.cast_pos.mpr (by omega)
  have factorReal : (7 : ℝ) ≤ factor := Nat.cast_le.mpr factorLarge
  have boundPositive : 0 < bound := by linarith only [large]
  have quotientPositive := div_pos boundPositive factorPositive
  have logNonnegative : 0 ≤ log (bound / 7) := log_nonneg ((one_le_div (by norm_num)).mpr large)
  by_cases small : bound / (factor : ℝ) < 7
  · exact (tailWheelHarmonic_small quotientPositive.le small).trans (by linarith only [logNonnegative])
  have definite := sprintTailOrdinaryWheelHarmonic_le (le_of_not_gt small)
  have logShift : (0.21 : ℝ) ≤ (4 / 15) * log (factor : ℝ) := by
    have seven : (1 : ℝ) ≤ log 7 := by
      have ordered := ordinaryRationalExp_sound (argument := 1) (scale := 1) (terms := 8)
        (by norm_num) (by norm_num) (by decide) (by decide)
      have numerical : (ordinaryRationalExp 1 1 8).2 ≤ 7 := by decide +kernel
      have expUpper := ordered.2.trans ((Rat.cast_le (K := ℝ)).mpr numerical)
      norm_num at expUpper
      simpa only [log_exp] using log_le_log (exp_pos 1) expUpper
    have order := log_le_log (by norm_num : (0 : ℝ) < 7) factorReal
    linarith only [seven, order]
  rw [log_div quotientPositive.ne' (by norm_num), log_div boundPositive.ne' factorPositive.ne'] at definite
  rw [log_div boundPositive.ne' (by norm_num)]
  linarith only [definite, logShift]

private theorem quotientExpansion {index : ℕ} (squarefree : Squarefree index)
    (large : ∀ p ∈ index.primeFactors, 5 < p) :
    1 / sprintChordSquareFactor index = ∑ chosen ∈ index.primeFactors.powerset,
      quotientCorrection chosen * ((index / (∏ p ∈ chosen, p) : ℕ) : ℝ)⁻¹ := by
  have indexPos : (0 : ℝ) < index := Nat.cast_pos.mpr (Nat.pos_of_ne_zero squarefree.ne_zero)
  have factorPos (p : ℕ) (member : p ∈ index.primeFactors) : (0 : ℝ) < (p : ℝ) - 2 := by
    have largeReal : (5 : ℝ) < p := by exact_mod_cast large p member
    linarith only [largeReal]
  have factorNonzero : sprintChordSquareFactor index ≠ 0 :=
    (prod_pos factorPos).ne'
  have product : (∏ p ∈ index.primeFactors, (1 + 2 / ((p : ℝ) - 2))) = (index : ℝ) / sprintChordSquareFactor index := by
    calc
      _ = ∏ p ∈ index.primeFactors, (p : ℝ) / ((p : ℝ) - 2) := by
        apply prod_congr rfl
        intro p member
        field_simp [(factorPos p member).ne']
        ring
      _ = _ := by
        rw [prod_div_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree squarefree]
        rfl
  calc
    _ = (index : ℝ)⁻¹ * (∏ p ∈ index.primeFactors, (1 + 2 / ((p : ℝ) - 2))) := by
      rw [product]
      field_simp [indexPos.ne', factorNonzero]
    _ = _ := by
      rw [prod_one_add, mul_sum]
      apply sum_congr rfl
      intro chosen member
      have divides : (∏ p ∈ chosen, p) ∣ index := by
        rw [← Nat.prod_primeFactors_of_squarefree squarefree]
        exact prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp member)
      have factorPositive : 0 < ∏ p ∈ chosen, p :=
        prod_pos fun p pp => (Nat.prime_of_mem_primeFactors (mem_powerset.mp member pp)).pos
      have factorCast : (0 : ℝ) < ((∏ p ∈ chosen, p : ℕ) : ℝ) := Nat.cast_pos.mpr factorPositive
      have quotientCast : (0 : ℝ) < ((index / (∏ p ∈ chosen, p) : ℕ) : ℝ) := by
        exact Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero squarefree.ne_zero) divides) factorPositive)
      have identity : ((index / (∏ p ∈ chosen, p) : ℕ) : ℝ) * ((∏ p ∈ chosen, p : ℕ) : ℝ) = index := by
        exact_mod_cast Nat.div_mul_cancel divides
      have split : quotientCorrection chosen = (∏ p ∈ chosen, 2 / ((p : ℝ) - 2)) / ((∏ p ∈ chosen, p : ℕ) : ℝ) := by
        unfold quotientCorrection quotientCorrectionPrime
        rw [Nat.cast_prod, ← prod_div_distrib]
        apply prod_congr rfl
        intro p _
        rw [div_div, mul_comm]
      rw [split]
      field_simp [indexPos.ne', factorCast.ne', quotientCast.ne']
      linear_combination (∏ p ∈ chosen, 2 / ((p : ℝ) - 2)) * identity

private theorem smallQuotientPrime : ∀ p : Fin 6, p.val.Prime → p.val ∣ 30 := by decide +kernel

set_option maxHeartbeats 1500000 in
/-- The nonunit quotient column is bounded by the ordinary wheel harmonic
estimate and a uniformly summable Euler correction. -/
theorem sprintTailOrdinaryQuotientHarmonic_excess {bound : ℝ} (large : (7 : ℝ) ≤ bound) :
    (∑ index ∈ (sprintChordSquareSupport bound bound).filter (fun index => 1 < index),
        1 / sprintChordSquareFactor index) ≤ 0.374 + 0.311 * log (bound / 7) := by
  let support := (sprintChordSquareSupport bound bound).filter (fun index => 1 < index)
  let primes := (range (⌊bound⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 5 < p)
  let groupDivisor (chosen : Finset ℕ) := ∏ p ∈ chosen, p
  let family (chosen : Finset ℕ) := support.filter (fun index => chosen ⊆ index.primeFactors)
  let quotientHarmonic (chosen : Finset ℕ) := ∑ index ∈ family chosen, ((index / groupDivisor chosen : ℕ) : ℝ)⁻¹
  have boundPositive : 0 < bound := by linarith only [large]
  have primeFacts (p : ℕ) (member : p ∈ primes) : p.Prime ∧ 5 < p := (mem_filter.mp member).2
  have supportData (index : ℕ) (member : index ∈ support) :
      (index : ℝ) ≤ bound ∧ Squarefree index ∧ index.Coprime 30 ∧ 1 < index := by
    obtain ⟨inSquare, bigger⟩ := mem_filter.mp member
    obtain ⟨inRange, squarefree, coprime, _⟩ := mem_filter.mp inSquare
    exact ⟨(Nat.le_floor_iff boundPositive.le).mp (Nat.lt_succ_iff.mp (mem_range.mp inRange)),
      squarefree, coprime, bigger⟩
  have supports (index : ℕ) (member : index ∈ support) : index.primeFactors ⊆ primes := by
    intro p factor
    have data := supportData index member
    obtain ⟨prime, divides, nonzero⟩ := Nat.mem_primeFactors.mp factor
    have pLarge : 5 < p := by
      by_contra! small
      have head := smallQuotientPrime ⟨p, by omega⟩ prime
      have bad := Nat.dvd_gcd divides head
      rw [data.2.2.1.gcd_eq_one] at bad
      exact prime.not_dvd_one bad
    have pBound := (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides)).trans data.1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor pBound)), prime, pLarge⟩
  have groupNonnegative (chosen : Finset ℕ) (member : chosen ∈ primes.powerset) : 0 ≤ quotientCorrection chosen :=
    prod_nonneg fun p pMem => correctionPrime_nonneg (primeFacts p (mem_powerset.mp member pMem)).2
  have expand : (∑ index ∈ support, 1 / sprintChordSquareFactor index) =
      ∑ chosen ∈ primes.powerset, quotientCorrection chosen * quotientHarmonic chosen := by
    calc
      _ = ∑ index ∈ support, ∑ chosen ∈ index.primeFactors.powerset,
          quotientCorrection chosen * ((index / groupDivisor chosen : ℕ) : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro index member
        exact quotientExpansion (supportData index member).2.1
          (fun p pMem => (primeFacts p (supports index member pMem)).2)
      _ = ∑ index ∈ support, ∑ chosen ∈ primes.powerset,
          if chosen ⊆ index.primeFactors then quotientCorrection chosen * ((index / groupDivisor chosen : ℕ) : ℝ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro index member
        rw [← sum_filter]
        congr 1
        ext chosen
        simp only [mem_filter, mem_powerset]
        exact ⟨fun subset => ⟨subset.trans (supports index member), subset⟩, fun both => both.2⟩
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro chosen _
        unfold quotientHarmonic family
        rw [mul_sum, Finset.sum_filter (s := support)]
  have emptyBound : quotientHarmonic ∅ ≤ tailThirtyHarmonic bound - 1 := by
    have insertOne : insert 1 support ⊆ sprintTailWheelThirty bound := by
      intro index member
      rcases mem_insert.mp member with rfl | inside
      · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor
          (show ((1 : ℕ) : ℝ) ≤ bound by exact_mod_cast (show (1 : ℝ) ≤ bound by linarith only [large])))), by decide⟩
      · have data := supportData index inside
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor data.1)), data.2.2.1⟩
    have notOne : 1 ∉ support := by
      intro member
      exact (lt_irrefl 1 (supportData 1 member).2.2.2)
    have compared := sum_le_sum_of_subset_of_nonneg (f := fun index : ℕ => (index : ℝ)⁻¹)
      insertOne (fun index _ _ => inv_nonneg.mpr (Nat.cast_nonneg index))
    rw [wheel_harmonic_eq, sum_insert notOne] at compared
    simp only [Nat.cast_one, inv_one] at compared
    unfold quotientHarmonic groupDivisor family
    rw [show support.filter (fun index => ∅ ⊆ index.primeFactors) = support from
      filter_eq_self.mpr (fun _ _ => empty_subset _)]
    simp only [prod_empty, Nat.div_one]
    linarith only [compared]
  have nonemptyBound (chosen : Finset ℕ) (member : chosen ∈ primes.powerset.erase ∅) :
      quotientHarmonic chosen ≤ 1 + (4 / 15) * log (bound / 7) := by
    have chosenSub := mem_powerset.mp (mem_erase.mp member).2
    have primePos (p : ℕ) (pMem : p ∈ chosen) : 0 < p := (primeFacts p (chosenSub pMem)).1.pos
    have divisorPositive : 0 < groupDivisor chosen := prod_pos primePos
    have divisorLarge : 7 ≤ groupDivisor chosen := by
      obtain ⟨p, pMem⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp member).1
      have facts := primeFacts p (chosenSub pMem)
      have prime := facts.1
      have above := facts.2
      have notSix : ¬Nat.Prime 6 := by decide
      have pLarge : 7 ≤ p := by
        by_contra! below
        have equal : p = 6 := by omega
        exact notSix (equal ▸ prime)
      exact pLarge.trans (Nat.le_of_dvd divisorPositive (dvd_prod_of_mem _ pMem))
    let mapQuotient (index : ℕ) := index / groupDivisor chosen
    have factorization (index : ℕ) (inside : index ∈ family chosen) : mapQuotient index * groupDivisor chosen = index := by
      have indexData := supportData index (mem_filter.mp inside).1
      apply Nat.div_mul_cancel
      unfold groupDivisor
      rw [← Nat.prod_primeFactors_of_squarefree indexData.2.1]
      exact prod_dvd_prod_of_subset _ _ _ (mem_filter.mp inside).2
    have injection : Set.InjOn mapQuotient (family chosen) := by
      intro left leftMem right rightMem equal
      rw [← factorization left leftMem, ← factorization right rightMem, equal]
    have included : (family chosen).image mapQuotient ⊆ sprintTailWheelThirty (bound / groupDivisor chosen) := by
      intro q qMem
      obtain ⟨index, member, rfl⟩ := mem_image.mp qMem
      have data := supportData index (mem_filter.mp member).1
      have equation : (mapQuotient index : ℝ) * (groupDivisor chosen : ℝ) = index := by
        exact_mod_cast factorization index member
      have quotientBound := (le_div_iff₀ (Nat.cast_pos.mpr divisorPositive)).mpr (equation.le.trans data.1)
      have divides : mapQuotient index ∣ index := ⟨groupDivisor chosen, (factorization index member).symm⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor quotientBound)),
        data.2.2.1.coprime_dvd_left divides⟩
    calc
      _ = ∑ q ∈ (family chosen).image mapQuotient, (q : ℝ)⁻¹ := by unfold quotientHarmonic; rw [sum_image injection]
      _ ≤ ∑ q ∈ sprintTailWheelThirty (bound / groupDivisor chosen), (q : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg included (fun q _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
      _ = _ := wheel_harmonic_eq _
      _ ≤ _ := wheelHarmonic_transport large divisorLarge
  let remaining := primes.powerset.erase ∅
  have logNN : 0 ≤ log (bound / 7) := log_nonneg ((one_le_div (by norm_num)).mpr large)
  have remainPrice : (∑ chosen ∈ remaining, quotientCorrection chosen * quotientHarmonic chosen) ≤
      0.164 * (1 + (4 / 15) * log (bound / 7)) := by
    calc
      _ ≤ ∑ chosen ∈ remaining, quotientCorrection chosen * (1 + (4 / 15) * log (bound / 7)) :=
        sum_le_sum fun chosen member => mul_le_mul_of_nonneg_left (nonemptyBound chosen member)
          (groupNonnegative chosen (mem_erase.mp member).2)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (correction_mass_le primes primeFacts) (by positivity)
  have partition := sum_erase_add (s := primes.powerset) (f := fun chosen => quotientCorrection chosen * quotientHarmonic chosen)
    (mem_powerset.mpr (empty_subset primes))
  change (∑ chosen ∈ remaining, quotientCorrection chosen * quotientHarmonic chosen) +
    quotientCorrection ∅ * quotientHarmonic ∅ = _ at partition
  rw [show quotientCorrection ∅ = 1 by simp [quotientCorrection], one_mul] at partition
  rw [expand, ← partition]
  have emptyPrice := emptyBound.trans (sprintTailOrdinaryWheelHarmonic_le large)
  have total := add_le_add remainPrice emptyPrice
  nlinarith only [total, logNN]

#print axioms sprintTailOrdinaryQuotientHarmonic_excess

end

end UnifiedSievePilot
