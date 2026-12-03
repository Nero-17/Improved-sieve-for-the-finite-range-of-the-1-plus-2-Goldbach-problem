import SprintLowSwitchedPrincipalCore

namespace UnifiedSievePilot

open Real Finset ChenMiddle.Conversion ChenSections.SectionFourPrincipal ChenSections.MiddleRevised
open scoped Classical

noncomputable section

private def principalLongCap (length : ℝ) (q : ℕ) : ℝ :=
  max ((65 / 192) * length) (length - log (q : ℝ) - (31 / 96) * length)

private def principalLongPrimes (length : ℝ) (q : ℕ) : Finset ℕ :=
  pilotLongPrimeWindow ((31 / 96) * length) (principalLongCap length q)

private theorem principalLongPrimes_mem {p : ℕ} {gate cap : ℝ}
    (prime : p.Prime) (lower : gate < log (p : ℝ)) (upper : log (p : ℝ) ≤ cap) :
    p ∈ pilotLongPrimeWindow gate cap := by
  have positive : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
  exact mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨(Nat.floor_lt (exp_pos _).le).mpr ((lt_log_iff_exp_lt positive).mp lower),
      (Nat.le_floor_iff (exp_pos _).le).mpr ((log_le_iff_le_exp positive).mp upper)⟩, prime⟩

set_option maxHeartbeats 600000 in
private theorem principalPhysical_support {N q r s : ℕ}
    (lower : 42 ≤ log (N : ℝ))
    (member : (q, r, s) ∈ switchedAmbientTriples N)
    (rNonzero : revisedUpperLongWeight (log (N : ℝ)) r ≠ 0)
    (sNonzero : revisedUpperLongWeight (log (N : ℝ)) s ≠ 0) :
    let length := log (N : ℝ)
    q ∈ sprintSwitchedPhysicalShorts length ∧
      (s, r) ∈ (principalLongPrimes length q ×ˢ principalLongPrimes length q) := by
  intro length
  have positive : 0 < length := by dsimp [length]; linarith only [lower]
  obtain ⟨allPrimes, _, _, _, _⟩ := mem_filter.mp member
  obtain ⟨qMem, pairMem⟩ := mem_product.mp allPrimes
  obtain ⟨rMem, sMem⟩ := mem_product.mp pairMem
  have qPrime := (mem_filter.mp qMem).2
  have rPrime := (mem_filter.mp rMem).2
  have sPrime := (mem_filter.mp sMem).2
  obtain ⟨qLower, qUpper, rLower, sLower, caps⟩ :=
    switchedPhysical_product_support positive member rNonzero sNonzero
  have qPositive : (0 : ℝ) < q := Nat.cast_pos.mpr qPrime.pos
  have qAtMost : q ≤ ⌊exp ((17 / 48 : ℝ) * length)⌋₊ :=
    (Nat.le_floor_iff (exp_pos _).le).mpr
      ((log_le_iff_le_exp qPositive).mp (by
        change log (q : ℝ) < (17 / 48 : ℝ) * length at qUpper
        exact qUpper.le))
  have qIn : q ∈ sprintSwitchedPhysicalShorts length := by
    unfold sprintSwitchedPhysicalShorts
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le qAtMost), qPrime, qLower⟩
  have anchor : log (q : ℝ) / length * length = log (q : ℝ) := div_mul_cancel₀ _ positive.ne'
  obtain ⟨rCap, sCap⟩ := caps (log (q : ℝ) / length) anchor.le
  have simplifyCap : (1 - log (q : ℝ) / length - (31 / 96 : ℝ)) * length =
      length - log (q : ℝ) - (31 / 96) * length := by
    calc
      _ = length - log (q : ℝ) / length * length - (31 / 96) * length := by ring
      _ = _ := by rw [anchor]
  rw [simplifyCap] at rCap sCap
  exact ⟨qIn, mem_product.mpr ⟨principalLongPrimes_mem sPrime sLower
    (sCap.le.trans (le_max_right _ _)), principalLongPrimes_mem rPrime rLower
    (rCap.le.trans (le_max_right _ _))⟩⟩

private def principalPairValue (length : ℝ) (q : ℕ) (primes : ℕ × ℕ) : ℝ :=
  longQuarticPrimePairWeight length (length - log (q : ℝ)) primes.2 primes.1 *
    longColumnLowerRamp ((31 / 96) * length) ((65 / 192) * length) (log (primes.2 : ℝ)) *
    longColumnLowerRamp ((31 / 96) * length) ((65 / 192) * length) (log (primes.1 : ℝ))

private def principalShortValue (N radius : ℕ) (q : ℕ) : ℝ :=
  let length := log (N : ℝ)
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  ((N : ℝ) / 6) * (sprintSwitchedExactCollision radius q * ((3 * length / 2) *
    switchedRadialShortMark length (log (q : ℝ))) / (q : ℝ) / mass)

private theorem principalPhysical_term {N q r s : ℕ}
    (positive : 0 < log (N : ℝ)) (member : (q, r, s) ∈ switchedAmbientTriples N) :
    let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    switchedCorePrimeWeight N (switchedPilotMellinWeight N) (q, r, s) *
      (mass⁻¹ * sprintSwitchedExactCollision radius q) =
    principalShortValue N radius q * principalPairValue (log (N : ℝ)) q (s, r) := by
  intro radius mass
  obtain ⟨allPrimes, below, _, _, _⟩ := mem_filter.mp member
  obtain ⟨qMem, pairMem⟩ := mem_product.mp allPrimes
  obtain ⟨rMem, sMem⟩ := mem_product.mp pairMem
  have identity := switchedQuarticDensity_eq_physicalWeight
    (mem_filter.mp qMem).2.pos (mem_filter.mp rMem).2.pos (mem_filter.mp sMem).2.pos below
  simp only [principalShortValue, principalPairValue, switchedCorePrimeWeight, switchedPilotMellinWeight,
    switchedRadialShortMark, Prod.fst, Prod.snd]
  rw [identity, switchedLongRamp_eq_physical positive, switchedLongRamp_eq_physical positive]
  unfold revisedUpperLongWeight
  ring


set_option maxHeartbeats 1100000 in
private theorem sprintSwitched_principal_eq_pairs (N : ℕ) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    ((N : ℝ) / 6) * sprintSwitchedPhysicalLongPrincipal N =
      ∑ q ∈ sprintSwitchedPhysicalShorts length,
        ∑ pair ∈ principalLongPrimes length q ×ˢ principalLongPrimes length q,
          principalShortValue N radius q * principalPairValue length q pair := by
  intro length radius
  let shorts := sprintSwitchedPhysicalShorts length
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  unfold sprintSwitchedPhysicalLongPrincipal
  change ((N : ℝ) / 6) * ((∑ q ∈ shorts, sprintSwitchedExactCollision radius q *
    switchedPilotLongAtom length (log (q : ℝ)) / (q : ℝ)) / mass) = _
  rw [Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl
  intro q _
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  simp only [principalShortValue, switchedPilotLongAtom, principalLongPrimes, principalLongCap,
    pilotLongRampedPrimeColumns, principalPairValue, Prod.fst, Prod.snd]
  ring

private theorem sprintSwitched_le_groupedSum {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ]
    (source : Finset α) (bins : Finset β) (columns : β → Finset γ)
    (key : α → β) (project : α → γ) (sourceWeight : α → ℝ) (targetWeight : β → γ → ℝ)
    (covered : ∀ t ∈ source, key t ∈ bins ∧ project t ∈ columns (key t))
    (injective : ∀ bin ∈ bins, Set.InjOn project (↑(source.filter (fun t => key t = bin)) : Set α))
    (pointwise : ∀ t ∈ source, sourceWeight t = targetWeight (key t) (project t))
    (nonnegative : ∀ bin ∈ bins, ∀ c ∈ columns bin, 0 ≤ targetWeight bin c) :
    (∑ t ∈ source, sourceWeight t) ≤ ∑ bin ∈ bins, ∑ c ∈ columns bin, targetWeight bin c := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun t member => (covered t member).1)]
  apply sum_le_sum
  intro bin binMember
  let fiber := source.filter fun t => key t = bin
  have included : fiber.image project ⊆ columns bin := by
    intro c member
    obtain ⟨t, belongs, rfl⟩ := mem_image.mp member
    obtain ⟨base, binEq⟩ := mem_filter.mp belongs
    simpa only [binEq] using (covered t base).2
  calc
    (∑ t ∈ fiber, sourceWeight t) = ∑ t ∈ fiber, targetWeight bin (project t) := by
      apply sum_congr rfl
      intro t member
      obtain ⟨base, binEq⟩ := mem_filter.mp member
      simpa only [binEq] using pointwise t base
    _ = ∑ c ∈ fiber.image project, targetWeight bin c := (Finset.sum_image (injective bin binMember)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg included (fun c member _ => nonnegative bin binMember c member)

set_option maxHeartbeats 2200000 in
private theorem sprintSwitched_principal_project {N : ℕ}
    (lower : 42 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    (∑ t ∈ switchedAmbientTriples N, switchedCorePrimeWeight N (switchedPilotMellinWeight N) t *
      (mass⁻¹ * sprintSwitchedExactCollision radius t.1)) ≤
        ((N : ℝ) / 6) * sprintSwitchedPhysicalLongPrincipal N := by
  intro length radius mass
  have positive : 0 < length := by dsimp [length]; linarith only [lower]
  have large : (25 / 12 : ℝ) < length := by dsimp [length]; linarith only [lower]
  let value (t : ℕ × ℕ × ℕ) :=
    switchedCorePrimeWeight N (switchedPilotMellinWeight N) t *
      (mass⁻¹ * sprintSwitchedExactCollision radius t.1)
  obtain ⟨cutoffLower, cutoffLeRadius⟩ := sprintSwitched_geometry lower
  have radiusPositive : 0 < radius := (show 0 < (7 : ℕ) by decide).trans_le
    ((Nat.le_floor_iff (switchedRadius_pos _).le).mpr
      (by exact_mod_cast cutoffLower.le.trans cutoffLeRadius))
  change (∑ t ∈ switchedAmbientTriples N, value t) ≤ _
  let support := (switchedAmbientTriples N).filter fun t =>
    revisedUpperLongWeight length t.2.1 ≠ 0 ∧ revisedUpperLongWeight length t.2.2 ≠ 0
  let shorts := sprintSwitchedPhysicalShorts length
  let reorder (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (t.2.2, t.2.1)
  have geometry (t : ℕ × ℕ × ℕ) (member : t ∈ support) :
      t.1 ∈ shorts ∧ reorder t ∈
        (principalLongPrimes length t.1 ×ˢ principalLongPrimes length t.1) := by
    rcases t with ⟨q, r, s⟩
    obtain ⟨inAmbient, rNonzero, sNonzero⟩ := mem_filter.mp member
    exact principalPhysical_support lower inAmbient rNonzero sNonzero
  have zero (t : ℕ × ℕ × ℕ) (base : t ∈ switchedAmbientTriples N) (outside : t ∉ support) :
      value t = 0 := by
    by_cases first : revisedUpperLongWeight (log (N : ℝ)) t.2.1 = 0
    · simp [value, switchedCorePrimeWeight, first]
    · have second : revisedUpperLongWeight (log (N : ℝ)) t.2.2 = 0 := by
        by_contra! nonzero
        exact outside (mem_filter.mpr ⟨base, first, nonzero⟩)
      simp [value, switchedCorePrimeWeight, second]
  have equalSupport : (∑ t ∈ switchedAmbientTriples N, value t) = ∑ t ∈ support, value t :=
    (sum_subset (filter_subset _ _) zero).symm
  rw [equalSupport, sprintSwitched_principal_eq_pairs N]
  have injection (q : ℕ) (_ : q ∈ shorts) :
      Set.InjOn reorder (↑(support.filter (fun t => t.1 = q)) : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨qa, r, s⟩ first ⟨qb, u, v⟩ second matchPairs
    have firstShort := (mem_filter.mp first).2
    have secondShort := (mem_filter.mp second).2
    have pairs := Prod.ext_iff.mp matchPairs
    exact Prod.ext (firstShort.trans secondShort.symm) (Prod.ext pairs.2 pairs.1)
  have pointwise (t : ℕ × ℕ × ℕ) (member : t ∈ support) :
      value t = principalShortValue N radius t.1 * principalPairValue length t.1 (reorder t) := by
    rcases t with ⟨q, r, s⟩
    exact principalPhysical_term positive (mem_filter.mp member).1
  have targetNonnegative (q : ℕ) (qMember : q ∈ shorts) (pair : ℕ × ℕ)
      (_ : pair ∈ principalLongPrimes length q ×ˢ principalLongPrimes length q) :
      0 ≤ principalShortValue N radius q * principalPairValue length q pair := by
    have outerNonnegative : 0 ≤ principalShortValue N radius q := by
      have qPrime := (mem_filter.mp qMember).2.1
      have qPositive : (0 : ℝ) < q := Nat.cast_pos.mpr qPrime.pos
      have massPositive : 0 < mass :=
        (by norm_num : (0 : ℝ) < 1).trans_le (sprintSwitched_massLower radiusPositive)
      have lengthNN : 0 ≤ 3 * length / 2 := by positivity
      have collisionNN : 0 ≤ sprintSwitchedExactCollision radius q := by
        unfold sprintSwitchedExactCollision
        exact div_nonneg (sq_nonneg _) (sq_nonneg _)
      unfold principalShortValue
      exact mul_nonneg (by positivity) (div_nonneg (div_nonneg (mul_nonneg collisionNN
        (mul_nonneg lengthNN (switchedRadialShortMark_nonneg _ _))) qPositive.le) massPositive.le)
    apply mul_nonneg outerNonnegative
    simp only [principalPairValue, switchedLongRamp_eq_physical positive]
    have density := (longColumnQuarticWeight_bounds (center := length - log (q : ℝ) -
      log (pair.1 : ℝ)) large (log (pair.2 : ℝ))).1
    exact mul_nonneg (mul_nonneg (div_nonneg (div_nonneg density (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (revisedUpperLongWeight_nonneg _ _)) (revisedUpperLongWeight_nonneg _ _)
  exact sprintSwitched_le_groupedSum support shorts
    (fun q => principalLongPrimes length q ×ˢ principalLongPrimes length q)
    Prod.fst reorder value (fun q pair => principalShortValue N radius q * principalPairValue length q pair)
    geometry injection pointwise targetNonnegative

/-- The actual switched diagonal is bounded by the normalized reciprocal
sum of the real ramped quartic long columns. -/
theorem sprintSwitched_diagonal_le_physicalLong {N : ℕ}
    (lower : 42 ≤ log (N : ℝ)) :
    (switchedPilotDiagonal N).re ≤ ((N : ℝ) / 6) * sprintSwitchedPhysicalLongPrincipal N := by
  let length := log (N : ℝ)
  let radius := ⌊switchedRadius length⌋₊
  have positive : 0 < length := by dsimp [length]; linarith only [lower]
  have large : (25 / 12 : ℝ) < length := by dsimp [length]; linarith only [lower]
  have weightNonnegative (t : ℕ × ℕ × ℕ) (_ : t ∈ switchedAmbientTriples N) :
      0 ≤ switchedPilotMellinWeight N t := by
    apply mul_nonneg positive.le
    apply quadraticProfile_nonneg 4 positive
    have harmonic : harmonicPartial 4 = (25 / 12 : ℝ) := by norm_num [harmonicPartial, Finset.sum_range_succ]
    rw [harmonic]
    exact large.le
  obtain ⟨cutoffLower, cutoffLeRadius⟩ := sprintSwitched_geometry lower
  have radiusPositive : 0 < radius := (show 0 < (7 : ℕ) by decide).trans_le
    ((Nat.le_floor_iff (switchedRadius_pos _).le).mpr
      (by exact_mod_cast cutoffLower.le.trans cutoffLeRadius))
  exact (sprintSwitched_coreDiagonal (N := N) radiusPositive (switchedPilotMellinWeight N)
    weightNonnegative).trans (sprintSwitched_principal_project lower)


#print axioms sprintSwitched_diagonal_le_physicalLong

end

end UnifiedSievePilot
