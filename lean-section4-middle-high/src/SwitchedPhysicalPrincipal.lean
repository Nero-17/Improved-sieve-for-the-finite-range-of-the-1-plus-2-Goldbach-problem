import SamplePhysicalPriceAssembly
import SwitchedCorePrincipal
import SwitchedMellinLongKernel
import SwitchedLongNormalize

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
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (member : (q, r, s) ∈ switchedAmbientTriples N)
    (rNonzero : revisedUpperLongWeight (log (N : ℝ)) r ≠ 0)
    (sNonzero : revisedUpperLongWeight (log (N : ℝ)) s ≠ 0) :
    let length := log (N : ℝ)
    q ∈ switchedPilotPhysicalShorts length ∧
      (s, r) ∈ (principalLongPrimes length q ×ˢ principalLongPrimes length q) := by
  intro length
  have positive : 0 < length := by dsimp [length]; linarith only [left]
  obtain ⟨allPrimes, _, _, _, _⟩ := mem_filter.mp member
  obtain ⟨qMem, pairMem⟩ := mem_product.mp allPrimes
  obtain ⟨rMem, sMem⟩ := mem_product.mp pairMem
  have qPrime := (mem_filter.mp qMem).2
  have rPrime := (mem_filter.mp rMem).2
  have sPrime := (mem_filter.mp sMem).2
  obtain ⟨qLower, qUpper, rLower, sLower, caps⟩ :=
    switchedPhysical_product_support positive member rNonzero sNonzero
  have qPositive : (0 : ℝ) < q := Nat.cast_pos.mpr qPrime.pos
  have qAfter73 : 73 < q := by
    have point : (77 : ℝ) < exp ((3 / 32 : ℝ) * length) := by
      convert (switched_pilot_geometry left right).2.2.1 using 2 <;> ring
    have cutoff : (3 / 32 : ℝ) * length < log (q : ℝ) := qLower
    have strictly : 77 < q := by exact_mod_cast point.trans ((lt_log_iff_exp_lt qPositive).mp cutoff)
    omega
  have shortEnd : log (q : ℝ) ≤ switchedRadialShortEnd := by
    unfold switchedRadialShortEnd
    change log (q : ℝ) < (17 / 48 : ℝ) * log (N : ℝ) at qUpper
    linarith only [qUpper, right]
  have qAtMost : q ≤ ⌊exp switchedRadialShortEnd⌋₊ :=
    (Nat.le_floor_iff (exp_pos _).le).mpr ((log_le_iff_le_exp qPositive).mp shortEnd)
  have qIn : q ∈ switchedPilotPhysicalShorts length := by
    unfold switchedPilotPhysicalShorts switchedRadialShortIndices
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le qAtMost), qPrime,
      qAfter73⟩, qLower⟩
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
  ((N : ℝ) / 6) * (switchedCollisionFactor radius q * ((3 * length / 2) *
    switchedRadialShortMark length (log (q : ℝ))) / (q : ℝ) / mass)

private theorem principalPhysical_term {N q r s : ℕ}
    (positive : 0 < log (N : ℝ)) (member : (q, r, s) ∈ switchedAmbientTriples N) :
    let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    switchedCorePrimeWeight N (switchedPilotMellinWeight N) (q, r, s) *
      (mass⁻¹ * switchedCollisionFactor radius q) =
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


set_option maxHeartbeats 600000 in
private theorem actualGrid_sum_le (support : Finset (ℕ × ℕ × ℕ)) (shorts : Finset ℕ)
    (longs : ℕ → Finset ℕ) (value : (ℕ × ℕ × ℕ) → ℝ) (outer : ℕ → ℝ)
    (inner : ℕ → ℕ × ℕ → ℝ)
    (positions : ∀ t ∈ support, t.1 ∈ shorts ∧ (t.2.2, t.2.1) ∈ longs t.1 ×ˢ longs t.1)
    (identity : ∀ t ∈ support, value t = outer t.1 * inner t.1 (t.2.2, t.2.1))
    (positive : ∀ q ∈ shorts, ∀ p ∈ longs q ×ˢ longs q, 0 ≤ outer q * inner q p) :
    (∑ t ∈ support, value t) ≤ ∑ q ∈ shorts, ∑ p ∈ longs q ×ˢ longs q, outer q * inner q p := by
  have mapsTo (t : ℕ × ℕ × ℕ) (member : t ∈ support) : t.1 ∈ shorts := (positions t member).1
  rw [← Finset.sum_fiberwise_of_maps_to mapsTo]
  apply sum_le_sum
  intro q qMember
  let fiber := support.filter fun t => t.1 = q
  let reorder (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (t.2.2, t.2.1)
  have injection : Set.InjOn reorder (↑fiber : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨qa, r, s⟩ first ⟨qb, u, v⟩ second matching
    have firstShort := (mem_filter.mp first).2
    have secondShort := (mem_filter.mp second).2
    have pairs := Prod.ext_iff.mp matching
    exact Prod.ext (firstShort.trans secondShort.symm) (Prod.ext pairs.2 pairs.1)
  have included : fiber.image reorder ⊆ longs q ×ˢ longs q := by
    intro pair member
    obtain ⟨t, belongs, rfl⟩ := mem_image.mp member
    obtain ⟨base, short⟩ := mem_filter.mp belongs
    simpa only [reorder, short] using (positions t base).2
  calc
    (∑ t ∈ fiber, value t) = ∑ t ∈ fiber, outer q * inner q (reorder t) := by
      apply sum_congr rfl
      intro t member
      obtain ⟨base, short⟩ := mem_filter.mp member
      simpa only [reorder, short] using identity t base
    _ = ∑ pair ∈ fiber.image reorder, outer q * inner q pair := by rw [Finset.sum_image injection]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg included (fun p member _ => positive q qMember p member)

set_option maxHeartbeats 600000 in
private theorem principalLongColumns_eq_pairSum (N : ℕ) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    ((N : ℝ) / 6) * switchedPilotPhysicalLongPrincipal N =
      ∑ q ∈ switchedPilotPhysicalShorts length,
        ∑ pair ∈ principalLongPrimes length q ×ˢ principalLongPrimes length q,
          principalShortValue N radius q * principalPairValue length q pair := by
  intro length radius
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  unfold switchedPilotPhysicalLongPrincipal
  change ((N : ℝ) / 6) * ((∑ q ∈ switchedPilotPhysicalShorts length, switchedCollisionFactor radius q *
    switchedPilotLongAtom length (log (q : ℝ)) / (q : ℝ)) / mass) = _
  rw [Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl
  intro q _
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  simp only [principalShortValue, switchedPilotLongAtom, principalLongPrimes, principalLongCap,
    pilotLongRampedPrimeColumns, principalPairValue]
  ring

private theorem principalShortValue_nonnegative {N q : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (member : q ∈ switchedPilotPhysicalShorts (log (N : ℝ))) :
    principalShortValue N ⌊switchedRadius (log (N : ℝ))⌋₊ q ≥ 0 := by
  let length := log (N : ℝ)
  let radius := ⌊switchedRadius length⌋₊
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  have positive : 0 < length := by dsimp [length]; linarith only [left]
  obtain ⟨physical, below⟩ := mem_filter.mp member
  have qPrime := (mem_filter.mp physical).2.1
  have qPositive : (0 : ℝ) < q := Nat.cast_pos.mpr qPrime.pos
  have above := (lt_log_iff_exp_lt qPositive).mp below
  have collision := pilotSwitched_collision_control left right qPrime above
  have radiusLower : 689 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos _).le).mpr
    (switched_pilot_geometry left right).1.le
  have massLarge : 2.14905 < mass := switchedPilot_divisorMass_lower radiusLower
  have massPositive : 0 < mass := by linarith only [massLarge]
  have lengthNN : 0 ≤ 3 * length / 2 := by positivity
  unfold principalShortValue
  exact mul_nonneg (by positivity) (div_nonneg (div_nonneg (mul_nonneg collision.2.2.1
    (mul_nonneg lengthNN (switchedRadialShortMark_nonneg _ _))) qPositive.le) massPositive.le)

private theorem principalPairValue_nonnegative {length : ℝ} (large : 25 / 12 < length)
    (q : ℕ) (pair : ℕ × ℕ) : 0 ≤ principalPairValue length q pair := by
  have positive : 0 < length := by linarith only [large]
  simp only [principalPairValue, switchedLongRamp_eq_physical positive]
  have density := (longColumnQuarticWeight_bounds (center := length - log (q : ℝ) -
    log (pair.1 : ℝ)) large (log (pair.2 : ℝ))).1
  exact mul_nonneg (mul_nonneg (div_nonneg (div_nonneg density (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (revisedUpperLongWeight_nonneg _ _)) (revisedUpperLongWeight_nonneg _ _)

set_option maxHeartbeats 800000 in
/-- The actual switched diagonal is bounded by its normalized reciprocal
sum of real ramped quartic prime columns. -/
theorem switchedPilotDiagonal_le_physicalLong {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67) :
    (switchedPilotDiagonal N).re ≤ ((N : ℝ) / 6) * switchedPilotPhysicalLongPrincipal N := by
  let length := log (N : ℝ)
  let radius := ⌊switchedRadius length⌋₊
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  have positive : 0 < length := by dsimp [length]; linarith only [left]
  have large : (25 / 12 : ℝ) < length := by dsimp [length]; linarith only [left]
  have weightNonnegative (t : ℕ × ℕ × ℕ) (_ : t ∈ switchedAmbientTriples N) :
      0 ≤ switchedPilotMellinWeight N t := by
    apply mul_nonneg positive.le
    apply quadraticProfile_nonneg 4 positive
    have harmonic : harmonicPartial 4 = (25 / 12 : ℝ) := by norm_num [harmonicPartial, Finset.sum_range_succ]
    rw [harmonic]
    exact large.le
  let value (t : ℕ × ℕ × ℕ) :=
    switchedCorePrimeWeight N (switchedPilotMellinWeight N) t *
      (mass⁻¹ * switchedCollisionFactor radius t.1)
  have firstBound : (switchedPilotDiagonal N).re ≤ ∑ t ∈ switchedAmbientTriples N, value t :=
    switchedCoreDiagonal_le_collision left right (switchedPilotMellinWeight N) weightNonnegative
  let support := (switchedAmbientTriples N).filter fun t =>
    revisedUpperLongWeight length t.2.1 ≠ 0 ∧ revisedUpperLongWeight length t.2.2 ≠ 0
  have supported :
      (∑ t ∈ switchedAmbientTriples N, value t) = ∑ t ∈ support, value t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro t base outside
    by_cases first : revisedUpperLongWeight (log (N : ℝ)) t.2.1 = 0
    · simp [value, switchedCorePrimeWeight, first]
    · have second : revisedUpperLongWeight (log (N : ℝ)) t.2.2 = 0 := by
        by_contra! nonzero
        exact outside (mem_filter.mpr ⟨base, first, nonzero⟩)
      simp [value, switchedCorePrimeWeight, second]
  have positions (t : ℕ × ℕ × ℕ) (member : t ∈ support) :
      t.1 ∈ switchedPilotPhysicalShorts length ∧
        (t.2.2, t.2.1) ∈ principalLongPrimes length t.1 ×ˢ principalLongPrimes length t.1 := by
    rcases t with ⟨q, r, s⟩
    obtain ⟨ambient, rNonzero, sNonzero⟩ := mem_filter.mp member
    exact principalPhysical_support left right ambient rNonzero sNonzero
  have identity (t : ℕ × ℕ × ℕ) (member : t ∈ support) :
      value t = principalShortValue N radius t.1 * principalPairValue length t.1 (t.2.2, t.2.1) := by
    rcases t with ⟨q, r, s⟩
    have ambient : (q, r, s) ∈ switchedAmbientTriples N := (mem_filter.mp member).1
    exact principalPhysical_term positive ambient
  have comparison := actualGrid_sum_le support (switchedPilotPhysicalShorts length) (principalLongPrimes length)
    value (principalShortValue N radius) (principalPairValue length) positions identity
    (fun q member p _ => mul_nonneg (principalShortValue_nonnegative left right member)
      (principalPairValue_nonnegative large q p))
  rw [principalLongColumns_eq_pairSum]
  exact firstBound.trans (supported.le.trans comparison)

#print axioms switchedPilotDiagonal_le_physicalLong

end

end UnifiedSievePilot

