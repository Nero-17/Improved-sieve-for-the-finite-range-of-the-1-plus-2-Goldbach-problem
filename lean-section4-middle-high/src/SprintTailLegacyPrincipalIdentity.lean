import SprintTailSwitchedLegacyDecompose
import SprintTailSwitchedShortUnit
import SwitchedCoreDiagonal

namespace UnifiedSievePilot

open Finset Real ChenSections.MiddleRevised ChenSections.PrimitiveCharacters DirichletCharacter
open scoped Classical

noncomputable section

private def principalHeadFactor (N : ℕ) (head : Finset ℕ) : ℂ :=
  (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N head : ℝ) : ℂ) /
    ((commonFrequencyHeadModulus head).totient : ℂ)

theorem sprintTailSwitched_principalHeadDensity_eq (N : ℕ) :
    upperSwitchSelbergHeadDensity N = ordinaryHeadVolume N := by
  unfold ordinaryHeadVolume upperSwitchSelbergHeadDensity
  rw [density_product_eq_filter N ordinaryHeadPrimes
    (fun p member => ((mem_ordinaryHeadPrimes_iff p).mp member).1)]
  rfl

private theorem principalFamily_empty {N : ℕ} {level : ℝ} (head : Finset ℕ) (pair : UpperSwitchSelbergPair)
    (admissible : pair.IsAdmissible N level)
    (nonprincipal : pair.primitiveModulus ≠ 1) :
    upperSwitchSelbergPrincipalCharacters head pair = ∅ := by
  let : NeZero pair.primitiveModulus := ⟨(UpperSwitchSelbergPair.primitiveModulus_squarefree admissible).ne_zero⟩
  ext characters
  simp only [upperSwitchSelbergPrincipalCharacters, mem_filter, notMem_empty, iff_false]
  rintro ⟨member, rfl⟩
  have primitive : (1 : DirichletCharacter ℂ pair.primitiveModulus) ∈ primitiveFamily pair.primitiveModulus :=
    (mem_product.mp member).2
  have levelOne : pair.primitiveModulus = 1 := by
    simpa [primitiveFamily, DirichletCharacter.isPrimitive_def, conductor_one, eq_comm] using primitive
  exact nonprincipal levelOne

private theorem principalDiagonal_shape {N d : ℕ} {level : ℝ}
    (member : d ∈ upperSwitchSelbergIndices N level) :
    let diagonal : UpperSwitchSelbergPair := ⟨d, d, ∅⟩
    diagonal.primitiveModulus = 1 ∧ diagonal.r = d ∧ diagonal.sign = 1 ∧ diagonal.weight = upperSwitchSelbergWeight d := by
  intro diagonal
  have squarefree := (mem_upperSwitchSelbergIndices.mp member).2.2.1
  have admissible : diagonal.IsAdmissible N level := ⟨member, member, empty_subset _⟩
  have one := (UpperSwitchSelbergPair.primitiveModulus_eq_one_iff admissible).mpr ⟨rfl, rfl⟩
  refine ⟨one, ?_, ?_, ?_⟩
  · simp [diagonal, UpperSwitchSelbergPair.r, UpperSwitchSelbergPair.principalPrimes,
      UpperSwitchSelbergPair.common, Nat.prod_primeFactors_of_squarefree squarefree]
  · simp [diagonal, UpperSwitchSelbergPair.sign, UpperSwitchSelbergPair.activePrimes,
      UpperSwitchSelbergPair.firstOnly, UpperSwitchSelbergPair.secondOnly]
  · have mask : diagonal.r = d := by
      simp [diagonal, UpperSwitchSelbergPair.r, UpperSwitchSelbergPair.principalPrimes,
        UpperSwitchSelbergPair.common, Nat.prod_primeFactors_of_squarefree squarefree]
    simp [UpperSwitchSelbergPair.weight, mask, one, diagonal, upperSwitchSelbergWeight]

private theorem principalHeadWeight_zero {N : ℕ} {head : Finset ℕ}
    (headMember : head ∈ upperSwitchSelbergHeadPrimes.powerset)
    (unit : ¬ N.Coprime (commonFrequencyHeadModulus head)) :
    commonFrequencyHeadWeight N head = 0 := by
  have some : ∃ p ∈ head, ¬ N.Coprime p := by
    by_contra! all
    exact unit (by exact Nat.coprime_prod_right_iff.mpr all)
  obtain ⟨p, chosen, notCoprime⟩ := some
  have pHead := mem_powerset.mp headMember chosen
  have prime := (upperSwitchSelbergHeadPrimes_facts pHead).1
  have divides : p ∣ N := by
    by_contra notDivides
    exact notCoprime (prime.coprime_iff_not_dvd.mpr notDivides).symm
  unfold commonFrequencyHeadWeight
  apply prod_eq_zero pHead
  simp [chosen, divides]

private theorem principalBlock_on_diagonal {N m d : ℕ} {level : ℝ} {head : Finset ℕ}
    (headMember : head ∈ upperSwitchSelbergHeadPrimes.powerset)
    (member : d ∈ upperSwitchSelbergIndices N level) (headUnit : m.Coprime 105) :
    let diagonal : UpperSwitchSelbergPair := ⟨d, d, ∅⟩
    upperSwitchSelbergSpectralBlock N m head diagonal (upperSwitchSelbergPrincipalCharacters head diagonal) =
      principalHeadFactor N head * ((upperSwitchSelbergWeight d : ℂ) * (if m.Coprime d then 1 else 0)) := by
  intro diagonal
  obtain ⟨tailOne, mask, phase, weight⟩ := principalDiagonal_shape member
  change diagonal.primitiveModulus = 1 at tailOne
  change diagonal.r = d at mask
  change diagonal.sign = 1 at phase
  change diagonal.weight = upperSwitchSelbergWeight d at weight
  by_cases unit : N.Coprime (commonFrequencyHeadModulus head)
  · let : NeZero (commonFrequencyHeadModulus head) := ⟨(commonFrequency_head_modulus_pos headMember).ne'⟩
    let : NeZero diagonal.primitiveModulus := ⟨by rw [tailOne]; decide⟩
    have principal : ((1, 1) : UpperSwitchSelbergCharacters head diagonal) ∈
        upperSwitchSelbergPrincipalCharacters head diagonal := by
      simp [upperSwitchSelbergPrincipalCharacters, upperSwitchSelbergCharacterFamily, primitiveFamily,
        DirichletCharacter.isPrimitive_def, conductor_one, tailOne]
    have valueOne (input : ℕ) (coprime : input.Coprime (commonFrequencyHeadModulus head)) :
        upperSwitchSelbergGluedCharacter (selected := head) (pair := diagonal) (1, 1) input = 1 := by
      have tailUnit : input.Coprime diagonal.primitiveModulus := by simp [tailOne]
      rw [upperSwitchSelbergGluedCharacter_apply,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr coprime),
        MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr tailUnit), mul_one]
    unfold upperSwitchSelbergSpectralBlock
    rw [sum_eq_single_of_mem _ principal]
    · simp [principalHeadFactor, upperSwitchSelbergSpectralPhase, phase, weight, mask, valueOne N unit,
        valueOne m (headUnit.of_dvd_right (commonFrequency_head_modulus_dvd headMember)), mul_assoc]
    · intro characters belongs different
      simp only [upperSwitchSelbergPrincipalCharacters, mem_filter] at belongs
      exact (different belongs.2).elim
  · have zero := principalHeadWeight_zero headMember unit
    simp [upperSwitchSelbergSpectralBlock, principalHeadFactor, zero]

private theorem principalPrime_unit {p : ℕ} (prime : p.Prime) (large : 7 < p) :
    p.Coprime 105 := by
  have coprime (small : ℕ) (positive : 0 < small) (bound : small ≤ 7) : p.Coprime small :=
    prime.coprime_iff_not_dvd.mpr fun divides =>
      (not_le_of_gt (bound.trans_lt large)) (Nat.le_of_dvd positive divides)
  exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
    ⟨coprime 3 (by decide) (by decide), coprime 5 (by decide) (by decide)⟩, coprime 7 (by decide) (by decide)⟩

private def legacyPrincipalBlock {N : ℕ} (lower : 90 ≤ log (N : ℝ))
    (head : Finset ℕ) (pair : UpperSwitchSelbergPair) : ℂ :=
  upperSwitchSelbergSpectralBlockValue N head pair (upperSwitchSelbergPrincipalCharacters head pair)
    (commonFrequencyLowPrimeValue lower pair.r)

private theorem legacyPrincipalBlock_zero {N : ℕ} {level : ℝ} (lower : 90 ≤ log (N : ℝ))
    (head : Finset ℕ) (pair : UpperSwitchSelbergPair) (admissible : pair.IsAdmissible N level)
    (nonprincipal : ¬ (pair.first = pair.second ∧ pair.selected = ∅)) :
    legacyPrincipalBlock lower head pair = 0 := by
  have tailNonprincipal : pair.primitiveModulus ≠ 1 :=
    fun equal => nonprincipal ((UpperSwitchSelbergPair.primitiveModulus_eq_one_iff admissible).mp equal)
  simp [legacyPrincipalBlock, upperSwitchSelbergSpectralBlockValue,
    principalFamily_empty head pair admissible tailNonprincipal]

private theorem principalBlock_weighted_diagonal {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusLower : 7 ≤ radius) (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ)))
    (head : Finset ℕ) (headMember : head ∈ upperSwitchSelbergHeadPrimes.powerset)
    (factors : Finset ℕ) (member : factors ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius) :
    let stripped := factors \ switchedMissingPrimes N radius
    let index := ∏ p ∈ stripped, p
    let primes := (range N).filter Nat.Prime
    ((log (N : ℝ) : ℝ) : ℂ) * legacyPrincipalBlock lower head ⟨index, index, ∅⟩ =
      principalHeadFactor N head * (switchedDivisorWeight stripped : ℂ) *
        ∑ t ∈ primes ×ˢ (primes ×ˢ primes),
          ((sprintTailSwitchedSmoothWeight lower t * switchedShortUnitGate N radius t.1 factors : ℝ) : ℂ) := by
  intro stripped index primes
  let diagonal : UpperSwitchSelbergPair := ⟨index, index, ∅⟩
  let triples := primes ×ˢ (primes ×ˢ primes)
  have eligible := mem_powerset.mp (mem_filter.mp member).1
  obtain ⟨strippedMember, strippedCoprime⟩ := sprintTailSwitched_strippedIndex (N := N) member
  obtain ⟨indexFact, indexSupport⟩ := sprintTailSwitched_oldIndex (level := (radius : ℝ)) le_rfl
    strippedMember strippedCoprime
  have indexMember : index ∈ upperSwitchSelbergIndices N (radius : ℝ) :=
    mem_upperSwitchSelbergIndices.mpr indexFact
  have admissible : diagonal.IsAdmissible N (radius : ℝ) := ⟨indexMember, indexMember, empty_subset _⟩
  have indexWeight : upperSwitchSelbergWeight index = switchedDivisorWeight stripped := by
    unfold upperSwitchSelbergWeight switchedDivisorWeight
    rw [indexSupport]
  have mask : diagonal.r = index := (principalDiagonal_shape indexMember).2.1
  unfold legacyPrincipalBlock
  rw [← sprintTailSwitched_legacyBlock_weighted lower NPositive radiusBelow head diagonal admissible
    (upperSwitchSelbergPrincipalCharacters head diagonal)]
  rw [mul_sum]
  apply sum_congr rfl
  intro t member
  rcases t with ⟨q, p, s⟩
  by_cases zero : sprintTailSwitchedSmoothWeight lower (q,p,s) = 0
  · simp [zero]
  obtain ⟨qMember, otherMembers⟩ := mem_product.mp member
  obtain ⟨pMember, sMember⟩ := mem_product.mp otherMembers
  have qPrime := (mem_filter.mp qMember).2
  have pPrime := (mem_filter.mp pMember).2
  have sPrime := (mem_filter.mp sMember).2
  obtain ⟨qAbove, pAbove, sAbove, _, _⟩ :=
    sprintTailSwitched_smoothWeight_support lower NPositive radiusBelow qPrime pPrime sPrime zero
  have unit : (q * p * s).Coprime 105 := Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨principalPrime_unit qPrime qAbove,
      principalPrime_unit pPrime (radiusLower.trans_lt pAbove)⟩,
      principalPrime_unit sPrime (radiusLower.trans_lt sAbove)⟩
  have productGate := upperSwitchSelbergPrincipalMask_product_iff (q := q) admissible pPrime sPrime
    (by exact_mod_cast pAbove) (by exact_mod_cast sAbove)
  rw [mask] at productGate
  have actualGate := sprintTailSwitched_shortUnit_eq_old (N := N) factors qPrime eligible
  change _ = if q.Coprime index then 1 else 0 at actualGate
  rw [principalBlock_on_diagonal headMember indexMember unit, indexWeight, actualGate]
  by_cases shortUnit : q.Coprime index
  · simp only [if_pos shortUnit, if_pos (productGate.mpr shortUnit), mul_one]
    ring
  · simp only [if_neg shortUnit, if_neg (not_congr productGate |>.mpr shortUnit), mul_zero,
      Complex.ofReal_zero]

theorem sprintTailSwitched_smoothPacket_diagonal {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ)))
    (factors : Finset ℕ) (member : factors ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius) :
    let primes := (range N).filter Nat.Prime
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    sprintTailSwitchedSmoothPacket lower radius factors factors ∅ ∅ =
      ((switchedDivisorWeight factors / mass ^ 2 : ℝ) : ℂ) *
        ∑ t ∈ primes ×ˢ (primes ×ˢ primes),
          ((sprintTailSwitchedSmoothWeight lower t * switchedShortUnitGate N radius t.1 factors : ℝ) : ℂ) := by
  intro primes mass
  unfold sprintTailSwitchedSmoothPacket
  rw [mul_sum]
  apply sum_congr rfl
  intro t belongs
  rcases t with ⟨q,p,s⟩
  have empty : (⊥ : Finset ℕ) ∪ ⊥ = ∅ := Finset.empty_union _
  simp only [sprintTailSwitchedSmoothPacketPoint, inter_self, sdiff_self, empty]
  by_cases zero : sprintTailSwitchedSmoothWeight lower (q,p,s) = 0
  · simp [zero]
  obtain ⟨qMember, otherMembers⟩ := mem_product.mp belongs
  obtain ⟨pMember, sMember⟩ := mem_product.mp otherMembers
  obtain ⟨_, _, _, ordered, _⟩ := sprintTailSwitched_smoothWeight_support lower NPositive radiusBelow
    (mem_filter.mp qMember).2 (mem_filter.mp pMember).2 (mem_filter.mp sMember).2 zero
  have ordered' : q * p * s ≤ N := ordered.le
  rw [switchedHeadedPacket_diagonal (radius := radius) ordered' factors,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have coefficient := switchedDiagonal_coefficient factors (mem_powerset.mp (mem_filter.mp member).1)
  change (_ * (_ * _) / mass ^ 2) * (_ * _) = _
  calc
    _ = ((switchedDivisorWeight factors * switchedDivisorWeight factors) *
        ∏ p ∈ factors, ((p : ℝ) - 2)) / mass ^ 2 *
        (sprintTailSwitchedSmoothWeight lower (q,p,s) * switchedShortUnitGate N radius q factors) := by ring
    _ = _ := by rw [coefficient]

private theorem legacyDiagonal {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusLower : 7 ≤ radius) (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ)))
    (factors : Finset ℕ) (member : factors ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius) :
    let stripped := factors \ switchedMissingPrimes N radius
    let index := ∏ p ∈ stripped, p
    let primes := (range N).filter Nat.Prime
    ((log (N : ℝ) : ℝ) : ℂ) *
      (∑ head ∈ upperSwitchSelbergHeadPrimes.powerset,
        ∑ selected ∈ (index.primeFactors ∩ index.primeFactors).powerset,
          legacyPrincipalBlock lower head ⟨index, index, selected⟩) =
      (ordinaryHeadVolume N : ℂ) * (switchedDivisorWeight stripped : ℂ) *
        ∑ t ∈ primes ×ˢ (primes ×ˢ primes),
          ((sprintTailSwitchedSmoothWeight lower t * switchedShortUnitGate N radius t.1 factors : ℝ) : ℂ) := by
  intro stripped index primes
  let weighted := ∑ t ∈ primes ×ˢ (primes ×ˢ primes),
    ((sprintTailSwitchedSmoothWeight lower t * switchedShortUnitGate N radius t.1 factors : ℝ) : ℂ)
  obtain ⟨strippedMember, strippedCoprime⟩ := sprintTailSwitched_strippedIndex (N := N) member
  have indexMember : index ∈ upperSwitchSelbergIndices N (radius : ℝ) :=
    mem_upperSwitchSelbergIndices.mpr (sprintTailSwitched_oldIndex le_rfl strippedMember strippedCoprime).1
  calc
    _ = ∑ head ∈ upperSwitchSelbergHeadPrimes.powerset,
        principalHeadFactor N head * ((switchedDivisorWeight stripped : ℂ) * weighted) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro head headMember
      rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
      · rw [← mul_assoc]
        exact principalBlock_weighted_diagonal lower NPositive radiusLower radiusBelow head headMember factors member
      · intro selected selectedMember different
        exact legacyPrincipalBlock_zero lower head ⟨index,index,selected⟩
          ⟨indexMember, indexMember, mem_powerset.mp selectedMember⟩ (fun same => different same.2)
    _ = (ordinaryHeadVolume N : ℂ) * (switchedDivisorWeight stripped : ℂ) * weighted := by
      rw [← sum_mul, ← mul_assoc, ← sprintTailSwitched_principalHeadDensity_eq N]
      unfold principalHeadFactor
      rw [upperSwitchSelbergHeadPrincipal_sum]

/-- The historical principal contribution is precisely the diagonal of the smoothed current square. -/
theorem sprintTailSwitched_legacyPrincipal_eq_smoothDiagonal {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusLower : 7 ≤ radius) (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ))) :
    sprintTailSwitchedLegacyPrincipalPart lower radius =
      (ordinaryHeadVolume N : ℂ) * ∑ factors ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius,
        sprintTailSwitchedSmoothPacket lower radius factors factors ∅ ∅ := by
  let missing := switchedMissingPrimes N radius
  let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  let block (pair : Finset ℕ × Finset ℕ) :=
    let first := ∏ p ∈ pair.1 \ missing, p
    let second := ∏ p ∈ pair.2 \ missing, p
    (switchedDivisorWeight (pair.1 ∩ missing) : ℂ) *
      ∑ head ∈ upperSwitchSelbergHeadPrimes.powerset,
        ∑ selected ∈ (first.primeFactors ∩ second.primeFactors).powerset,
          legacyPrincipalBlock lower head ⟨first, second, selected⟩
  let diagonal := indices.image (fun factors => (factors,factors))
  have included : diagonal ⊆ sprintTailSwitchedRetainedPairs N radius := by
    intro pair belongs
    obtain ⟨factors, member, rfl⟩ := mem_image.mp belongs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨member,member⟩, rfl⟩
  have offDiagonal (pair : Finset ℕ × Finset ℕ) (belongs : pair ∈ sprintTailSwitchedRetainedPairs N radius)
      (outside : pair ∉ diagonal) : block pair = 0 := by
    obtain ⟨members, sameRemoved⟩ := mem_filter.mp belongs
    obtain ⟨firstMember, secondMember⟩ := mem_product.mp members
    obtain ⟨firstIndexed, firstUnit⟩ := sprintTailSwitched_strippedIndex (N := N) firstMember
    obtain ⟨secondIndexed, secondUnit⟩ := sprintTailSwitched_strippedIndex (N := N) secondMember
    obtain ⟨firstFact, firstSupport⟩ := sprintTailSwitched_oldIndex (level := (radius : ℝ)) le_rfl firstIndexed firstUnit
    obtain ⟨secondFact, secondSupport⟩ := sprintTailSwitched_oldIndex (level := (radius : ℝ)) le_rfl secondIndexed secondUnit
    have different : (∏ p ∈ pair.1 \ missing, p) ≠ ∏ p ∈ pair.2 \ missing, p := by
      intro equal
      have sameKept := firstSupport.symm.trans ((congrArg Nat.primeFactors equal).trans secondSupport)
      have same : pair.1 = pair.2 := by
        ext p
        by_cases removed : p ∈ missing
        · have sameMembership : p ∈ pair.1 ∩ missing ↔ p ∈ pair.2 ∩ missing := by rw [sameRemoved]
          simpa [removed] using sameMembership
        · have sameMembership : p ∈ pair.1 \ missing ↔ p ∈ pair.2 \ missing := by rw [sameKept]
          simpa [removed] using sameMembership
      apply outside
      exact mem_image.mpr ⟨pair.1,firstMember,Prod.ext rfl same⟩
    dsimp only [block]
    rw [mul_eq_zero]
    right
    apply sum_eq_zero
    intro head _
    apply sum_eq_zero
    intro selected selectedMember
    exact legacyPrincipalBlock_zero lower head _
      ⟨mem_upperSwitchSelbergIndices.mpr firstFact, mem_upperSwitchSelbergIndices.mpr secondFact,
        mem_powerset.mp selectedMember⟩ (fun equal => different equal.1)
  change ((log (N : ℝ) / mass ^ 2 : ℝ) : ℂ) * (∑ pair ∈ sprintTailSwitchedRetainedPairs N radius, block pair) = _
  rw [← sum_subset included offDiagonal]
  unfold diagonal
  rw [sum_image (fun _ _ _ _ same => congrArg Prod.fst same), mul_sum, mul_sum]
  apply sum_congr rfl
  intro factors member
  rw [sprintTailSwitched_smoothPacket_diagonal lower NPositive radiusBelow factors member]
  have count := legacyDiagonal lower NPositive radiusLower radiusBelow factors member
  dsimp only at count
  have split : switchedDivisorWeight factors =
      switchedDivisorWeight (factors ∩ missing) * switchedDivisorWeight (factors \ missing) := by
    unfold switchedDivisorWeight
    have disjoint : Disjoint (factors ∩ missing) (factors \ missing) := by
      rw [disjoint_left]
      intro p left right
      exact (mem_sdiff.mp right).2 (mem_inter.mp left).2
    have union : factors ∩ missing ∪ (factors \ missing) = factors := by
      ext p
      simp
    rw [← prod_union disjoint, union]
  rw [split]
  dsimp only [block]
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
  simp only [Complex.ofReal_mul] at count
  unfold mass
  -- Reassociate the common scalar so that the entire historical diagonal can be replaced.
  calc
    _ = (switchedDivisorWeight (factors ∩ missing) : ℂ) /
        (switchedDivisorMass (switchedEligiblePrimes radius) radius : ℂ) ^ 2 *
        ((log (N : ℝ) : ℂ) * ∑ head ∈ upperSwitchSelbergHeadPrimes.powerset,
          ∑ selected ∈ ((∏ p ∈ factors \ missing, p).primeFactors ∩
                        (∏ p ∈ factors \ missing, p).primeFactors).powerset,
            legacyPrincipalBlock lower head ⟨∏ p ∈ factors \ missing, p, ∏ p ∈ factors \ missing, p, selected⟩) := by ring
    _ = _ := by rw [count]; ring

#print axioms sprintTailSwitched_legacyPrincipal_eq_smoothDiagonal

end

end UnifiedSievePilot
