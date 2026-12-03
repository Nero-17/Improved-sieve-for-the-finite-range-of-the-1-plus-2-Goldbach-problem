import SprintChordPairBound
import SprintChordVirtualEvaluation
import SprintChordConductor
import SprintCentralOrdinaryCenteredCharacter

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped BigOperators Classical

noncomputable section

private theorem tailSmallPrime_dvd_head : ∀ p : Fin 6, p.val.Prime → p.val ∣ 30 := by
  decide +kernel

private theorem tailSquareSupport_primeInfo {radius ceiling : ℝ} {index p : ℕ}
    (member : index ∈ sprintChordSquareSupport radius ceiling) (factor : p ∈ index.primeFactors) :
    p.Prime ∧ 5 < p ∧ (p : ℝ) ≤ ceiling := by
  obtain ⟨_, _, coprime, cutoff⟩ := Finset.mem_filter.mp member
  obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp factor
  exact ⟨prime, by
    by_contra! small
    have dividesHead := tailSmallPrime_dvd_head ⟨p, by omega⟩ prime
    have impossible := Nat.dvd_gcd divides dividesHead
    rw [coprime.gcd_eq_one] at impossible
    exact prime.not_dvd_one impossible, cutoff p factor⟩

private theorem tailProdUnion_le {left right : Finset ℕ}
    (positive : ∀ p ∈ left ∩ right, 0 < p) :
    (∏ p ∈ left ∪ right, p) ≤ (∏ p ∈ left, p) * ∏ p ∈ right, p := by
  have intersection : 1 ≤ (∏ p ∈ left ∩ right, p) := by
    have pos := Finset.prod_pos positive
    omega
  calc
    _ ≤ (∏ p ∈ left ∪ right, p) * ∏ p ∈ left ∩ right, p := by
      simpa only [mul_one] using Nat.mul_le_mul_left (∏ p ∈ left ∪ right, p) intersection
    _ = _ := Finset.prod_union_inter

private theorem tailHeadPrime {N p : ℕ} (member : p ∈ ordinaryHighActiveHead N) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ 5 := by
  have h := (Finset.mem_filter.mp member).1
  simp [ordinaryHighSpectrumHead] at h
  rcases h with rfl | rfl <;> decide

private theorem tailPrimeSet_bound {N m n : ℕ} {selected : Finset ℕ}
    (mSquarefree : Squarefree m) (nSquarefree : Squarefree n)
    (selectedSupported : selected ⊆ m.primeFactors ∪ n.primeFactors) :
    modulus (ordinaryHighActiveHead N ∪ selected) ≤ 15 * m * n := by
  have headPositive : 0 < (15 : ℕ) := by decide
  have headBound : modulus (ordinaryHighActiveHead N) ≤ 15 := by
    have divides : modulus (ordinaryHighActiveHead N) ∣ modulus ordinaryHighSpectrumHead :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    rw [show modulus ordinaryHighSpectrumHead = 15 by decide] at divides
    exact Nat.le_of_dvd headPositive divides
  have supportPositive : ∀ p ∈ m.primeFactors ∪ n.primeFactors, 0 < p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hm | hn
    · exact (Nat.prime_of_mem_primeFactors hm).pos
    · exact (Nat.prime_of_mem_primeFactors hn).pos
  have selectedBound : modulus selected ≤ m * n := by
    have divides : modulus selected ∣ modulus (m.primeFactors ∪ n.primeFactors) :=
      Finset.prod_dvd_prod_of_subset _ _ _ selectedSupported
    have productPositive : 0 < modulus (m.primeFactors ∪ n.primeFactors) :=
      Finset.prod_pos supportPositive
    calc
      _ ≤ modulus (m.primeFactors ∪ n.primeFactors) := Nat.le_of_dvd productPositive divides
      _ ≤ (∏ p ∈ m.primeFactors, p) * ∏ p ∈ n.primeFactors, p :=
        tailProdUnion_le (fun p hp => supportPositive p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1))
      _ = _ := by rw [Nat.prod_primeFactors_of_squarefree mSquarefree, Nat.prod_primeFactors_of_squarefree nSquarefree]
  unfold modulus at *
  rw [mul_assoc]
  exact (tailProdUnion_le (fun p hp => supportPositive p (selectedSupported (Finset.mem_inter.mp hp).2))).trans
    (Nat.mul_le_mul headBound selectedBound)

/-- The complete marked character estimate for a pair of actual squarefree
indices. The exact principal coefficient survives virtual projection. -/
theorem sprintCentralOrdinaryPairPhysical_price_GRH [GeneralizedRiemannHypothesis] {N mark m n : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ))
    (markPrime : mark.Prime) (markActive : ¬ mark ∣ N)
    (markHigh : exp ((21 / 80 : ℝ) * log (N : ℝ)) < (mark : ℝ))
    (bases : Finset ℕ) (basesPrime : ∀ p ∈ bases, p.Prime) (secondary : 2 + (4 / 5 : ℝ) * (log (N : ℝ)) ^ 2 + (bases.card : ℝ) * log (N : ℝ) / 4 ≤
      sqrt (N : ℝ) / 16)
    (basesSupport : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ ordinaryMarkedSquareRadius (log (N : ℝ)) mark → p ∈ bases)
    (radiusLarge : 5 ≤ ordinaryMarkedSquareRadius (log (N : ℝ)) mark)
    (headValid : (5 : ℝ) ≤ exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (mIn : m ∈ sprintChordSquareSupport (ordinaryMarkedSquareRadius (log (N : ℝ)) mark)
      (exp ((3 / 32 : ℝ) * log (N : ℝ))))
    (nIn : n ∈ sprintChordSquareSupport (ordinaryMarkedSquareRadius (log (N : ℝ)) mark)
      (exp ((3 / 32 : ℝ) * log (N : ℝ)))) :
    sprintChordPairPhysical N mark bases m.primeFactors n.primeFactors ≤
      (if m = n then sprintChordSquareFactor m * ordinaryHighActiveHeadVolume N *
        ((N : ℝ) / 6 / (mark.totient : ℝ)) else 0) +
      ((3 / 2 : ℝ) * sqrt (N : ℝ) * (50 / 193)) *
        (sprintChordSquareFactor m * sprintChordSquareFactor n) *
          (log (mark : ℝ) + log 15 / 2 + (log (m : ℝ) + log (n : ℝ))) := by
  let length := log (N : ℝ)
  let radius := ordinaryMarkedSquareRadius length mark
  let ceiling := exp ((3 / 32 : ℝ) * length)
  let principal := ordinaryHighActiveHeadVolume N * ((N : ℝ) / 6 / (mark.totient : ℝ))
  let scale := (3 / 2 : ℝ) * sqrt (N : ℝ) * (50 / 193)
  let base := log (mark : ℝ) + log 15 / 2
  have lengthPositive : 0 < length := by unfold length; linarith only [lengthLower]
  have markPositive : (0 : ℝ) < mark := Nat.cast_pos.mpr markPrime.pos
  have radiusPositive : 0 < radius := by
    unfold radius ordinaryMarkedSquareRadius
    exact div_pos (mul_pos (by norm_num) (exp_pos _)) (sqrt_pos.mpr (mul_pos lengthPositive markPositive))
  have numberPositive : N ≠ 0 := by rintro rfl; norm_num at lengthLower
  have ceilingBelowMark : ceiling < (mark : ℝ) := by
    unfold ceiling
    apply (Real.exp_lt_exp.mpr ?_).trans markHigh
    change (3 / 32 : ℝ) * length < (21 / 80 : ℝ) * length
    linarith only [lengthPositive]
  have markLogLower : 3 ≤ log (mark : ℝ) := by
    have h := (Real.lt_log_iff_exp_lt markPositive).mpr markHigh
    linarith only [lengthLower, h]
  have mData := Finset.mem_filter.mp mIn
  have nData := Finset.mem_filter.mp nIn
  have mBelow : (m : ℝ) ≤ radius := (Nat.le_floor_iff radiusPositive.le).mp
    (Nat.le_of_lt_succ (Finset.mem_range.mp mData.1))
  have nBelow : (n : ℝ) ≤ radius := (Nat.le_floor_iff radiusPositive.le).mp
    (Nat.le_of_lt_succ (Finset.mem_range.mp nData.1))
  have eligible (p : ℕ) (member : p ∈ m.primeFactors ∪ n.primeFactors) :
      p.Prime ∧ 5 < p ∧ (p : ℝ) ≤ ceiling := by
    rcases Finset.mem_union.mp member with hm | hn
    · exact tailSquareSupport_primeInfo mIn hm
    · exact tailSquareSupport_primeInfo nIn hn
  have scaleNonnegative : 0 ≤ scale := by unfold scale; positivity
  have baseNonnegative : 0 ≤ base := by
    unfold base
    have headLog : 0 ≤ log 15 := Real.log_nonneg (by norm_num)
    linarith only [headLog, markLogLower]
  have centered (selected : Finset ℕ) (supported : selected ⊆ m.primeFactors ∪ n.primeFactors)
      (active : Disjoint selected (sprintChordOmittedSquarePrimes N)) :
      |(sprintChordCenteredPhysicalTerm N mark bases selected).re - (if selected = ∅ then principal else 0)| ≤
        scale * (∏ p ∈ selected, ((p : ℝ) - 2)) * (base + ∑ p ∈ selected, log (p : ℝ)) := by
    have unionData (p : ℕ) (hp : p ∈ ordinaryHighActiveHead N ∪ selected) :
        p.Prime ∧ 3 ≤ p ∧ (p : ℝ) ≤ ceiling := by
      rcases Finset.mem_union.mp hp with hHead | hSelected
      · have info := tailHeadPrime hHead
        exact ⟨info.1, info.2.1, (show (p : ℝ) ≤ 5 by exact_mod_cast info.2.2).trans headValid⟩
      · have info := eligible p (supported hSelected)
        exact ⟨info.1, (by decide : 3 ≤ 5).trans info.2.1.le, info.2.2⟩
    have separate : Disjoint (ordinaryHighActiveHead N) selected :=
      Finset.disjoint_left.mpr fun p hHead hp => by
        have upper := (tailHeadPrime hHead).2.2
        have lower := (eligible p (supported hp)).2.1
        omega
    have markedSeparate (p : ℕ) (hp : p ∈ ordinaryHighActiveHead N ∪ selected) : mark.Coprime p := by
      have below : p < mark := by exact_mod_cast (unionData p hp).2.2.trans_lt ceilingBelowMark
      exact markPrime.coprime_iff_not_dvd.mpr (fun divides =>
        (not_le_of_gt below) (Nat.le_of_dvd (unionData p hp).1.pos divides))
    have activePrime (p : ℕ) (hp : p ∈ selected) : ¬p ∣ N := by
      intro divides
      have info := eligible p (supported hp)
      exact Finset.disjoint_left.mp active hp (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨info.1, divides, numberPositive⟩, info.2⟩)
    have modulusPositive : 0 < modulus (ordinaryHighActiveHead N ∪ selected) :=
      Finset.prod_pos fun p hp => (unionData p hp).1.pos
    have productBound : ((mark * modulus (ordinaryHighActiveHead N ∪ selected) : ℕ) : ℝ) < exp (length / 2) := by
      have arithmetic := tailPrimeSet_bound (N := N) mData.2.1 nData.2.1 supported
      rw [Nat.cast_mul]
      calc
        _ ≤ (mark : ℝ) * (15 * (m : ℝ) * (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ markPositive.le
          exact_mod_cast arithmetic
        _ ≤ 15 * (mark : ℝ) * radius ^ 2 := by
          have product := mul_le_mul mBelow nBelow (Nat.cast_nonneg n) radiusPositive.le
          rw [pow_two]
          nlinarith only [mul_le_mul_of_nonneg_left product (show 0 ≤ 15 * (mark : ℝ) by positivity)]
        _ < _ := sprintChord_square_conductor_cutoff (by linarith only [lengthLower]) markPrime.pos
    have level : log ((mark * modulus (ordinaryHighActiveHead N ∪ selected) : ℕ) : ℝ) ≤ (3 / 5) * log (N : ℝ) := by
      have logarithm := log_lt_log (Nat.cast_pos.mpr (Nat.mul_pos markPrime.pos modulusPositive)) productBound
      rw [log_exp] at logarithm
      dsimp only [length] at logarithm
      linarith only [logarithm, lengthPositive]
    have withinRadius (p : ℕ) (hp : p ∈ ordinaryHighActiveHead N ∪ selected) : (p : ℝ) ≤ radius := by
      rcases mem_union.mp hp with inHead | inSelected
      · exact (show (p : ℝ) ≤ 5 by exact_mod_cast (tailHeadPrime inHead).2.2).trans radiusLarge
      rcases mem_union.mp (supported inSelected) with inM | inN
      · have below : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero mData.2.1.ne_zero)
          (Nat.dvd_of_mem_primeFactors inM)
        exact (Nat.cast_le.mpr below).trans mBelow
      · have below : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero nData.2.1.ne_zero)
          (Nat.dvd_of_mem_primeFactors inN)
        exact (Nat.cast_le.mpr below).trans nBelow
    have err := sprintCentralCenteredPhysicalTerm_error_GRH lengthLower markPrime.pos
      (markPrime.coprime_iff_not_dvd.mpr markActive).symm markLogLower bases basesPrime secondary
      selected markedSeparate level separate
      (fun p hp => basesSupport p (unionData p hp).1 (withinRadius p hp))
      (fun p hp => (unionData p hp).2.1) activePrime
    rw [ordinaryHighCenteredPhysicalCenter_eq N mark selected (fun p hp => (unionData p hp).2.1)] at err
    have reBound := (Complex.abs_re_le_norm _).trans err
    rw [Complex.sub_re] at reBound
    have centerReal : (if selected = ∅ then (ordinaryHighActiveHeadVolume N : ℂ) *
        ((N : ℂ) / 6 / (mark.totient : ℂ)) else 0).re = if selected = ∅ then principal else 0 := by
      split
      · have cast : (principal : ℂ) = (ordinaryHighActiveHeadVolume N : ℂ) *
          ((N : ℂ) / 6 / (mark.totient : ℂ)) := by unfold principal; push_cast <;> rfl
        rw [← cast, Complex.ofReal_re]
      · simp
    rw [centerReal] at reBound
    exact reBound.trans_eq (by unfold scale base; ring)
  have sumLogs {index : ℕ} (squarefree : Squarefree index) :
      (∑ p ∈ index.primeFactors, log (p : ℝ)) = log (index : ℝ) := by
    rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree squarefree]
  have principalEq : (if m.primeFactors = n.primeFactors then
      (∏ p ∈ m.primeFactors, ((p : ℝ) - 2)) * principal else 0) =
      if m = n then sprintChordSquareFactor m * ordinaryHighActiveHeadVolume N *
        ((N : ℝ) / 6 / (mark.totient : ℝ)) else 0 := by
    by_cases same : m = n
    · subst n
      simp [sprintChordSquareFactor, principal, mul_assoc]
    · have distinct : m.primeFactors ≠ n.primeFactors := by
        intro factors
        apply same
        rw [← Nat.prod_primeFactors_of_squarefree mData.2.1,
          ← Nat.prod_primeFactors_of_squarefree nData.2.1, factors]
      simp [same, distinct]
  rw [sprintChordPairPhysical_eq_centered]
  have estimate := sprintChord_projectedPair_le m.primeFactors n.primeFactors
    (sprintChordOmittedSquarePrimes N) (fun selected => (sprintChordCenteredPhysicalTerm N mark bases selected).re)
    principal scale base scaleNonnegative baseNonnegative (fun p hp => (by decide : 3 ≤ 5).trans (eligible p hp).2.1.le)
    centered
  rw [principalEq, sumLogs mData.2.1, sumLogs nData.2.1] at estimate
  exact estimate

#print axioms sprintCentralOrdinaryPairPhysical_price_GRH

end

end UnifiedSievePilot
