import PilotMarkedLowSpectrumActual
import OrdinaryVirtualMarkedError

namespace UnifiedSievePilot

open ChenSections Finset Real
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped BigOperators Classical

noncomputable section

def pilotLowTail (number : ℕ) : Finset ℕ :=
  (rootPrimes (ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ))))).toFinset

def pilotLowEligible (number : ℕ) : Finset ℕ := ordinarySpectrumHead ∪ pilotLowTail number

def pilotLowActive (number : ℕ) : Finset ℕ :=
  (pilotLowEligible number).filter (fun p => ¬p ∣ number)

def pilotLowCoefficient (number mark : ℕ) : Finset ℕ → ℝ :=
  ordinaryCRTAvgCoefficient (pilotLowTail number) .upper (log (number : ℝ))
    (ordinaryMarkedLevel (log (number : ℝ)) mark / log (number : ℝ))

theorem pilotLowEligible_supported (number : ℕ) {p : ℕ}
    (member : p ∈ pilotLowEligible number) :
    p.Prime ∧ 2 < p ∧ p ≤ 79 := by
  rcases mem_union.mp member with head | tail
  · simp only [ordinarySpectrumHead, mem_insert, mem_singleton] at head
    rcases head with rfl | rfl | rfl <;> decide
  · let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))
    have capBound : cap ≤ 79 := by unfold cap ordinaryPilotRootCap; split <;> decide
    have member' : p ∈ rootPrimes cap := List.mem_toFinset.mp tail
    obtain ⟨range, condition⟩ := List.mem_filter.mp member'
    have prime : 7 < p ∧ p.Prime := by simpa using condition
    exact ⟨prime.2, by omega, (Nat.lt_succ_iff.mp (List.mem_range.mp range)).trans capBound⟩

theorem pilotLowEligible_card_le (number : ℕ) :
    (pilotLowEligible number).card ≤ 21 := by
  let census := (Finset.range 80).filter (fun p : ℕ => 2 < p ∧ p.Prime)
  have capacity : census.card = 21 := by decide +kernel
  rw [← capacity]
  apply card_le_card
  intro p member
  obtain ⟨prime, large, bound⟩ := pilotLowEligible_supported number member
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound), large, prime⟩

private theorem log_eighty_lt_five : log (80 : ℝ) < 5 := by
  have small := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at small
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  calc
    _ < (5 / 2 : ℝ)^5 := by norm_num
    _ ≤ exp (1 : ℝ)^5 := pow_le_pow_left₀ (by norm_num) small _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

private theorem pilotLowMarkAboveEligible {number mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ))
    (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (above : exp ((3 / 32 : ℝ) * log (number : ℝ)) < (mark : ℝ))
    {p : ℕ} (member : p ∈ pilotLowEligible number) :
    p < mark := by
  let cutoff := exp ((3 / 32 : ℝ) * log (number : ℝ))
  let cap := ordinaryPilotRootCap cutoff
  have lower := (ordinaryPilot_primeCutoff left right).1
  have above' : cutoff < (mark : ℝ) := above
  have cap_lt : cap < mark := by
    unfold cap ordinaryPilotRootCap
    split_ifs with small
    · have final : (73 : ℝ) < mark := by
        change (77 : ℝ) ≤ cutoff at lower
        linarith
      exact_mod_cast final
    · exact_mod_cast ((lt_of_not_ge small).trans above')
  rcases mem_union.mp member with head | tail
  · have pSmall : p ≤ 7 := by
      simp only [ordinarySpectrumHead, mem_insert, mem_singleton] at head
      rcases head with rfl | rfl | rfl <;> decide
    have capLarge : 7 < cap := by unfold cap ordinaryPilotRootCap; split <;> decide
    exact (pSmall.trans_lt capLarge).trans cap_lt
  · have member' : p ∈ rootPrimes cap := List.mem_toFinset.mp tail
    have pCap := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp member').1)
    exact pCap.trans_lt cap_lt

private theorem pilotLowCharacterGeometry {number mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (above : exp ((3 / 32 : ℝ) * log (number : ℝ)) < (mark : ℝ))
    (below : (mark : ℝ) ≤ exp ((21 / 80 : ℝ) * log (number : ℝ)))
    (conductor : Finset ℕ) (supported : conductor ⊆ pilotLowEligible number) :
    3 ≤ log (mark : ℝ) ∧ log ((mark * modulus conductor : ℕ) : ℝ) ≤ 120 := by
  have positive : 0 < (mark : ℝ) := (exp_pos _).trans above
  have mLog := (Real.lt_log_iff_exp_lt positive).mpr above
  have mCap := Real.log_le_log positive below
  rw [Real.log_exp] at mCap
  have cPrime (p : ℕ) (member : p ∈ conductor) : p.Prime :=
    (pilotLowEligible_supported number (supported member)).1
  have cPositive : 0 < modulus conductor := Finset.prod_pos fun p member => (cPrime p member).pos
  have cCard := (card_le_card supported).trans (pilotLowEligible_card_le number)
  have cBound : log (modulus conductor : ℝ) ≤ 105 := by
    rw [ordinaryCRTLogModulus_eq_primeLogs _ cPrime]
    calc
      _ ≤ ∑ p ∈ conductor, (5 : ℝ) := by
        apply sum_le_sum
        intro p member
        have pBound : (p : ℝ) ≤ 80 := by
          exact_mod_cast (pilotLowEligible_supported number (supported member)).2.2.trans (by decide : 79 ≤ 80)
        exact (log_le_log (Nat.cast_pos.mpr (cPrime p member).pos) pBound).trans log_eighty_lt_five.le
      _ = (conductor.card : ℝ) * 5 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have exactCard : (conductor.card : ℝ) ≤ 21 := by exact_mod_cast cCard
        linarith
  constructor
  · linarith
  · rw [Nat.cast_mul, Real.log_mul positive.ne' (Nat.cast_ne_zero.mpr cPositive.ne')]
    linarith

/-- The true Λ projections at an actual retained low mark obey the
shared character error inequality with the certified full spectrum. -/
theorem pilotLowProjectedError_GRH [GeneralizedRiemannHypothesis] {number mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (prime : mark.Prime) (markUnit : number.Coprime mark)
    (above : exp ((3 / 32 : ℝ) * log (number : ℝ)) < (mark : ℝ))
    (below : (mark : ℝ) ≤ exp ((21 / 80 : ℝ) * log (number : ℝ))) :
    ‖ordinaryVirtualMarkedProjectedColumn number mark (pilotLowEligible number) (pilotLowActive number)
        (pilotLowCoefficient number mark) -
      ordinaryVirtualMarkedProjectedCenter number mark (pilotLowEligible number) (pilotLowActive number)
        (pilotLowCoefficient number mark)‖ ≤
    sqrt (number : ℝ) * (50 / 193 : ℝ) * pilotMarkedColumnSpectrum number mark := by
  have subset : pilotLowActive number ⊆ pilotLowEligible number := filter_subset _ _
  have geometry (c : Finset ℕ) (supported : c ⊆ pilotLowActive number) :=
    pilotLowCharacterGeometry left right above below c (supported.trans subset)
  have bound := ordinaryVirtualMarkedProjectedColumn_error_GRH prime.pos left right
    (geometry ∅ (empty_subset _)).1 (pilotLowEligible number) (pilotLowActive number) subset
    (fun p member => (pilotLowEligible_supported number (subset member)).1)
    (fun p member => (((pilotLowEligible_supported number (subset member)).1.coprime_iff_not_dvd).mpr
      (mem_filter.mp member).2).symm)
    markUnit
    (fun p member => (Nat.coprime_primes prime (pilotLowEligible_supported number (subset member)).1).mpr
      (ne_of_gt (pilotLowMarkAboveEligible left right above (subset member))))
    (fun c supported => (geometry c supported).2) (pilotLowCoefficient number mark)
  exact bound

def pilotFullOrdinaryScale (number : ℕ) : ℝ :=
  let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))
  ((number : ℝ) / 6) * ((5 / 16 : ℝ) *
    ((rootVolumeNumerator (rootPrimes cap) : ℝ) / (rootPrimeProduct (rootPrimes cap) : ℝ)))

theorem pilotLowSpectrum_sum_eq (number : ℕ) (numberPositive : 0 < number) (marks : Finset ℕ) :
    (∑ mark ∈ marks, sqrt (number : ℝ) * (50 / 193 : ℝ) * pilotMarkedColumnSpectrum number mark) / 2 =
      pilotLowSpectrumCharge number marks * pilotFullOrdinaryScale number := by
  let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))
  let volume : ℝ := (5 / 16 : ℝ) *
    ((rootVolumeNumerator (rootPrimes cap) : ℝ) / (rootPrimeProduct (rootPrimes cap) : ℝ))
  have cases : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
  have volumePositive : 0 < volume := by
    dsimp [volume]
    rcases cases with same | same
    · rw [same, pilotRootPrimes73]
      norm_num [rootVolumeNumerator, rootPrimeProduct]
    · rw [same, pilotRootPrimes79]
      norm_num [rootVolumeNumerator, rootPrimeProduct]
  have positive : (0 : ℝ) < number := Nat.cast_pos.mpr numberPositive
  have square := Real.sq_sqrt positive.le
  have root : sqrt (number : ℝ) = exp (log (number : ℝ) / 2) := by
    rw [← Real.log_sqrt positive.le, Real.exp_log (Real.sqrt_pos.mpr positive)]
  have expIdentity : (number : ℝ) * exp (-(log (number : ℝ) / 2)) = sqrt (number : ℝ) := by
    rw [Real.exp_neg, ← root]
    field_simp [(Real.sqrt_pos.mpr positive).ne']
    nlinarith
  rw [← Finset.mul_sum]
  change _ = ((3 * (50 / 193 : ℝ) * exp (-(log (number : ℝ) / 2)) / volume) * _) *
    ((number : ℝ) / 6 * volume)
  calc
    _ = (sqrt (number : ℝ) * (50 / 193 : ℝ) / 2) *
        ∑ mark ∈ marks, pilotMarkedColumnSpectrum number mark := by ring
    _ = ((number : ℝ) * exp (-(log (number : ℝ) / 2)) * (50 / 193 : ℝ) / 2) *
        ∑ mark ∈ marks, pilotMarkedColumnSpectrum number mark := by rw [expIdentity]
    _ = _ := by field_simp [volumePositive.ne'] <;> ring

theorem pilotLowProjectedErrors_sum_GRH [GeneralizedRiemannHypothesis] {number : ℕ}
    (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (marks : Finset ℕ)
    (support : ∀ mark ∈ marks, mark.Prime ∧ exp ((3 / 32 : ℝ) * log (number : ℝ)) < (mark : ℝ) ∧
      (mark : ℝ) ≤ exp ((21 / 80 : ℝ) * log (number : ℝ)))
    (unit : ∀ mark ∈ marks, number.Coprime mark) :
    (∑ mark ∈ marks,
      ‖ordinaryVirtualMarkedProjectedColumn number mark (pilotLowEligible number) (pilotLowActive number)
          (pilotLowCoefficient number mark) -
        ordinaryVirtualMarkedProjectedCenter number mark (pilotLowEligible number) (pilotLowActive number)
          (pilotLowCoefficient number mark)‖) / 2 ≤
      (if ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ))) = 73
        then (13540851240 : ℝ) / 1000000000000 else (15696006792 : ℝ) / 1000000000000) *
        pilotFullOrdinaryScale number := by
  have scale : 0 ≤ pilotFullOrdinaryScale number := by unfold pilotFullOrdinaryScale; positivity
  calc
    _ ≤ (∑ mark ∈ marks, sqrt (number : ℝ) * (50 / 193 : ℝ) * pilotMarkedColumnSpectrum number mark) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply sum_le_sum
      intro mark member
      obtain ⟨prime, above, below⟩ := support mark member
      exact pilotLowProjectedError_GRH left right prime (unit mark member) above below
    _ = pilotLowSpectrumCharge number marks * pilotFullOrdinaryScale number :=
      pilotLowSpectrum_sum_eq number numberPositive marks
    _ ≤ _ := mul_le_mul_of_nonneg_right (pilotActualLowSpectrum_upper numberPositive left right marks support) scale

#print axioms pilotLowProjectedError_GRH
#print axioms pilotLowSpectrum_sum_eq
#print axioms pilotLowProjectedErrors_sum_GRH

end
end UnifiedSievePilot
