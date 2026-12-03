import OrdinaryMarkedCharacterColumn
import OrdinaryHighLedger
import OrdinaryVirtualSquare

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical

noncomputable section

set_option linter.concreteInstances false

set_option maxHeartbeats 2000000 in
/-- The exact support used in the true high square and its active head
lies at a level where every actual marked pruned column is admissible. -/
theorem ordinaryHighMarkedPrunedCharacterColumn_error_GRH [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (member : mark ∈ ordinaryPrunedHighMarkIndices N) (markActive : ¬mark ∣ N) (support : Finset ℕ)
    (within : support ⊆ ordinaryPilotPruningBases) (active : ∀ p ∈ support, ¬p ∣ N)
    (χ : DirichletCharacter ℂ (∏ p ∈ support, p)) :
    ‖ordinaryMarkedPrunedCharacterColumn N mark (∏ p ∈ support, p) χ -
        (if χ = 1 then (N : ℂ) / 6 else 0) / (mark.totient : ℂ)‖ ≤
      sqrt (N : ℝ) * ((50 / 193) * (log (mark : ℝ) + log ((∏ p ∈ support, p : ℕ) : ℝ))) := by
  have actual := (mem_filter.mp (mem_filter.mp member).1).2
  have high : exp ((21 / 80) * log (N : ℝ)) < (mark : ℝ) := lt_of_not_ge (mem_filter.mp member).2
  have markUnit : N.Coprime mark := (actual.1.coprime_iff_not_dvd.mpr markActive).symm
  have lowerMark : 196393 < mark := by
    have below : exp ((21 / 80 : ℝ) * (4643 / 100)) < (mark : ℝ) :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left left (by norm_num))).trans_lt high
    have floorLess : ⌊exp ((21 / 80 : ℝ) * (4643 / 100))⌋₊ < mark :=
      (Nat.floor_lt (exp_pos _).le).mpr below
    rwa [ordinaryPilotHighMark_startFloor] at floorLess
  have markLog : 3 ≤ log (mark : ℝ) := by
    calc
      _ ≤ (21 / 80) * log (N : ℝ) := by linarith only [left]
      _ = log (exp ((21 / 80) * log (N : ℝ))) := (log_exp _).symm
      _ ≤ _ := log_le_log (exp_pos _) high.le
  have supportPrime (p : ℕ) (present : p ∈ support) := ordinaryPilotPruningBases_prime p (within present)
  have separate : mark.Coprime (∏ p ∈ support, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p present
    have pSmall := mem_range.mp (mem_filter.mp (within present)).1
    exact actual.1.coprime_iff_not_dvd.mpr (fun divides =>
      (show ¬mark ≤ p by omega) (Nat.le_of_dvd (supportPrime p present).pos divides))
  have innerUnit : N.Coprime (∏ p ∈ support, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p present
    exact ((supportPrime p present).coprime_iff_not_dvd.mpr (active p present)).symm
  let _ : NeZero mark := ⟨actual.1.ne_zero⟩
  let _ : NeZero (∏ p ∈ support, p) := ⟨(prod_pos (fun p present => (supportPrime p present).pos)).ne'⟩
  have level := ordinaryPilotPrunedDivisorModulus_log_le right
    (Nat.mul_pos (NeZero.pos mark) (NeZero.pos (∏ p ∈ support, p))) actual.2.2 support within
    (dvd_refl _) actual.1.pos
  have bound := ordinaryMarkedPrunedCharacterColumn_error_GRH left right level markLog separate markUnit innerUnit χ
  by_cases principal : χ = 1
  · simpa only [ite_eq_left principal] using bound
  · simpa only [ite_eq_right principal] using bound

theorem ordinaryPrunedHighVirtualSquareColumn_zero_of_dvd {N mark : ℕ}
    (prime : mark.Prime) (divides : mark ∣ N) (bases : Finset ℕ) :
    ordinaryPrunedHighVirtualSquareColumn N mark bases = 0 := by
  unfold ordinaryPrunedHighVirtualSquareColumn
  apply sum_eq_zero
  intro n member
  obtain ⟨inside, coprime, _, markHit, _⟩ := mem_filter.mp member
  have dividesInput : mark ∣ n := by
    rw [← Nat.sub_sub_self (mem_range.mp inside).le]
    exact Nat.dvd_sub divides markHit
  have dividesGcd := Nat.dvd_gcd dividesInput divides
  rw [coprime.gcd_eq_one] at dividesGcd
  exact False.elim (prime.not_dvd_one dividesGcd)

#print axioms ordinaryHighMarkedPrunedCharacterColumn_error_GRH
#print axioms ordinaryPrunedHighVirtualSquareColumn_zero_of_dvd

end
end UnifiedSievePilot
