import SprintCentralOrdinaryEarlyFrozenMass

namespace UnifiedSievePilot

open ChenSections.LowerRowProof

noncomputable section

structure CentralEarlyFrozenCertificateRow where
  lastPrime : ℕ
  oldTicks : ℕ
  crossTicks : ℕ
  newTicks : ℕ

private def centralEarlyFrozenPriceCheck {price : ℝ} (bound : Bound price) (ticks : ℕ) : Bool :=
  bound.valid && decide (bound.hi ≤ (ticks : ℚ) / 10^10)

private theorem centralEarlyFrozenPriceCheck_sound {price : ℝ} {bound : Bound price} {ticks : ℕ}
    (checked : centralEarlyFrozenPriceCheck bound ticks = true) :
    price ≤ (ticks : ℝ) / 10^10 := by
  obtain ⟨valid, upper⟩ := Bool.and_eq_true_iff.mp checked
  have realUpper : (bound.hi : ℝ) ≤ (((ticks : ℚ) / 10^10 : ℚ) : ℝ) :=
    (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true upper)
  push_cast at realUpper
  exact (bound.sound valid).2.trans realUpper

def centralEarlyFrozenRowCheck (row : CentralEarlyFrozenCertificateRow) : Bool :=
  centralEarlyFrozenPriceCheck (centralEarlyFrozenWeightedOldBound row.lastPrime) row.oldTicks &&
    centralEarlyFrozenPriceCheck (centralEarlyFrozenWeightedCrossBound row.lastPrime) row.crossTicks &&
    centralEarlyFrozenPriceCheck (centralEarlyFrozenWeightedNewBound row.lastPrime) row.newTicks

theorem centralEarlyFrozenRowCheck_sound {row : CentralEarlyFrozenCertificateRow}
    (checked : centralEarlyFrozenRowCheck row = true) :
    centralEarlyFrozenWeightedOld row.lastPrime ≤ (row.oldTicks : ℝ) / 10^10 ∧
    centralEarlyFrozenWeightedCross row.lastPrime ≤ (row.crossTicks : ℝ) / 10^10 ∧
    centralEarlyFrozenWeightedNew row.lastPrime ≤ (row.newTicks : ℝ) / 10^10 := by
  simp only [centralEarlyFrozenRowCheck, Bool.and_eq_true, and_assoc] at checked
  exact ⟨centralEarlyFrozenPriceCheck_sound checked.1,
    centralEarlyFrozenPriceCheck_sound checked.2.1,
    centralEarlyFrozenPriceCheck_sound checked.2.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem centralEarlyFrozenFirstRow :
    centralEarlyFrozenRowCheck ⟨11, 4059075, 3654642, 13610015⟩ = true := by
  decide +kernel

#print axioms centralEarlyFrozenFirstRow

end
end UnifiedSievePilot
