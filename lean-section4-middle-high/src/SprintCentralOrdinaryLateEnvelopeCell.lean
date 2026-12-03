import SprintCentralOrdinaryLateEnvelope

namespace UnifiedSievePilot

open Real ChenSections.LowerRowProof

noncomputable section

def centralLateAPCell (left right : ℕ) (pairActive : Bool) {length : ℝ} (positive : 0 < left)
    (first : (left : ℝ) ≤ length) (last : length ≤ (right : ℝ)) :
    Bound ((CentralLateAPExpression.weightedCost pairActive).evaluate length) :=
  (CentralLateAPExpression.weightedCost pairActive).enclosure
    (centralLateAPLengthBound left right first last)
    (centralLateAPLogLength left right positive first last)

def centralLateAPCellAtLeft (left right : ℕ) (positive : 0 < left) (ordered : left ≤ right) (pairActive : Bool) :
    Bound ((CentralLateAPExpression.weightedCost pairActive).evaluate (left : ℝ)) :=
  centralLateAPCell left right pairActive positive le_rfl (Nat.cast_le.mpr ordered)

def centralLateAPCellChecked (left right : ℕ) (pairActive : Bool) : Bool :=
  if legal : 0 < left ∧ left ≤ right then
    let enclosure := centralLateAPCellAtLeft left right legal.1 legal.2 pairActive
    enclosure.valid && decide (enclosure.hi ≤ (1.157 : ℚ))
  else false

private theorem centralLateAP_enclosure_irrel {h₁ h₂ : ℝ} (height₁ : Bound h₁) (height₂ : Bound h₂)
    (log₁ : Bound (log ((3 / 32 : ℝ) * h₁))) (log₂ : Bound (log ((3 / 32 : ℝ) * h₂)))
    (sameHeight : height₁.lo = height₂.lo ∧ height₁.hi = height₂.hi ∧ height₁.valid = height₂.valid)
    (sameLog : log₁.lo = log₂.lo ∧ log₁.hi = log₂.hi ∧ log₁.valid = log₂.valid)
    (formula : CentralLateAPExpression) :
    let a := formula.enclosure height₁ log₁
    let b := formula.enclosure height₂ log₂
    a.lo = b.lo ∧ a.hi = b.hi ∧ a.valid = b.valid := by
  induction formula with
  | literal _ => exact ⟨rfl, rfl, rfl⟩
  | length => exact sameHeight
  | logScaledLength => exact sameLog
  | log251 => exact ⟨rfl, rfl, rfl⟩
  | charge _ _ => exact ⟨rfl, rfl, rfl⟩
  | harmonicPrefix _ _ => exact ⟨rfl, rfl, rfl⟩
  | add _ _ first second =>
    obtain ⟨fl, fh, fv⟩ := first
    obtain ⟨sl, sh, sv⟩ := second
    simp [CentralLateAPExpression.enclosure, Bound.add, Bound.round, fl, fh, fv, sl, sh, sv]
  | neg _ same =>
    obtain ⟨lo, hi, valid⟩ := same
    simp [CentralLateAPExpression.enclosure, Bound.neg, lo, hi, valid]
  | mul _ _ first second =>
    obtain ⟨fl, fh, fv⟩ := first
    obtain ⟨sl, sh, sv⟩ := second
    simp [CentralLateAPExpression.enclosure, Bound.mul, Bound.round, fl, fh, fv, sl, sh, sv]
  | div _ _ first second =>
    obtain ⟨fl, fh, fv⟩ := first
    obtain ⟨sl, sh, sv⟩ := second
    simp [CentralLateAPExpression.enclosure, Bound.divPos, Bound.invPos, Bound.mul, Bound.transport,
      Bound.round, fl, fh, fv, sl, sh, sv]
  | pow _ _ same =>
    obtain ⟨lo, hi, valid⟩ := same
    simp [CentralLateAPExpression.enclosure, centralLateAPPow, Bound.round, lo, hi, valid]
  | exp _ same =>
    obtain ⟨lo, hi, valid⟩ := same
    simp [CentralLateAPExpression.enclosure, centralLateAPExp, Bound.round, lo, hi, valid]
  | coshRemainder _ same =>
    obtain ⟨lo, hi, valid⟩ := same
    simp [CentralLateAPExpression.enclosure, centralLateAPCoshRemainder, Bound.round, lo, hi, valid]

private theorem centralLateAP_metadata_irrel {left right : ℕ} {pairActive : Bool} {length : ℝ}
    (positive : 0 < left) (ordered : left ≤ right) (first : (left : ℝ) ≤ length) (last : length ≤ (right : ℝ)) :
    (centralLateAPCell left right pairActive positive first last).valid =
      (centralLateAPCellAtLeft left right positive ordered pairActive).valid ∧
    (centralLateAPCell left right pairActive positive first last).hi =
      (centralLateAPCellAtLeft left right positive ordered pairActive).hi := by
  let low : (left : ℝ) ≤ (left : ℝ) := le_rfl
  let high : (left : ℝ) ≤ (right : ℝ) := Nat.cast_le.mpr ordered
  have evaluated := centralLateAP_enclosure_irrel
    (centralLateAPLengthBound left right first last)
    (centralLateAPLengthBound left right low high)
    (centralLateAPLogLength left right positive first last)
    (centralLateAPLogLength left right positive low high)
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (CentralLateAPExpression.weightedCost pairActive)
  exact ⟨evaluated.2.2, evaluated.2.1⟩

theorem centralLateAPCell_sound {left right : ℕ} {length : ℝ} {pairActive : Bool}
    (first : (left : ℝ) ≤ length) (last : length ≤ (right : ℝ))
    (checked : centralLateAPCellChecked left right pairActive = true) :
    (CentralLateAPExpression.weightedCost pairActive).evaluate length ≤ 1.157 := by
  by_cases legal : 0 < left ∧ left ≤ right
  · rw [centralLateAPCellChecked, dif_pos legal] at checked
    obtain ⟨valid, upper⟩ := Bool.and_eq_true_iff.mp checked
    have checkUpper := of_decide_eq_true upper
    let enclosure := centralLateAPCell left right pairActive legal.1 first last
    have metadata := centralLateAP_metadata_irrel legal.1 legal.2 first last (pairActive := pairActive)
    have bound := (enclosure.sound (metadata.1.trans valid)).2
    have envelope : (enclosure.hi : ℝ) ≤ 1.157 := by
      change ((centralLateAPCell left right pairActive legal.1 first last).hi : ℝ) ≤ _
      rw [metadata.2]
      have ordered := (Rat.cast_le (K := ℝ)).mpr checkUpper
      norm_num at ordered ⊢
      exact ordered
    exact bound.trans envelope
  · simp [centralLateAPCellChecked, legal] at checked

#print axioms centralLateAPCell_sound

end

end UnifiedSievePilot
