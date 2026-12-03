import SprintCentralOrdinaryLateEnvelopeCell

namespace UnifiedSievePilot

open Real

noncomputable section

/-- A certificate lists the right endpoints of adjacent closed intervals. -/
def centralLateAPSpanChecked (pairActive : Bool) : ℕ → List ℕ → ℕ → Bool
  | _, [], _ => false
  | left, [right], finish => decide (right = finish) && centralLateAPCellChecked left right pairActive
  | left, right :: next :: rest, finish => centralLateAPCellChecked left right pairActive &&
      centralLateAPSpanChecked pairActive right (next :: rest) finish

def CentralLateAPSpan (left right : ℕ) (pairActive : Bool) : Prop :=
  ∀ {length : ℝ}, (left : ℝ) ≤ length → length ≤ (right : ℝ) →
    (CentralLateAPExpression.weightedCost pairActive).evaluate length ≤ 1.157

theorem centralLateAPSpan_sound {left finish : ℕ} {rightEndpoints : List ℕ} {pairActive : Bool}
    (checked : centralLateAPSpanChecked pairActive left rightEndpoints finish = true) :
    CentralLateAPSpan left finish pairActive := by
  intro length lower upper
  induction rightEndpoints generalizing left with
  | nil => simp [centralLateAPSpanChecked] at checked
  | cons right tail previous =>
    cases tail with
    | nil =>
      simp only [centralLateAPSpanChecked, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
      exact centralLateAPCell_sound lower (by rwa [checked.1]) checked.2
    | cons next later =>
      simp only [centralLateAPSpanChecked, Bool.and_eq_true_iff] at checked
      by_cases contained : length ≤ (right : ℝ)
      · exact centralLateAPCell_sound lower contained checked.1
      · exact previous checked.2 (le_of_not_ge contained)

theorem centralLateAPSpan_join {left middle right : ℕ} {pairActive : Bool}
    (first : CentralLateAPSpan left middle pairActive)
    (second : CentralLateAPSpan middle right pairActive) : CentralLateAPSpan left right pairActive := by
  intro length lower upper
  by_cases inside : length ≤ (middle : ℝ)
  · exact first lower inside
  · exact second (le_of_not_ge inside) upper

theorem centralLateAPEnvelope_of_spans
    (before : CentralLateAPSpan 108 134 false) (after : CentralLateAPSpan 134 285 true)
    {length : ℝ} (lower : 108 ≤ length) (upper : length ≤ 285) :
    centralOrdinaryLateAPEnvelope length ≤ 1.157 := by
  by_cases early : length < 134
  · rw [centralOrdinaryLateAPEnvelope, if_pos early]
    exact before lower early.le
  · rw [centralOrdinaryLateAPEnvelope, if_neg early]
    exact after (le_of_not_gt early) upper

#print axioms centralLateAPEnvelope_of_spans

end

end UnifiedSievePilot
