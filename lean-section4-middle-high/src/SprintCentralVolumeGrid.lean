import SprintCentralVolumeTicks

namespace UnifiedSievePilot

structure CentralVolumeDirectedCell where
  left : ℕ
  right : ℕ
  dyadic : ℕ
  logTicks : ℕ
  productTicks : ℕ

/-- Verify the integer volume, rational log, and directed normalized product. -/
def CentralVolumeDirectedCell.checked (cell : CentralVolumeDirectedCell) : Bool :=
  decide (cell.right * cell.right ≤ PsiFinite.baseCover) &&
    decide (1 ≤ cell.left) &&
    decide (2 ^ cell.dyadic ≤ cell.left) &&
    decide (cell.productTicks ≤ centralVolumeClosedTicks cell.right) &&
    decide ((cell.logTicks : ℚ) / 10 ^ 10 ≤ (ordinaryRationalLog cell.left cell.dyadic 16).1) &&
    decide ((189 : ℚ) / 256 ≤
      ((cell.productTicks : ℚ) / centralVolumeTickScale) * ((cell.logTicks : ℚ) / 10 ^ 10))

theorem CentralVolumeDirectedCell.sound {cell : CentralVolumeDirectedCell} (checked : cell.checked = true)
    {point : ℝ} (inside : point ∈ Set.Icc (cell.left : ℝ) (cell.right : ℝ)) :
    (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore point * Real.log point := by
  simp only [CentralVolumeDirectedCell.checked, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checked
  obtain ⟨covered, positive, dyadic, product, logarithm, threshold⟩ := checked
  exact centralVolumeCell_of_ticks covered positive dyadic product logarithm threshold inside

/-- A checked grid has contiguous endpoints and certifies every cell. -/
def centralVolumeGridCheck (left right : ℕ) : List CentralVolumeDirectedCell → Bool
  | [] => left == right
  | cell :: rest => (cell.left == left) && cell.checked && centralVolumeGridCheck cell.right right rest

theorem centralVolumeGridCheck_sound {left right : ℕ} {cells : List CentralVolumeDirectedCell}
    (certificate : centralVolumeGridCheck left right cells = true)
    {point : ℝ} (inside : point ∈ Set.Ico (left : ℝ) (right : ℝ)) :
    (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore point * Real.log point := by
  induction cells generalizing left with
  | nil =>
    have same : left = right := by simpa [centralVolumeGridCheck] using certificate
    subst left
    exact ((not_lt_of_ge inside.1) inside.2).elim
  | cons cell rest recurse =>
    simp only [centralVolumeGridCheck, Bool.and_eq_true, beq_iff_eq, and_assoc] at certificate
    obtain ⟨same, checked, remaining⟩ := certificate
    subst left
    by_cases below : point ≤ (cell.right : ℝ)
    · exact CentralVolumeDirectedCell.sound checked ⟨inside.1, below⟩
    · exact recurse remaining ⟨(lt_of_not_ge below).le, inside.2⟩

theorem centralVolumeIco_join {left middle right point : ℝ}
    (leftCovered : point ∈ Set.Ico left middle → (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore point * Real.log point)
    (rightCovered : point ∈ Set.Ico middle right → (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore point * Real.log point)
    (inside : point ∈ Set.Ico left right) :
    (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore point * Real.log point := by
  rcases lt_or_ge point middle with leftSide | rightSide
  · exact leftCovered ⟨inside.1, leftSide⟩
  · exact rightCovered ⟨rightSide, inside.2⟩

#print axioms centralVolumeGridCheck_sound

end UnifiedSievePilot
