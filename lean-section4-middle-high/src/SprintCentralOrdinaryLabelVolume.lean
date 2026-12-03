import SprintCentralVolumeTicks
import SprintCentralOrdinaryLabelFinite
import SprintTailBaseLabels
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Real

def centralLabelLowerCell_check (left right : ℕ) : Bool :=
  decide (1 ≤ left) && decide (right * right ≤ PsiFinite.baseCover) &&
    decide (2 ^ Nat.log2 left ≤ left) &&
    decide ((0.7397 : ℚ) ≤ (centralVolumeClosedTicks right : ℚ) / centralVolumeTickScale *
      (ordinaryRationalLog left (Nat.log2 left) 12).1)

private theorem centralLabelLowerCell_sound {left right : ℕ}
    (validated : centralLabelLowerCell_check left right = true)
    {point : ℝ} (inside : point ∈ Set.Icc (left : ℝ) (right : ℝ)) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  simp only [centralLabelLowerCell_check, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at validated
  obtain ⟨positive, covered, scale, checked⟩ := validated
  have oneBelow : (1 : ℝ) ≤ left := by exact_mod_cast positive
  have logBound := (ordinaryRationalLog_sound (input := left) (scale := Nat.log2 left) scale 12).1
  have bound := (Rat.cast_le (K := ℝ)).mpr checked
  push_cast at bound
  apply centralOrdinaryVolume_of_cell oneBelow inside
  refine (show (0.7397 : ℝ) ≤ (centralVolumeClosedTicks right : ℝ) / centralVolumeTickScale *
      ((ordinaryRationalLog left (Nat.log2 left) 12).1 : ℝ) by simpa using bound).trans ?_
  exact (mul_le_mul_of_nonneg_left (show
    ((ordinaryRationalLog left (Nat.log2 left) 12).1 : ℝ) ≤ log (left : ℝ) by simpa using logBound)
    (by positivity : 0 ≤ (centralVolumeClosedTicks right : ℝ) / centralVolumeTickScale)).trans
    (mul_le_mul_of_nonneg_right (centralVolumeClosedTicks_le covered) (log_nonneg oneBelow))

def centralLabelLowerGrid_check (last : ℕ) : ℕ → List ℕ → Bool
  | left, [] => left == last
  | left, right :: rest => centralLabelLowerCell_check left right && centralLabelLowerGrid_check last right rest

private theorem centralLabelLowerGrid_sound {left last : ℕ} {rights : List ℕ}
    (checked : centralLabelLowerGrid_check last left rights = true)
    {point : ℝ} (inside : point ∈ Set.Ico (left : ℝ) (last : ℝ)) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  induction rights generalizing left with
  | nil =>
    have final : left = last := by simpa [centralLabelLowerGrid_check] using checked
    subst left
    exact (not_lt_of_ge inside.1 inside.2).elim
  | cons right rest recurse =>
    simp only [centralLabelLowerGrid_check, Bool.and_eq_true] at checked
    by_cases below : point ≤ (right : ℝ)
    · exact centralLabelLowerCell_sound checked.1 ⟨inside.1, below⟩
    · exact recurse checked.2 ⟨(lt_of_not_ge below).le, inside.2⟩

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem centralLabelVolumeBlock1 {point : ℝ} (inside : point ∈ Set.Ico 4607 5208) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  have verified : centralLabelLowerGrid_check 5208 4607
      [4638, 4656, 4672, 4690, 4720, 4732, 4758, 4788, 4800, 4816, 4860, 4908,
       4950, 4986, 5008, 5020, 5038, 5058, 5080, 5100, 5112, 5146, 5178, 5208] = true := by decide +kernel
  exact centralLabelLowerGrid_sound verified (by exact_mod_cast inside)

private theorem centralLabelVolumeBlock2 {point : ℝ} (inside : point ∈ Set.Ico 5208 5980) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  have verified : centralLabelLowerGrid_check 5980 5208
      [5236, 5278, 5322, 5386, 5436, 5478, 5518, 5556, 5590, 5646, 5682, 5716,
       5742, 5790, 5826, 5850, 5866, 5878, 5880, 5896, 5902, 5922, 5938, 5980] = true := by decide +kernel
  exact centralLabelLowerGrid_sound verified (by exact_mod_cast inside)

private theorem centralLabelVolumeBlock3 {point : ℝ} (inside : point ∈ Set.Ico 5980 6870) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  have verified : centralLabelLowerGrid_check 6870 5980
      [6036, 6088, 6132, 6196, 6246, 6286, 6316, 6342, 6360, 6372, 6378, 6388,
       6396, 6420, 6450, 6480, 6546, 6580, 6636, 6690, 6736, 6790, 6832, 6870] = true := by decide +kernel
  exact centralLabelLowerGrid_sound verified (by exact_mod_cast inside)

private theorem centralLabelVolumeBlock4 {point : ℝ} (inside : point ∈ Set.Ico 6870 8368) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  have verified : centralLabelLowerGrid_check 8368 6870
      [6910, 6960, 6996, 7026, 7056, 7102, 7158, 7212, 7252, 7320, 7410, 7506,
       7572, 7638, 7690, 7740, 7816, 7878, 7936, 8016, 8100, 8190, 8272, 8368] = true := by decide +kernel
  exact centralLabelLowerGrid_sound verified (by exact_mod_cast inside)

private theorem centralLabelVolumeBlock5 {point : ℝ} (inside : point ∈ Set.Ico 8368 10426) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  have verified : centralLabelLowerGrid_check 10426 8368
      [8460, 8580, 8688, 8778, 8860, 8950, 9040, 9136, 9226, 9322, 9418, 9478,
       9546, 9628, 9718, 9790, 9856, 9922, 10008, 10098, 10176, 10258, 10330, 10426] = true := by decide +kernel
  exact centralLabelLowerGrid_sound verified (by exact_mod_cast inside)

private theorem centralLabelVolumeBlock6 {point : ℝ} (inside : point ∈ Set.Ico 10426 13882) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  have verified : centralLabelLowerGrid_check 13882 10426
      [10512, 10612, 10710, 10836, 10948, 11070, 11196, 11320, 11470, 11632, 11820, 11980,
       12148, 12322, 12490, 12636, 12790, 12940, 13092, 13240, 13398, 13576, 13728, 13882] = true := by decide +kernel
  exact centralLabelLowerGrid_sound verified (by exact_mod_cast inside)

private theorem centralLabelVolumeBlock7 {point : ℝ} (inside : point ∈ Set.Ico 13882 19086) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  have verified : centralLabelLowerGrid_check 19086 13882
      [14056, 14280, 14518, 14736, 14928, 15138, 15328, 15510, 15678, 15822, 15990, 16182,
       16380, 16606, 16842, 17076, 17332, 17572, 17836, 18076, 18300, 18516, 18772, 19086] = true := by decide +kernel
  exact centralLabelLowerGrid_sound verified (by exact_mod_cast inside)

private theorem centralLabelVolumeBlock8 {point : ℝ} (inside : point ∈ Set.Ico 19086 25002) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  have verified : centralLabelLowerGrid_check 25002 19086
      [19426, 19752, 20070, 20368, 20718, 21060, 21406, 21738, 22066, 22390, 22720, 23040,
       23368, 23718, 24028, 24358, 24732, 25002] = true := by decide +kernel
  exact centralLabelLowerGrid_sound verified (by exact_mod_cast inside)

/-- The actual continuous prime cutoff in the first central interval
has the stronger normalized lower volume needed by the Rosser labels. -/
theorem centralOrdinaryLabel_volume {point : ℝ} (lower : (4607 : ℝ) ≤ point) (upper : point < 25002) :
    (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  by_cases inBlock1 : point < 5208
  · exact centralLabelVolumeBlock1 ⟨lower, inBlock1⟩
  by_cases inBlock2 : point < 5980
  · exact centralLabelVolumeBlock2 ⟨(le_of_not_gt inBlock1), inBlock2⟩
  by_cases inBlock3 : point < 6870
  · exact centralLabelVolumeBlock3 ⟨(le_of_not_gt inBlock2), inBlock3⟩
  by_cases inBlock4 : point < 8368
  · exact centralLabelVolumeBlock4 ⟨(le_of_not_gt inBlock3), inBlock4⟩
  by_cases inBlock5 : point < 10426
  · exact centralLabelVolumeBlock5 ⟨(le_of_not_gt inBlock4), inBlock5⟩
  by_cases inBlock6 : point < 13882
  · exact centralLabelVolumeBlock6 ⟨(le_of_not_gt inBlock5), inBlock6⟩
  by_cases inBlock7 : point < 19086
  · exact centralLabelVolumeBlock7 ⟨(le_of_not_gt inBlock6), inBlock7⟩
  exact centralLabelVolumeBlock8 ⟨(le_of_not_gt inBlock7), upper⟩

private theorem centralCutoff_at90 : (4607 : ℝ) ≤ exp ((3 / 32 : ℝ) * 90) := by
  have bound := (ordinaryRationalExp_sound (argument := (135 / 16 : ℚ)) (scale := 9) (terms := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at bound ⊢
  linarith only [bound]

private theorem centralCutoff_at108 : exp ((3 / 32 : ℝ) * 108) < 25001 := by
  have bound := (ordinaryRationalExp_sound (argument := (81 / 8 : ℚ)) (scale := 11) (terms := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at bound ⊢
  linarith only [bound]

theorem centralOrdinaryLabel_cutoff_bounds {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108) :
    (4607 : ℝ) ≤ exp ((3 / 32) * length) ∧ exp ((3 / 32) * length) < 25001 := by
  exact ⟨centralCutoff_at90.trans (exp_le_exp.mpr (by linarith only [lower])),
    (exp_le_exp.mpr (by linarith only [upper] : (3 / 32 : ℝ) * length ≤ (3 / 32) * 108)).trans_lt centralCutoff_at108⟩

/-- At initial central lengths all physical predecessor labels satisfy
the manuscript's logarithmic comparison, uniformly in their draws. -/
theorem centralOrdinaryLabel_initial {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108)
    (sample : ℕ → ℝ) {prime : ℕ} (afterSmall : 13 ≤ prime)
    (belowCutoff : (prime : ℝ) ≤ exp ((3 / 32) * length))
    (drawNonnegative : 0 ≤ sample prime) (drawUpper : sample prime ≤ 1) :
    (0.9963 : ℝ) * log (prime : ℝ) ≤ ordinaryPhysicalLabel length sample prime := by
  let cutoff := exp ((3 / 32) * length)
  obtain ⟨cutoffLower, cutoffUpper⟩ := centralOrdinaryLabel_cutoff_bounds lower upper
  have numerator := centralOrdinaryLabel_volume cutoffLower (cutoffUpper.trans (by norm_num))
  change (0.7397 : ℝ) ≤ ordinaryPrimeVolumeBefore cutoff * log (exp ((3 / 32) * length)) at numerator
  rw [log_exp] at numerator
  have primeUpperReal : (prime : ℝ) ≤ 25001 := belowCutoff.trans cutoffUpper.le
  have primeUpper : prime ≤ 25001 := by exact_mod_cast primeUpperReal
  have denominator := centralOrdinaryLabel_finite afterSmall primeUpper
  apply sprintTail_label_ge_log_of_volume_ratio sample (by omega) (by norm_num) drawNonnegative drawUpper
  have scaled := mul_le_mul_of_nonneg_left denominator (by norm_num : (0 : ℝ) ≤ 0.9963)
  nlinarith only [scaled, numerator]

#print axioms centralOrdinaryLabel_volume
#print axioms centralOrdinaryLabel_initial

end UnifiedSievePilot
