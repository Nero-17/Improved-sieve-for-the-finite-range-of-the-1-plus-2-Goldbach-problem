import OrdinaryRootTransport
import OrdinaryHighLedger

namespace UnifiedSievePilot

private theorem ordinaryHighVolume_73 : ordinaryHighVolume 73 = ordinaryFiniteVolumeData 79 := by decide +kernel

private theorem ordinaryHighVolume_79 : ordinaryHighVolume 79 = ordinaryFiniteVolumeData 80 := by decide +kernel

theorem ordinaryPilotHighVolume_exact {length : ℝ} (left : (4643 / 100 : ℝ) ≤ length)
    (right : length ≤ (4667 / 100 : ℝ)) :
    let cutoff := Real.exp ((3 / 32 : ℝ) * length)
    (ordinaryHighVolume (ordinaryPilotRootCap cutoff) : ℝ) = ordinaryPrimeVolumeBefore cutoff := by
  dsimp only
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  change (ordinaryHighVolume (ordinaryPilotRootCap cutoff) : ℝ) = ordinaryPrimeVolumeBefore cutoff
  have limits := ordinaryPilot_primeCutoff left right
  unfold ordinaryPilotRootCap
  by_cases below : cutoff ≤ 79
  · rw [ite_eq_left below, ordinaryHighVolume_73]
    exact (ordinaryPilotCutoffVolumeBelow79 limits.1 below).symm
  · rw [ite_eq_right below, ordinaryHighVolume_79]
    exact (ordinaryPilotCutoffVolumeAbove79 (lt_of_not_ge below) limits.2).symm

private theorem ordinaryHighExponentialLower_positive :
    0 < (ordinaryRationalExp (4643 / 200) 32 20).1 := by
  decide +kernel

theorem ordinaryHighErrorNormalization_sound {length : ℝ} (left : (4643 / 100 : ℝ) ≤ length)
    {cap : ℕ} (volumePositive : 0 < ordinaryHighVolume cap) :
    6 * Real.exp (-length / 2) / (ordinaryHighVolume cap : ℝ) ≤ (ordinaryHighErrorNormalization cap : ℝ) := by
  let expLower := (ordinaryRationalExp (4643 / 200) 32 20).1
  let volume := ordinaryHighVolume cap
  have volumeReal : 0 < (volume : ℝ) := by exact_mod_cast volumePositive
  have expLowerPositive : 0 < (expLower : ℝ) := by exact_mod_cast ordinaryHighExponentialLower_positive
  have lower := (ordinaryRationalExp_sound (argument := 4643 / 200) (scale := 32) (terms := 20)
    (by norm_num) (by norm_num) (by decide) (by decide)).1
  push_cast at lower
  have physical : 6 * Real.exp (-length / 2) / (volume : ℝ) ≤ 6 / ((volume : ℝ) * (expLower : ℝ)) := by
    calc
      _ ≤ 6 * Real.exp (-(4643 / 200 : ℝ)) / (volume : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [left])) (by norm_num))
          volumeReal.le
      _ = 6 / ((volume : ℝ) * Real.exp (4643 / 200)) := by rw [Real.exp_neg]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (mul_pos volumeReal expLowerPositive)
        (mul_le_mul_of_nonneg_left lower volumeReal.le)
  have rounded := ordinaryHighPriceRound_sound (scale := (10 ^ 25 : ℚ)) (by norm_num) (6 / (volume * expLower))
  have casted : ((6 / (volume * expLower) : ℚ) : ℝ) ≤ (ordinaryHighErrorNormalization cap : ℝ) := by
    unfold ordinaryHighErrorNormalization
    exact_mod_cast rounded
  push_cast at casted
  exact physical.trans casted

#print axioms ordinaryPilotHighVolume_exact
#print axioms ordinaryHighErrorNormalization_sound

end UnifiedSievePilot
