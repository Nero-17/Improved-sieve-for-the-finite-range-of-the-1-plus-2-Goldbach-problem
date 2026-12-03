import SprintTailSwitchedSmoothCore
import SprintTailSelbergMass
import ChenSections.MiddleRevisedCentralSelbergNormalizer

namespace UnifiedSievePilot

open Finset Real ChenSections.MiddleRevised

/-- Pay for the physical short-prime collision before decomposing the smoothed square. -/
theorem centralSwitched_core_le_smooth {N : ℕ} (lower : 90 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    switchedCoreScore N radius ≤
      upperSwitchSelbergCompensation length * sprintTailSwitchedSmoothCore lower radius := by
  intro length radius
  obtain ⟨cutoff, radiusAbove⟩ := sprintSwitched_geometry
    ((by norm_num : (42 : ℝ) ≤ 90).trans lower)
  have radiusPositive : 0 < radius := (by decide : 0 < 7).trans_le
    ((Nat.le_floor_iff (switchedRadius_pos _).le).mpr (by exact_mod_cast cutoff.le.trans radiusAbove))
  have largePrime (p : ℕ) (member : p ∈ switchedEligiblePrimes radius) : 2 < p :=
    (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec member).1
  have massPositive := switchedDivisorMass_pos largePrime radiusPositive
  let smoothCutoff := exp ((3 / 32) * length - 1 / 80)
  have smoothLarge : 3 < smoothCutoff := by
    unfold smoothCutoff length
    linarith only [lower, add_one_le_exp ((3 / 32) * log (N : ℝ) - 1 / 80)]
  have atShort (triple : ℕ × ℕ × ℕ) (member : triple ∈ switchedAmbientTriples N) :
      smoothCutoff ≤ (triple.1 : ℝ) := by
    refine (exp_le_exp.mpr (show (3 / 32) * length - 1 / 80 ≤ (3 / 32) * length by linarith)).trans ?_
    exact (mem_filter.mp member).2.2.1.le
  have shortLarge (triple : ℕ × ℕ × ℕ) (member : triple ∈ switchedAmbientTriples N) : 3 < triple.1 := by
    exact_mod_cast smoothLarge.trans_le (atShort triple member)
  refine sprintTailSwitched_core_le_smooth lower (upperSwitchSelbergCompensation_nonneg _) ?_ massPositive.ne' ?_
  · intro triple member
    exact (switchedCompensator_denominator_pos largePrime radiusPositive (shortLarge triple member)).ne'
  · intro triple member
    have gapPositive : 0 < smoothCutoff - 2 := by linarith only [smoothLarge]
    have deducted : 0 < 1 - 1 / (smoothCutoff - 2) :=
      sub_pos.mpr ((div_lt_one gapPositive).mpr (by linarith only [smoothLarge]))
    have subtraction := sub_le_sub_left
      (one_div_le_one_div_of_le gapPositive (sub_le_sub_right (atShort triple member) 2)) 1
    calc
      _ ≤ (1 / (1 - 1 / ((triple.1 : ℝ) - 2))) ^ 2 :=
        sprintTailExactCollision_le radiusPositive (shortLarge triple member)
      _ ≤ (1 / (1 - 1 / (smoothCutoff - 2))) ^ 2 :=
        pow_le_pow_left₀ (one_div_nonneg.mpr (deducted.le.trans subtraction))
          (one_div_le_one_div_of_le deducted subtraction) 2
      _ = _ := by
        unfold upperSwitchSelbergCompensation upperSwitchSelbergShortCutoff smoothCutoff
        rw [one_div_pow]

#print axioms centralSwitched_core_le_smooth

end UnifiedSievePilot
