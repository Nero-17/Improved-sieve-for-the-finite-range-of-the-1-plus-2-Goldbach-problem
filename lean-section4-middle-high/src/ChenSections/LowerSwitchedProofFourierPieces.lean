import ChenSections.LowerSwitchedProofFourier
import ChenSections.LowerSwitchedProofFourierShape

/-! Cancellation of all four boundary terms in the first integration by parts.
The resulting three inverse-square transforms have explicit coefficients. -/

namespace ChenSections.LowerSwitchedProofFourierPieces
open LowerSwitchedProofFourier LowerSwitchedProofFourierShape LowerSwitchedProofLongNumerics
open MeasureTheory Set Complex
open scoped Interval
noncomputable section

def transform (l w : ℝ) : ℂ := ∫ t : ℝ, (weight l t:ℂ)*phase w t
def inverseIntegral (a b w : ℝ) : ℂ := ∫ t in a..b, ((1/t^2:ℝ):ℂ)*phase w t

theorem affine_piece {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x y w : ℝ) :
    (I*(w:ℂ))*(∫ t in a..b, ((x+y/t:ℝ):ℂ)*phase w t) =
      ((x+y/b:ℝ):ℂ)*phase w b-((x+y/a:ℝ):ℂ)*phase w a+(y:ℂ)*inverseIntegral a b w := by
  have hp (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t := by
    rw [Set.uIcc_of_le hab] at ht; exact ha.trans_le ht.1
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun t : ℝ => ((x+y/t:ℝ):ℂ)) ((-y/t^2:ℝ):ℂ) t := by
    apply HasDerivAt.ofReal_comp
    convert (hasDerivAt_const t x).add ((recip_deriv (hp t ht).ne').const_mul y) using 1
    · funext; simp [div_eq_mul_inv]
    · ring
  have denominator : ContinuousOn (fun t : ℝ => t ^ 2) (Set.uIcc a b) := continuousOn_id.pow 2
  have realRatio : ContinuousOn (fun t : ℝ => -y / t ^ 2) (Set.uIcc a b) :=
    continuousOn_const.div denominator (fun t ht => pow_ne_zero 2 (hp t ht).ne')
  have hcont : ContinuousOn (fun t : ℝ => ((-y/t^2:ℝ):ℂ)) (Set.uIcc a b) :=
    continuous_ofReal.comp_continuousOn realRatio
  rw [rate_integral w _ _ hd hcont.intervalIntegrable]
  unfold inverseIntegral
  rw [←intervalIntegral.integral_const_mul]
  have hneg : (∫ t in a..b, ((-y/t^2:ℝ):ℂ)*phase w t) =
      -(∫ t in a..b, (y:ℂ)*(((1/t^2:ℝ):ℂ)*phase w t)) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    push_cast
    ring
  rw [hneg,sub_neg_eq_add]

private theorem support_reduction {l : ℝ} (hB : 243/16 ≤ plateauEnd l) (w : ℝ) :
    transform l w = ∫ t in (15.0875:ℝ)..(plateauEnd l+1), (weight l t:ℂ)*phase w t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  unfold transform
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  change ¬ (15.0875 < t ∧ t ≤ plateauEnd l+1) at ht
  rcases not_and_or.mp ht with h | h
  · simp [weight,below (le_of_not_gt h)]
  · simp [weight,above (le_of_not_ge h)]

theorem three_pieces {l : ℝ} (hB : 243/16 ≤ plateauEnd l) (w : ℝ) :
    (I*(w:ℂ))*transform l w =
      (-10*15.0875:ℂ)*inverseIntegral 15.0875 (243/16) w +
      inverseIntegral (243/16) (plateauEnd l) w+
      ((plateauEnd l+1:ℝ):ℂ)*inverseIntegral (plateauEnd l) (plateauEnd l+1) w := by
  let f := fun t : ℝ => (weight l t:ℂ)*phase w t
  have hc : Continuous f := (continuous_ofReal.comp (weight_continuous l)).mul (by unfold phase; fun_prop)
  have hsplit : transform l w =
      (∫ t in (15.0875:ℝ)..(243/16), f t)+(∫ t in (243/16:ℝ)..(plateauEnd l), f t)+
      (∫ t in (plateauEnd l)..(plateauEnd l+1), f t) := by
    rw [support_reduction hB,intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have convert_piece (a b x y : ℝ) (ha : 0 < a) (hab : a ≤ b)
      (hh : ∀ t ∈ Icc a b, weight l t = x+y/t) :
      (I*(w:ℂ))*(∫ t in a..b, f t) =
      (weight l b:ℂ)*phase w b-(weight l a:ℂ)*phase w a+(y:ℂ)*inverseIntegral a b w := by
    rw [hh b ⟨hab,le_rfl⟩,hh a ⟨le_rfl,hab⟩,←affine_piece ha hab]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    simp [f,hh t ht]
  have h₁ := convert_piece 15.0875 (243/16) 10 (-10*15.0875) (by norm_num) (by norm_num)
    (fun t ht => (rising hB ht).trans (by ring))
  have h₂ := convert_piece (243/16) (plateauEnd l) 0 1 (by norm_num) hB
    (fun t ht => (flat ht).trans (by ring))
  have h₃ := convert_piece (plateauEnd l) (plateauEnd l+1) (-1) (plateauEnd l+1)
    (by linarith) (by linarith) (fun t ht => (falling hB ht).trans (by ring))
  rw [hsplit,mul_add,mul_add,h₁,h₂,h₃]
  simp only [weight,below (le_refl (15.0875:ℝ)),above (le_refl (plateauEnd l+1)),zero_div,
    ofReal_zero,zero_mul,ofReal_one,one_mul,ofReal_mul,ofReal_neg]
  norm_num
  ring

end
end ChenSections.LowerSwitchedProofFourierPieces
