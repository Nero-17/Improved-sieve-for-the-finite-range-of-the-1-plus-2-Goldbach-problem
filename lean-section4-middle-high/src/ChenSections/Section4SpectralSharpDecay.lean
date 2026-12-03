import ChenSections.Section4SpectralFormula

namespace ChenSections.Section4Spectrum.Window
open Complex Set MeasureTheory LowerSwitchedProofFourier LowerSwitchedProofFourierPieces
open scoped Interval
noncomputable section

private theorem inverse_join {a b c : ℝ} (ha : 0<a) (hb : a≤b) (hc : b≤c) (t : ℝ) :
    inverseIntegral a b t+inverseIntegral b c t=inverseIntegral a c t := by
  have hi (p q : ℝ) (hp : 0<p) (hpq : p≤q) :
      IntervalIntegrable (fun x : ℝ => ((1/x^2:ℝ):ℂ)*phase t x) volume p q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    apply ContinuousOn.mul _ (by unfold phase; fun_prop)
    apply continuous_ofReal.comp_continuousOn
    apply continuousOn_const.div (continuous_id.pow 2).continuousOn
    intro x hx
    exact (sq_pos_of_pos (hp.trans_le hx.1)).ne'
  exact intervalIntegral.integral_add_adjacent_intervals (hi a b ha hb) (hi b c (ha.trans_le hb) hc)

private theorem second_piece {a b : ℝ} (ha : 0<a) (hab : a≤b) (z t : ℝ) :
    |t| *‖(z:ℂ)*inverseIntegral a b t‖ ≤ |z| *(2/a^2) := by
  have hh := (inverse_square_piece ha hab t).2
  change |t| *‖inverseIntegral a b t‖ ≤ _ at hh
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg z)

/-- Merging the two adjacent inverse-square integrals before taking absolute values
retains the cancellation at the right plateau endpoint. -/
theorem verifier_second_decay (W : Window) (t : ℝ) :
    ‖W.transform t‖*t^2 ≤ 2/((W.first-W.left)*W.left)+2/W.first^2+
      2/((W.right-W.last)*W.last) := by
  have hA := W.positive.trans W.lower
  have hB := hA.trans_le W.plateau
  have hU := sub_pos.mpr W.lower
  have hV := sub_pos.mpr W.upper
  have hsplit := inverse_join hA W.plateau W.upper.le t
  have hcoef : W.right/(W.right-W.last)=1+W.last/(W.right-W.last) := by
    field_simp [hV.ne']
    ring
  have he := W.three_pieces t
  rw [hcoef] at he
  push_cast at he
  have hm :
      (I*(t:ℂ))*W.transform t =
        ((-W.left/(W.first-W.left):ℝ):ℂ)*inverseIntegral W.left W.first t+
        inverseIntegral W.first W.right t+
        ((W.last/(W.right-W.last):ℝ):ℂ)*inverseIntegral W.last W.right t := by
    rw [he,←hsplit]
    push_cast
    ring
  have hh := congrArg norm hm
  rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at hh
  have ht := mul_le_mul_of_nonneg_left (hh.le.trans ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl))) (abs_nonneg t)
  rw [mul_add,mul_add] at ht
  have hl := second_piece W.positive W.lower.le (-W.left/(W.first-W.left)) t
  have hmid := (inverse_square_piece hA (W.plateau.trans W.upper.le) t).2
  change |t| * ‖inverseIntegral W.first W.right t‖ ≤ 2/W.first^2 at hmid
  have hf := second_piece hB W.upper.le (W.last/(W.right-W.last)) t
  have sum := ht.trans (add_le_add (add_le_add hl hmid) hf)
  have hv : |t| * (|t| * ‖W.transform t‖)=‖W.transform t‖*t^2 := by
    rw [←mul_assoc,←sq,sq_abs,mul_comm]
  rw [hv, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr W.positive.le) hU.le),
    abs_of_pos (div_pos hB hV)] at sum
  refine sum.trans_eq ?_
  field_simp [W.positive.ne',hA.ne',hB.ne',hU.ne',hV.ne']

theorem jumps_variation_eq (W : Window) :
    (1/W.left+1/W.first)/(W.first-W.left)+(1/W.last+1/W.right)/(W.right-W.last)+
      (W.left*(1/W.left^2-1/W.first^2)/(W.first-W.left)+1/W.first^2-1/W.last^2+
      W.right*(1/W.last^2-1/W.right^2)/(W.right-W.last)) =
    2/((W.first-W.left)*W.left)+2/W.first^2+2/((W.right-W.last)*W.last) := by
  have hA := W.positive.trans W.lower
  have hB := hA.trans_le W.plateau
  field_simp [W.positive.ne',hA.ne',hB.ne',(hB.trans W.upper).ne',
    (sub_pos.mpr W.lower).ne',(sub_pos.mpr W.upper).ne']
  ring

end
end ChenSections.Section4Spectrum.Window
