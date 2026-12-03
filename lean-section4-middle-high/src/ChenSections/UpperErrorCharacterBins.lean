import ChenSections.UpperErrorCharacterZeros
import ChenSections.UpperErrorTernary.LogSum

namespace ChenSections.UpperErrorCharacterZeros

open Real Finset Complex
noncomputable section

/-- An upper bound for all inverse-square weighted bins past height M.
The logarithmic numerator is retained in the tail. -/
theorem inverse_square_log_tail (A : ℝ) (hA : 0≤A) (M K : ℕ) (hM : 1≤M) :
    ∑ j ∈ range K, (A+Real.log ((M:ℝ)+(j:ℝ)+1))/((M:ℝ)+(j:ℝ)+1)^2 ≤
      (A+2+Real.log M)/M := by
  let G (j : ℕ) := (A+2+Real.log ((M:ℝ)+(j:ℝ)))/((M:ℝ)+(j:ℝ))
  have hstep (t : ℝ) (ht : 1≤t) :
      (A+Real.log (t+1))/(t+1)^2 ≤
        (A+2+Real.log t)/t - (A+2+Real.log (t+1))/(t+1) := by
    have ht0 : 0<t := by linarith
    have ht1 : 0<t+1 := by linarith
    have hΔ := Real.log_le_sub_one_of_pos (div_pos ht1 ht0)
    rw [Real.log_div ht1.ne' ht0.ne'] at hΔ
    have hΔ' : Real.log (t+1)-Real.log t≤1/t := by
      apply hΔ.trans_eq
      field_simp
      ring
    have hlog1 : Real.log (t+1) ≤ Real.log t+1 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) ht]
    have hL : 0≤A+1+Real.log t := by linarith [Real.log_nonneg ht]
    have hfinal : (A+Real.log (t+1))/(t+1)^2 ≤ (A+1+Real.log t)/(t*(t+1)) := by
      apply div_le_div₀ (by linarith [Real.log_nonneg (show 1≤t+1 by linarith)])
        (by linarith) (by positivity) (by nlinarith)
    apply hfinal.trans
    rw [le_div_iff₀ ht0] at hΔ'
    field_simp
    nlinarith only [hΔ']
  have hsum := sum_le_sum (s:=range K) (fun j _ => hstep ((M:ℝ)+(j:ℝ)) (by
    have : (1:ℝ)≤M := by exact_mod_cast hM
    linarith [Nat.cast_nonneg (α:=ℝ) j]))
  have he (j : ℕ) : G (j+1)=(A+2+Real.log ((M:ℝ)+(j:ℝ)+1))/((M:ℝ)+(j:ℝ)+1) := by
    simp only [G,Nat.cast_add_one,add_assoc]
  change _ ≤ ∑ j ∈ range K, (G j-_) at hsum
  simp_rw [←he] at hsum
  have hd (k : ℕ) : ∑ j ∈ range k, (G j-G (j+1)) = G 0-G k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  rw [hd] at hsum
  have hm' : 1≤(M:ℝ)+(K:ℝ) := by
    have : (1:ℝ)≤M := by exact_mod_cast hM
    linarith [Nat.cast_nonneg (α:=ℝ) K]
  have hn : 0≤G K := div_nonneg (by linarith [Real.log_nonneg hm']) (by linarith)
  apply hsum.trans
  simpa only [G,Nat.cast_zero,add_zero] using sub_le_self (G 0) hn

end
end ChenSections.UpperErrorCharacterZeros
