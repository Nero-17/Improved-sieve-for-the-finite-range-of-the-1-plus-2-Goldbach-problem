import ChenSections.LowerOrdinaryProofExplicit
import ChenSections.UpperSupportProofInputs

/-! Quadratic ζ character sum reconstructed exactly from the finite
integer values of the integrated Mangoldt sum. -/

namespace ChenSections.LowerOrdinaryProof
open UpperSupportProof
open scoped ArithmeticFunction.vonMangoldt BigOperators Classical
noncomputable section

theorem integrated_at_nat (N : ℕ) :
    integratedPsi (N : ℝ) = ∑ n ∈ Finset.range N, ((N : ℝ)-n)*Λ n := by simp [integratedPsi]

theorem twice_sum_integrated (N : ℕ) :
    2*(∑ k ∈ Finset.range N, integratedPsi (k : ℝ)) =
      ∑ n ∈ Finset.range N, (((N : ℝ)-n)^2-((N : ℝ)-n))*Λ n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add,ih,integrated_at_nat,Finset.mul_sum,← Finset.sum_add_distrib,
      Finset.sum_range_succ, Nat.cast_succ]
    have hz : (((N : ℝ)+1-N)^2-((N : ℝ)+1-N))*Λ N = 0 := by ring
    rw [hz,add_zero]
    exact Finset.sum_congr rfl (fun n _ => by ring)

theorem ramp_quadratic_identity {N : ℕ} (hN : 0 < N) :
    (N : ℝ)^2*(∑ n ∈ Finset.range N, mangoldtWeight N n) =
      ((N : ℝ)-1)*integratedPsi N - 2*(∑ k ∈ Finset.range N, integratedPsi (k : ℝ)) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  rw [twice_sum_integrated,integrated_at_nat,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold mangoldtWeight
  field_simp
  ring

theorem ramp_square_sum (N : ℕ) : 6*(∑ m ∈ Finset.range N, (m : ℝ)^2) =
    (N : ℝ)*(N-1 : ℝ)*(2*(N : ℝ)-1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Nat.cast_succ,mul_add,ih]; ring

def rampDeviation (m : ℕ) : ℝ := integratedPsi m - (m : ℝ)^2/2

theorem centered_ramp_identity {N : ℕ} (hN : 0 < N) :
    (N : ℝ)^2*((∑ n ∈ Finset.range N, mangoldtWeight N n) - (N : ℝ)/6) =
      ((N : ℝ)-1)*rampDeviation N - 2*(∑ k ∈ Finset.range N, rampDeviation k) - (N : ℝ)/6 := by
  unfold rampDeviation
  rw [mul_sub,ramp_quadratic_identity hN,Finset.sum_sub_distrib,← Finset.sum_div]
  linarith only [ramp_square_sum N]

theorem principal_quadratic_from_ramp {N : ℕ} (hN : 0 < N)
    (h : ∀ k : ℕ, k ≤ N → |rampDeviation k| ≤ (1/10 : ℝ)*(N : ℝ)*Real.sqrt N) :
    |(∑ n ∈ Finset.range N, mangoldtWeight N n) - (N : ℝ)/6| ≤
      (3/10 : ℝ)*Real.sqrt N + 1 := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : 0 < (N : ℝ)^2 := by positivity
  have hs : |∑ k ∈ Finset.range N, rampDeviation k| ≤
      (N : ℝ)*((1/10 : ℝ)*(N : ℝ)*Real.sqrt N) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have hh := Finset.sum_le_sum (s := Finset.range N) (fun k hk => h k (Finset.mem_range.mp hk).le)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hh
  have h₁ : |((N : ℝ)-1)*rampDeviation N| ≤ (N : ℝ)*((1/10 : ℝ)*(N : ℝ)*Real.sqrt N) := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ (N : ℝ)-1)]
    exact mul_le_mul (by linarith) (h N le_rfl) (abs_nonneg _) (by positivity)
  have hi := congrArg abs (centered_ramp_identity hN)
  rw [abs_mul,abs_of_nonneg hsq.le] at hi
  apply (le_of_mul_le_mul_left _ hsq)
  rw [hi]
  have hterm := abs_sub (((N : ℝ)-1)*rampDeviation N - 2*∑ k ∈ Finset.range N, rampDeviation k) ((N : ℝ)/6)
  have hinner := abs_sub (((N : ℝ)-1)*rampDeviation N) (2*∑ k ∈ Finset.range N, rampDeviation k)
  rw [abs_mul (2 : ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)] at hinner
  rw [abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)] at hterm
  nlinarith only [hterm,hinner,h₁,hs,hn,mul_nonneg (show 0 ≤ (N:ℝ)-1 by linarith) (Nat.cast_nonneg (α := ℝ) N)]

theorem full_column_level_one (N : ℕ) (χ : DirichletCharacter ℂ 1) :
    fullColumn N 1 χ = ((∑ n ∈ Finset.range N, mangoldtWeight N n : ℝ) : ℂ) := by
  unfold fullColumn
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Subsingleton.elim (n : ZMod 1) 1,map_one,mul_one]

end
end ChenSections.LowerOrdinaryProof
