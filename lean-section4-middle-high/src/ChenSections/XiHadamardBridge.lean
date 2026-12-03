import ChenSections.DirichletZeros
import ChenSections.IntegratedZetaBounds
import Zeta.ArgZeta.ShiftIdentity

namespace ChenSections.XiHadamardBridge

theorem xi_zero_on_critical_line [GeneralizedRiemannHypothesis] (index : RiemannXiZerosIndex) :
    (riemannXiZeros index).re = 1/2 := by
  apply DirichletZeros.zeta_zero_critical_line
    (riemannXiZeros index)
    (riemannZeta_eq_zero_of_riemannXi_eq_zero (riemannXi_riemannXiZeros_eq_zero index))
  · rintro ⟨n, hn⟩
    have h := riemannXiZeros_re_pos index
    rw [hn] at h
    norm_num [Complex.mul_re, Complex.add_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro hone
    have h := riemannXiZeros_re_lt_one index
    simp [hone] at h

theorem xi_zero_mass [GeneralizedRiemannHypothesis] :
    HasSum (fun index : RiemannXiZerosIndex => (‖riemannXiZeros index‖ ^ 2)⁻¹)
      (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) := by
  exact IntegratedZetaBounds.zero_mass_of_hadamard_at_zero riemannXiZeros
    xi_zero_on_critical_line summable_re_inv_riemannXiZeros
    (by
      change (logDeriv riemannXi 0).re + ∑' i, ((riemannXiZeros i)⁻¹).re = 0
      exact hadamardConst_add_tsum_re_inv_riemannXiZeros_eq_zero)

theorem xi_integrated_zero_sum_bound [GeneralizedRiemannHypothesis] {x : ℝ} (hx : 0 < x) :
    Summable (fun i : RiemannXiZerosIndex =>
      (x : ℂ) ^ (riemannXiZeros i + 1) / (riemannXiZeros i * (riemannXiZeros i + 1))) ∧
    ‖∑' i : RiemannXiZerosIndex,
      (x : ℂ) ^ (riemannXiZeros i + 1) / (riemannXiZeros i * (riemannXiZeros i + 1))‖ ≤
      0.0463 * x ^ (3/2 : ℝ) :=
  IntegratedZetaBounds.integrated_zero_sum_bound riemannXiZeros xi_zero_on_critical_line
    xi_zero_mass hx

end ChenSections.XiHadamardBridge
