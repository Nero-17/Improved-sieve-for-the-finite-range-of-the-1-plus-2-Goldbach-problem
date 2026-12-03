import ChenSections.UpperSupportProofInputs

namespace ChenSections.UpperSupportProof

noncomputable section

theorem integratedPsi_as_ramps (x w : ℝ) (hx : x ≤ w) :
    integratedPsi x = ∑ n ∈ Finset.range ⌈w⌉₊,
      max (x-(n:ℝ)) 0 * ArithmeticFunction.vonMangoldt n := by
  unfold integratedPsi
  calc
    _ = ∑ n ∈ Finset.range ⌈x⌉₊, max (x-(n:ℝ)) 0 * ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_congr rfl
      intro n hn
      have h := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
      rw [max_eq_left (by linarith)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.ceil_le_ceil hx))
      intro n _ hn
      have h : x ≤ (n:ℝ) := by simpa only [Finset.mem_range, Nat.lt_ceil, not_lt] using hn
      simp [max_eq_right (show x-(n:ℝ) ≤ 0 by linarith)]

theorem psiLeft_as_steps (x w : ℝ) (hx : x ≤ w) :
    psiLeft x = ∑ n ∈ Finset.range ⌈w⌉₊,
      if (n:ℝ) < x then ArithmeticFunction.vonMangoldt n else 0 := by
  unfold psiLeft
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  exact ⟨fun hn => ⟨hn.trans_le hx,hn⟩, And.right⟩

/-- Every ramp admits the strict left slope as a subgradient, also at
the jump. Summing over the common finite support proves convexity in
the precise form needed by the two finite differences. -/
theorem integratedPsi_supporting_slope (x y : ℝ) :
    integratedPsi x + (y-x) * psiLeft x ≤ integratedPsi y := by
  rw [integratedPsi_as_ramps x (max x y) (le_max_left ..),
      integratedPsi_as_ramps y (max x y) (le_max_right ..),
      psiLeft_as_steps x (max x y) (le_max_left ..), Finset.mul_sum,
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  by_cases hn : (n:ℝ) < x
  · rw [ite_eq_left hn, max_eq_left (by linarith : 0 ≤ x-(n:ℝ))]
    have h := mul_le_mul_of_nonneg_right (le_max_left (y-(n:ℝ)) 0)
      (@ArithmeticFunction.vonMangoldt_nonneg n)
    linarith
  · rw [ite_eq_right hn, max_eq_right (by linarith : x-(n:ℝ) ≤ 0)]
    simpa using (mul_nonneg (le_max_right (y-(n:ℝ)) 0)
      (@ArithmeticFunction.vonMangoldt_nonneg n))

theorem integratedError_supporting_slope (c x y : ℝ) :
    integratedError c x + slopeError x * (y-x) - (y-x)^2/2 ≤ integratedError c y := by
  unfold integratedError slopeError
  linarith only [integratedPsi_supporting_slope x y]

/-- The bounds on the actual left slope at every real endpoint,
starting with the integrated explicit-formula error only. -/
theorem left_slope_bounds (c : ℝ)
    (herr : ∀ w : ℝ, 18 ≤ w → |integratedError c w| ≤ 0.047*w^(3/2:ℝ))
    (x : ℝ) (hx : 23 ≤ x) :
    -0.44*x^(3/4:ℝ) < slopeError x ∧ slopeError x < 0.48*x^(3/4:ℝ) := by
  let t := x^(1/4:ℝ)
  have hx0 : 0 < x := by linarith
  have ht : 0 < t := Real.rpow_pos_of_pos hx0 _
  have hpow (n : ℕ) : t^n = x^((1/4:ℝ)*n) := by
    unfold t
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  have ht4 : t^4 = x := by simpa using hpow 4
  have ht3 : t^3 = x ^ (3/4:ℝ) := by
    convert hpow 3 using 1
    norm_num
  have ht6 : t^6 = x ^ (3/2:ℝ) := by
    convert hpow 6 using 1
    norm_num
  have ht21 : (2.1:ℝ) ≤ t := by
    by_contra! hh
    have h := pow_lt_pow_left₀ hh ht.le (by decide : 4 ≠ 0)
    rw [ht4] at h
    norm_num at h
    linarith
  have hh : 0.44*t^3 ≤ 0.21*x := by
    rw [← ht4]
    nlinarith only [mul_nonneg (show 0 ≤ t-2.1 by linarith)
      (show 0 ≤ t^3 by positivity), show 0 ≤ t^3 by positivity]
  have hright : (x+0.44*t^3) ^ (3/2:ℝ) ≤ 1.331*t^6 := by
    calc
      _ ≤ (1.21*x)^(3/2:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) hx0.le, ← ht6,
          show (1.21:ℝ) = 1.1^(2:ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1.1)]
        norm_num
  have hleft : (x-0.44*t^3)^(3/2:ℝ) ≤ t^6 := by
    rw [ht6]
    apply Real.rpow_le_rpow (by linarith : 0 ≤ x-0.44*t^3) _ (by norm_num)
    nlinarith only [show 0 ≤ t^3 by positivity]
  have center := abs_le.mp (herr x (by linarith))
  rw [← ht6] at center
  have plus := (abs_le.mp (herr (x+0.44*t^3) (by nlinarith only [hx, show 0 ≤ t^3 by positivity]))).2
  have minus := (abs_le.mp (herr (x-0.44*t^3) (by linarith))).2
  have p := integratedError_supporting_slope c x (x+0.44*t^3)
  have m := integratedError_supporting_slope c x (x-0.44*t^3)
  have ht6pos : 0 < t^6 := by positivity
  rw [← ht3]
  constructor
  · apply lt_of_mul_lt_mul_right (a := t^3) _ (by positivity)
    nlinarith only [m, minus, hleft, center.1, ht6pos]
  · apply lt_of_mul_lt_mul_right (a := t^3) _ (by positivity)
    nlinarith only [p, plus, hright, center.1, ht6pos]

end
end ChenSections.UpperSupportProof
