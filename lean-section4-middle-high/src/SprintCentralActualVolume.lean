import OrdinaryRosser

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def centralVolumePrimesBefore (endpoint : ℝ) : Finset ℕ :=
  (range (⌈endpoint⌉₊ + 1)).filter
    (fun p : ℕ => 2 < p ∧ p.Prime ∧ (p : ℝ) < endpoint)

private theorem centralVolumePrimesBefore_subset {left right : ℝ} (ordered : left ≤ right) :
    centralVolumePrimesBefore left ⊆ centralVolumePrimesBefore right := by
  intro prime member
  obtain ⟨_, odd, primeNat, location⟩ := mem_filter.mp member
  have below := location.trans_le ordered
  exact mem_filter.mpr
    ⟨mem_range.mpr ((Nat.lt_ceil.mpr below).trans (Nat.lt_succ_self _)), odd, primeNat, below⟩

private theorem centralVolume_factor_bounds {p : ℕ} (odd : 2 < p) :
    0 < (1 : ℝ) - 1 / ((p : ℝ) - 1) ∧ (1 : ℝ) - 1 / ((p : ℝ) - 1) ≤ 1 := by
  have above : (2 : ℝ) < p := by exact_mod_cast odd
  have denominator : 0 < (p : ℝ) - 1 := by linarith only [above]
  exact ⟨sub_pos.mpr ((div_lt_one denominator).mpr (by linarith only [above])),
    sub_le_self _ (div_nonneg zero_le_one denominator.le)⟩

theorem centralOrdinaryVolume_antitone : Antitone ordinaryPrimeVolumeBefore := by
  intro left right ordered
  change (∏ p ∈ centralVolumePrimesBefore right, ((1 : ℝ) - 1 / ((p : ℝ) - 1))) ≤
    ∏ p ∈ centralVolumePrimesBefore left, ((1 : ℝ) - 1 / ((p : ℝ) - 1))
  exact prod_le_prod_of_subset_of_le_one₀ (centralVolumePrimesBefore_subset ordered)
    (fun _ member => (centralVolume_factor_bounds (mem_filter.mp member).2.1).1.le)
    (fun _ member _ => (centralVolume_factor_bounds (mem_filter.mp member).2.1).2)

/-- A directed finite grid can certify the normalized sieve volume using
the actual product at the right and the logarithm at the left. -/
theorem centralOrdinaryVolume_of_cell {left right point threshold : ℝ} (positiveLeft : 1 ≤ left)
    (inside : point ∈ Set.Icc left right)
    (anchor : threshold ≤ ordinaryPrimeVolumeBefore right * log left) :
    threshold ≤ ordinaryPrimeVolumeBefore point * log point := by
  exact anchor.trans (mul_le_mul (centralOrdinaryVolume_antitone inside.2)
    (log_le_log (zero_lt_one.trans_le positiveLeft) inside.1)
    (log_nonneg positiveLeft) (ordinaryPrimeVolumeBefore_pos _).le)

private theorem centralVolume_factor_ge_exp {p : ℕ} (odd : 2 < p) :
    exp (-(1 / ((p : ℝ) - 2))) ≤ (1 : ℝ) - 1 / ((p : ℝ) - 1) := by
  have above : (2 : ℝ) < p := by exact_mod_cast odd
  have factorPositive := (centralVolume_factor_bounds odd).1
  have logarithm := log_le_sub_one_of_pos (inv_pos.mpr factorPositive)
  rw [log_inv] at logarithm
  have excess : ((1 : ℝ) - 1 / ((p : ℝ) - 1))⁻¹ - 1 = 1 / ((p : ℝ) - 2) := by
    have fraction : (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [above]]
      <;> ring
    rw [fraction, inv_div]
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith only [above]]
    <;> ring
  rw [excess] at logarithm
  rw [← exp_log factorPositive]
  exact exp_le_exp.mpr (by linarith only [logarithm])

/-- Transfer a certified lower product at an anchor to a wider cutoff.
The exact suffix is the odd-prime set difference, with prime cost
`1/(p-2)` dominating the logarithmic loss of each survival factor. -/
theorem centralOrdinaryVolume_of_suffix {left right error : ℝ} (leftLarge : 1 < left)
    (ordered : left ≤ right)
    (suffix : (∑ p ∈ centralVolumePrimesBefore right \ centralVolumePrimesBefore left,
        1 / ((p : ℝ) - 2)) ≤ log (log right) - log (log left) + error) :
    exp (-error) * (ordinaryPrimeVolumeBefore left * log left) ≤
      ordinaryPrimeVolumeBefore right * log right := by
  let factors := centralVolumePrimesBefore right \ centralVolumePrimesBefore left
  let survival (p : ℕ) := (1 : ℝ) - 1 / ((p : ℝ) - 1)
  have product : (∏ p ∈ factors, survival p) * ordinaryPrimeVolumeBefore left =
      ordinaryPrimeVolumeBefore right :=
    prod_sdiff (centralVolumePrimesBefore_subset ordered)
  have exponential : exp (-(∑ p ∈ factors, 1 / ((p : ℝ) - 2))) ≤
      ∏ p ∈ factors, survival p := by
    rw [← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun _ member =>
      centralVolume_factor_ge_exp (mem_filter.mp (mem_sdiff.mp member).1).2.1)
  have logLeft := log_pos leftLarge
  have logRight := log_pos (leftLarge.trans_le ordered)
  have lower : exp (-error) * (log left / log right) ≤ ∏ p ∈ factors, survival p := by
    have analytic := (exp_le_exp.mpr (neg_le_neg suffix)).trans exponential
    have exactExp : exp (-(log (log right) - log (log left) + error)) =
        exp (-error) * (log left / log right) := by
      rw [show -(log (log right) - log (log left) + error) =
          -error + (log (log left) - log (log right)) by ring,
        exp_add, exp_sub, exp_log logLeft, exp_log logRight]
    rwa [exactExp] at analytic
  have multiplied := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right lower (ordinaryPrimeVolumeBefore_pos left).le) logRight.le
  rw [product] at multiplied
  have cancel : (exp (-error) * (log left / log right) * ordinaryPrimeVolumeBefore left) * log right =
      exp (-error) * (ordinaryPrimeVolumeBefore left * log left) := by
    field_simp [logRight.ne']
    <;> ring
  rwa [cancel] at multiplied

/-- The exact normalized volume threshold needed by the central Rosser cutoff. -/
theorem central_cutoff_of_actual_volume {length : ℝ} (lengthPositive : 0 < length)
    (volume : (0.73828125 : ℝ) ≤
      ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) * ((3 / 32) * length)) :
    25.2 / length ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) / (5 / 16) := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 16)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0 : ℝ) < 3 / 32) lengthPositive)
  have coefficient : (25.2 / length * (5 / 16)) * ((3 / 32) * length) = (0.73828125 : ℝ) := by
    field_simp [lengthPositive.ne']
    norm_num
  rwa [coefficient]

#print axioms centralOrdinaryVolume_of_cell
#print axioms centralOrdinaryVolume_of_suffix
#print axioms central_cutoff_of_actual_volume

end

end UnifiedSievePilot
