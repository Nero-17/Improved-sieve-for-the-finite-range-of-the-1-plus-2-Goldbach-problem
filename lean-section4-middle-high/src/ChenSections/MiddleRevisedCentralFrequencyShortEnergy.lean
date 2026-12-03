import ChenSections.MiddleRevisedCentralFrequencyColumns
import ChenSections.Section4AllCharacterWindows
import ChenSections.Section4CompanionSpacing
import ChenSections.SharedWindowsApplied

namespace ChenSections.MiddleRevised

open Finset MeasureTheory Real Set LowerSwitchedProofMellin
open Section4Windows Section4Spectrum SquarefreeCharacters
open scoped BigOperators

noncomputable section

private theorem commonFrequency_character_matrix {n : ℕ} [NeZero n] (points : Finset ℕ) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ n, ‖∑ p ∈ points, a p * χ (p : ZMod n)‖ ^ 2) / (n.totient : ℝ) =
      (∑ p ∈ points, ∑ q ∈ points,
        (star (a p) * a q) * familyInner (Finset.univ : Finset (DirichletCharacter ℂ n)) (p : ℤ) (q : ℤ)).re := by
  classical
  have normEq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.sq_norm]
    exact Complex.mul_conj z
  let entry (p q : ℕ) (χ : DirichletCharacter ℂ n) :=
    (star (a p) * a q) * (star (χ (p : ZMod n)) * χ (q : ZMod n))
  have reorder : (∑ χ : DirichletCharacter ℂ n, ∑ p ∈ points, ∑ q ∈ points, entry p q χ) =
      ∑ p ∈ points, ∑ q ∈ points, ∑ χ : DirichletCharacter ℂ n, entry p q χ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have complexEq :
      (∑ χ : DirichletCharacter ℂ n, star (∑ p ∈ points, a p * χ (p : ZMod n)) *
        (∑ q ∈ points, a q * χ (q : ZMod n))) / (n.totient : ℂ) =
        ∑ p ∈ points, ∑ q ∈ points,
          (star (a p) * a q) * familyInner (Finset.univ : Finset (DirichletCharacter ℂ n)) (p : ℤ) (q : ℤ) := by
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul]
    calc
      _ = (∑ χ : DirichletCharacter ℂ n, ∑ p ∈ points, ∑ q ∈ points, entry p q χ) / (n.totient : ℂ) := by
        congr 1
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
          Finset.sum_congr rfl (fun _ _ => by dsimp [entry]; ring)))
      _ = _ := by
        rw [reorder, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro q _
        unfold entry
        rw [← Finset.mul_sum, mul_div_assoc]
        simp only [familyInner, Int.cast_natCast]
  simp_rw [normEq] at complexEq
  apply_fun Complex.re at complexEq
  simpa only [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re] using complexEq

private theorem commonFrequency_character_projector_abs_le {n : ℕ} [NeZero n] (p q : ℕ) :
    ‖familyInner (Finset.univ : Finset (DirichletCharacter ℂ n)) (p : ℤ) (q : ℤ)‖ ≤
      if (n : ℤ) ∣ (q : ℤ) - (p : ℤ) then 1 else 0 := by
  classical
  by_cases coprime : p.Coprime n
  · rw [allCharactersInner (p : ℤ) (q : ℤ) (Nat.isCoprime_iff_coprime.mpr coprime)]
    split_ifs <;> simp
  · have nonunit : ¬ IsUnit (p : ZMod n) := fun unit => coprime ((ZMod.isUnit_iff_coprime _ _).mp unit)
    have vanish (χ : DirichletCharacter ℂ n) : χ ((p : ℤ) : ZMod n) = 0 := by
      rw [Int.cast_natCast, χ.map_nonunit nonunit]
    simp_rw [familyInner, vanish, star_zero, zero_mul, Finset.sum_const_zero, zero_div, norm_zero]
    split_ifs <;> norm_num

private theorem commonFrequency_invSqrt_continuousOn {left right : ℝ} (leftPos : 0 < left) :
    ContinuousOn (fun x : ℝ => (sqrt x)⁻¹) (Icc left right) :=
  Real.continuous_sqrt.continuousOn.inv₀ (fun _ member => (sqrt_pos.mpr (leftPos.trans_le member.1)).ne')

private theorem commonFrequency_integral_invSqrt {left right : ℝ} (leftPos : 0 < left) (ordered : left ≤ right) :
    (∫ x in left..right, (sqrt x)⁻¹) = 2 * (sqrt right - sqrt left) := by
  have integralEq : (∫ x in left..right, (sqrt x)⁻¹) = 2 * sqrt right - 2 * sqrt left := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => 2 * sqrt x)
    · intro x member
      rw [Set.uIcc_of_le ordered] at member
      have xPos : 0 < x := leftPos.trans_le member.1
      convert (Real.hasDerivAt_sqrt xPos.ne').const_mul 2 using 1
      field_simp [(sqrt_pos.mpr xPos).ne']
    · exact (commonFrequency_invSqrt_continuousOn leftPos).intervalIntegrable_of_Icc ordered
  rw [integralEq]
  ring

private theorem commonFrequency_invSqrt_companion {n : ℕ} [NeZero n] (oddModulus : Odd n)
    (points : Finset ℕ) {lower upper : ℝ} (lowerPos : 0 < lower)
    (support : ∀ p ∈ points, Odd p ∧ (p : ℝ) ∈ Icc lower upper) :
    (∑ p ∈ points, ∑ q ∈ points,
      if SharedWindows.onCongruence n p q then (sqrt (p : ℝ))⁻¹ * (sqrt (q : ℝ))⁻¹ else 0) ≤
      (2 * ∑ p ∈ points, (sqrt upper / sqrt (p : ℝ) - 1)) / (n : ℝ) := by
  have nPos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have antitone : AntitoneOn (fun x : ℝ => (sqrt x)⁻¹) (Icc lower upper) := by
    intro x hx y _ ordered
    exact inv_anti₀ (sqrt_pos.mpr (lowerPos.trans_le hx.1)) (sqrt_le_sqrt ordered)
  have comparison := ordered_companion_bound points n (fun x => (sqrt x)⁻¹) oddModulus support
    (commonFrequency_invSqrt_continuousOn lowerPos) antitone (fun _ _ => by positivity)
  have integralEq : (∑ p ∈ points, (sqrt (p : ℝ))⁻¹ * (∫ x in (p : ℝ)..upper, (sqrt x)⁻¹)) =
      2 * ∑ p ∈ points, (sqrt upper / sqrt (p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p member
    have pPos : 0 < (p : ℝ) := lowerPos.trans_le (support p member).2.1
    rw [commonFrequency_integral_invSqrt pPos (support p member).2.2]
    field_simp [(sqrt_pos.mpr pPos).ne']
  apply (le_div_iff₀ nPos).2
  rw [mul_comm]
  exact comparison.trans_eq integralEq

/-- Separate the short-column diagonal from its ordered companions for an odd modulus. -/
theorem commonFrequency_short_companion_mean_square {n : ℕ} [NeZero n] (oddModulus : Odd n)
    (points : Finset ℕ) (a : ℕ → ℂ) {lower upper : ℝ} (lowerPos : 0 < lower)
    (support : ∀ p ∈ points, Odd p ∧ (p : ℝ) ∈ Icc lower upper)
    (weightBound : ∀ p ∈ points, ‖a p‖ ≤ (sqrt (p : ℝ))⁻¹) :
    (∑ χ : DirichletCharacter ℂ n, ‖∑ p ∈ points, a p * χ (p : ZMod n)‖ ^ 2) / (n.totient : ℝ) ≤
      (∑ p ∈ points, ‖a p‖ ^ 2) + (2 * ∑ p ∈ points, (sqrt upper / sqrt (p : ℝ) - 1)) / (n : ℝ) := by
  classical
  let off (p q : ℕ) := if SharedWindows.onCongruence n p q then
    (sqrt (p : ℝ))⁻¹ * (sqrt (q : ℝ))⁻¹ else 0
  let diag (p q : ℕ) := if p = q then ‖a p‖ ^ 2 else 0
  have pointwise (p q : ℕ) (pMem : p ∈ points) (qMem : q ∈ points) :
      ‖(star (a p) * a q) * familyInner (Finset.univ : Finset (DirichletCharacter ℂ n)) (p : ℤ) (q : ℤ)‖ ≤
        diag p q + off p q := by
    rw [norm_mul, norm_mul, norm_star]
    apply (mul_le_mul_of_nonneg_left (commonFrequency_character_projector_abs_le p q) (by positivity)).trans
    by_cases same : p = q
    · subst q
      simp [diag, off, SharedWindows.onCongruence, pow_two]
    · by_cases congruent : (n : ℤ) ∣ (q : ℤ) - (p : ℤ)
      · simpa [diag, off, SharedWindows.onCongruence, same, congruent] using
          (mul_le_mul (weightBound p pMem) (weightBound q qMem) (norm_nonneg _) (by positivity))
      · simp [diag, off, same, SharedWindows.onCongruence, congruent]
  rw [commonFrequency_character_matrix]
  calc
    _ ≤ ∑ p ∈ points, ∑ q ∈ points,
          ‖(star (a p) * a q) * familyInner (Finset.univ : Finset (DirichletCharacter ℂ n)) (p : ℤ) (q : ℤ)‖ := by
      simp only [Complex.re_sum]
      exact Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Complex.re_le_norm _))
    _ ≤ ∑ p ∈ points, ∑ q ∈ points, (diag p q + off p q) :=
      Finset.sum_le_sum (fun p pMem => Finset.sum_le_sum (fun q qMem => pointwise p q pMem qMem))
    _ = (∑ p ∈ points, ‖a p‖ ^ 2) + (∑ p ∈ points, ∑ q ∈ points, off p q) := by
      simp only [Finset.sum_add_distrib, diag]
      congr 1
      exact Finset.sum_congr rfl (fun p member => by simp [member])
    _ ≤ _ := add_le_add le_rfl (commonFrequency_invSqrt_companion oddModulus points lowerPos support)

/-- The finite short-prime window with its physical lower and upper endpoints. -/
def commonFrequencyShortEnergyPrimes (N r : ℕ) : Finset ℕ :=
  (commonFrequencyShortPrimes N r).filter (fun p : ℕ =>
    3 / 32 * log (N : ℝ) - 1 / 80 ≤ log (p : ℝ))

/-- The sharper of the two full-character estimates for the actual short hat `M`. -/
theorem commonFrequency_high_short_mean_square {N n : ℕ} [NeZero n] (lengthLower : 90 ≤ log (N : ℝ))
    (oddModulus : Odd n) (r : ℕ) (frequency : ℝ) :
    let points := commonFrequencyShortEnergyPrimes N r
    let w := (commonFrequencyShortWindow lengthLower).ramp
    let upper := exp ((1 - 2 * (31 / 96)) * log (N : ℝ))
    let mass := ∑ p ∈ points, (w (log (p : ℝ))) ^ 2 / (p : ℝ)
    (∑ χ : DirichletCharacter ℂ n,
      ‖primeColumn (commonFrequencyShortPrimes N r) w frequency χ‖ ^ 2) / (n.totient : ℝ) ≤
        mass + min (mass * upper / (2 * (n : ℝ)))
          ((2 * ∑ p ∈ points, (sqrt upper / sqrt (p : ℝ) - 1)) / (n : ℝ)) := by
  classical
  intro points w upper mass
  let lowerLog := 3 / 32 * log (N : ℝ) - 1 / 80
  let upperLog := (1 - 2 * (31 / 96)) * log (N : ℝ)
  have lowerLogPos : 0 < lowerLog := by dsimp [lowerLog]; linarith
  have logOrder : lowerLog ≤ upperLog := by dsimp [lowerLog, upperLog]; linarith
  have primeSupport (p : ℕ) (member : p ∈ points) : p.Prime ∧ Odd p ∧ lowerLog ≤ log (p : ℝ) ∧
      log (p : ℝ) ≤ upperLog := by
    obtain ⟨shortMem, lowerGate⟩ := Finset.mem_filter.mp member
    obtain ⟨ambientMem, _, upperGate⟩ := Finset.mem_filter.mp shortMem
    have prime := (Finset.mem_filter.mp ambientMem).2
    have gate : 2 < exp lowerLog := by
      have logLower : (1 : ℝ) < lowerLog := by dsimp [lowerLog]; linarith
      exact (show (2 : ℝ) < exp 1 by linarith [Real.exp_one_gt_d9]).trans (exp_lt_exp.mpr logLower)
    have primeLower : exp lowerLog ≤ (p : ℝ) := by
      simpa only [exp_log (Nat.cast_pos.mpr prime.pos)] using exp_le_exp.mpr lowerGate
    have primeNe : p ≠ 2 := by intro equal; subst p; norm_num at primeLower; exact (not_le_of_gt gate) primeLower
    exact ⟨prime, prime.odd_of_ne_two primeNe, lowerGate, upperGate⟩
  have trim (χ : DirichletCharacter ℂ n) : primeColumn (commonFrequencyShortPrimes N r) w frequency χ =
      primeColumn points w frequency χ := by
    unfold primeColumn
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p member outside
    have below : log (p : ℝ) ≤ lowerLog := le_of_lt (lt_of_not_ge (fun above => outside (Finset.mem_filter.mpr ⟨member, above⟩)))
    have rampZero : w (log (p : ℝ)) = 0 := (commonFrequencyShortWindow lengthLower).left_zero below
    simp [rampZero]
  simp_rw [trim]
  rw [add_min]
  apply le_min
  · have coarse := all_prime_window oddModulus points w frequency logOrder primeSupport (show
        (∑ p ∈ points, (w (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ mass from le_rfl)
    apply coarse.trans
    apply add_le_add le_rfl
    have massNonneg : 0 ≤ mass := by dsimp [mass]; positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) massNonneg)
      (by positivity)
  · let a (p : ℕ) : ℂ := (w (log (p : ℝ)) : ℂ) * (p : ℂ) ^ (-critical frequency)
    have support (p : ℕ) (member : p ∈ points) : Odd p ∧ (p : ℝ) ∈ Icc (exp lowerLog) upper := by
      obtain ⟨prime, odd, lowerGate, upperGate⟩ := primeSupport p member
      have pPos : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
      exact ⟨odd, by simpa only [exp_log pPos] using exp_le_exp.mpr lowerGate,
        by simpa only [exp_log pPos] using exp_le_exp.mpr upperGate⟩
    have weightBound (p : ℕ) (member : p ∈ points) : ‖a p‖ ≤ (sqrt (p : ℝ))⁻¹ := by
      have nonneg : 0 ≤ w (log (p : ℝ)) := le_max_left _ _
      have atMostOne : w (log (p : ℝ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      simpa only [a, one_div] using SharedWindows.mellin_weight_norm (primeSupport p member).1.pos
        (critical_re frequency) (by rw [abs_of_nonneg nonneg]; exact atMostOne)
    have massEq : (∑ p ∈ points, ‖a p‖ ^ 2) = mass := by
      exact Finset.sum_congr rfl (fun p member => column_coefficient (primeSupport p member).1 w frequency)
    have sharp := commonFrequency_short_companion_mean_square oddModulus points a (exp_pos lowerLog)
      support weightBound
    rw [massEq] at sharp
    exact sharp

#print axioms commonFrequency_short_companion_mean_square
#print axioms commonFrequency_high_short_mean_square

end

end ChenSections.MiddleRevised
