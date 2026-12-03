import SprintCentralOrdinaryLateAPHeadMean
import SprintCentralOrdinaryEarlyNormalization
import SprintTailTerminalCenterCRT
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real Finset ChenSections ChenSections.SectionFourProgression
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical BigOperators
open private terminal_headMass_le terminal_headCoefficient_nonneg from SprintTailTerminalHeadPrice
open private terminal_modulus_eq_one from SprintTailTerminalCenterCRT

noncomputable section

private theorem earlyHead_log_le {part : Finset ℕ} (included : part ⊆ ordinaryHeadPrimes) :
    log (modulus part : ℝ) ≤ log (105 : ℝ) := by
  have divides := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) included
  change modulus part ∣ modulus ordinaryHeadPrimes at divides
  have head : modulus ordinaryHeadPrimes = 105 := by decide +kernel
  rw [head] at divides
  have pos : 0 < modulus part := prod_pos fun p hp =>
    ((mem_ordinaryHeadPrimes_iff p).mp (included hp)).2.2.pos
  exact log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr (Nat.le_of_dvd (by decide) divides))

private theorem earlyHead_log_insert {part : Finset ℕ} {p : ℕ} (fresh : p ∉ part)
    (positive : 0 < p) (all : ∀ q ∈ part, 0 < q) :
    log (modulus (insert p part) : ℝ) = log (p : ℝ) + log (modulus part : ℝ) := by
  have prodPos : 0 < modulus part := prod_pos all
  unfold modulus
  rw [prod_insert fresh, Nat.cast_mul]
  change log ((p : ℝ) * (modulus part : ℝ)) = log (p : ℝ) + log (modulus part : ℝ)
  exact log_mul (Nat.cast_ne_zero.mpr positive.ne') (Nat.cast_ne_zero.mpr prodPos.ne')

private theorem earlyHead_log_sum_eq (head : Finset ℕ) (all : ∀ p ∈ head, 0 < p) :
    (∑ part ∈ head.powerset, log (modulus part : ℝ)) =
      (head.powerset.card : ℝ) * (log (modulus head : ℝ) / 2) := by
  induction head using Finset.induction_on with
  | empty => simp [modulus]
  | insert p head fresh ih =>
    have pPos := all p (mem_insert_self _ _)
    have others (q : ℕ) (hq : q ∈ head) := all q (mem_insert_of_mem hq)
    rw [sum_powerset_insert fresh, ← sum_add_distrib]
    have terms : (∑ part ∈ head.powerset, (log (modulus part : ℝ) + log (modulus (insert p part) : ℝ))) =
        (head.powerset.card : ℝ) * log (p : ℝ) + 2 * ∑ part ∈ head.powerset, log (modulus part : ℝ) := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      apply sum_congr rfl
      intro part member
      have included := mem_powerset.mp member
      rw [earlyHead_log_insert (fun h => fresh (included h)) pPos (fun q h => others q (included h))]
      ring
    rw [terms, ih others, earlyHead_log_insert fresh pPos others]
    simp only [card_powerset, card_insert_of_notMem fresh, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem earlyHead_log_sum_le {head : Finset ℕ} (included : head ⊆ ordinaryHeadPrimes) :
    (∑ part ∈ head.powerset, log (modulus part : ℝ)) ≤ (head.powerset.card : ℝ) * (log 105 / 2) := by
  rw [earlyHead_log_sum_eq head (fun p hp => ((mem_ordinaryHeadPrimes_iff p).mp (included hp)).2.2.pos)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (earlyHead_log_le included) (by norm_num)) (by positivity)

set_option maxHeartbeats 1900000 in
/-- The primitive CRT head average costs the full exact manuscript rate.
The supplied body gap already covers the mean of the head logarithms. -/
theorem centralEarly_centeredError_le [GeneralizedRiemannHypothesis] {N : ℕ} (bases selected : Finset ℕ)
    (lower : 90 ≤ log (N : ℝ)) (primeBases : ∀ p ∈ bases, p.Prime)
    (separate : Disjoint (ordinaryActiveHead N) selected)
    (supported : ordinaryActiveHead N ∪ selected ⊆ bases)
    (valid : ∀ p ∈ ordinaryActiveHead N ∪ selected, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N)
    {bodyLevel : ℝ} (bodyLower : 1 ≤ bodyLevel)
    (bodyUpper : bodyLevel ≤ ((centralEarlyTestedSlope : ℝ) * log (N : ℝ)))
    (body : log (modulus selected : ℝ) ≤ bodyLevel) :
    ‖sprintTailTerminalCenteredError N bases selected‖ ≤
      (5 / 2 : ℝ) *
        (sqrt (N : ℝ) * (50 / 193 * (bodyLevel + log 105 / 2) - 1 / 16 +
          (if selected = ∅ then 3 / 5 else 0)) + centralLateAPCorrection N bases) *
        ∏ p ∈ selected, ((p : ℝ) - 2) := by
  let head := ordinaryActiveHead N
  let tailProduct := ∏ p ∈ selected, ((p : ℝ) - 2)
  let headVolume := ∏ p ∈ head, (1 - ordinaryPrimeDensity p)
  let pole : ℝ := if selected = ∅ then 3 / 5 else 0
  let rate := sqrt (N : ℝ) * (50 / 193 * (bodyLevel + log 105 / 2) - 1 / 16 + pole) + centralLateAPCorrection N bases
  let factor := fun part => sqrt (N : ℝ) * (50 / 193 * (bodyLevel + log (modulus part : ℝ)) - 1 / 16 + pole) +
    centralLateAPCorrection N bases
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [lower]
  have poleNN : 0 ≤ pole := by unfold pole; split <;> norm_num
  have log105 : log (105 : ℝ) ≤ 5 := by
    have enclosure := (ordinaryRationalLog_sound (input := 105) (scale := 6) (by decide) 10).2
    have rational : (ordinaryRationalLog 105 6 10).2 ≤ (5 : ℚ) := by decide +kernel
    exact enclosure.trans (by exact_mod_cast rational)
  have log105NN : 0 ≤ log (105 : ℝ) := log_nonneg (by norm_num)
  have rateNN : 0 ≤ rate := by
    have positive : 0 ≤ (50 / 193 : ℝ) * (bodyLevel + log 105 / 2) - 1 / 16 + pole := by
      linarith only [bodyLower, log105NN, poleNN]
    unfold rate centralLateAPCorrection
    positivity
  have tailNonnegative : 0 ≤ tailProduct := prod_nonneg fun p hp => by
    have bound : (3 : ℝ) ≤ p := by exact_mod_cast (valid p (mem_union_right _ hp)).2.1
    linarith only [bound]
  have headNonnegative : 0 ≤ headVolume := prod_nonneg fun p hp => by
    have bound : (3 : ℝ) ≤ p := by exact_mod_cast (valid p (mem_union_left _ hp)).2.1
    unfold ordinaryPrimeDensity
    exact sub_nonneg.mpr ((div_le_one (by linarith only [bound])).mpr (by linarith only [bound]))
  have point (part : Finset ℕ) (member : part ∈ head.powerset)
      (χ : DirichletCharacter ℂ (modulus (part ∪ selected)))
      (family : χ ∈ primitiveFamily (modulus (part ∪ selected))) :
      ‖prunedQuadraticColumn N (modulus (part ∪ selected)) bases χ -
        if χ = 1 then (N : ℂ) / 6 else 0‖ ≤ factor part := by
    let support := part ∪ selected
    have inside : support ⊆ head ∪ selected := union_subset_union (mem_powerset.mp member) (by rfl)
    have positive : 0 < modulus support := prod_pos (fun p hp => (valid p (inside hp)).1.pos)
    let _ : NeZero (modulus support) := ⟨positive.ne'⟩
    have partInside : part ⊆ ordinaryHeadPrimes := (mem_powerset.mp member).trans (filter_subset _ _)
    have headSize := earlyHead_log_le partInside
    have split : log (modulus support : ℝ) = log (modulus part : ℝ) + log (modulus selected : ℝ) := by
      unfold support modulus
      rw [prod_union (separate.mono_left (mem_powerset.mp member)), Nat.cast_mul,
        log_mul (Nat.cast_ne_zero.mpr (ne_of_gt (prod_pos fun p hp => (valid p (mem_union_left _ ((mem_powerset.mp member) hp))).1.pos)))
          (Nat.cast_ne_zero.mpr (ne_of_gt (prod_pos fun p hp => (valid p (mem_union_right _ hp)).1.pos)))]
    have size : log (modulus support : ℝ) ≤ bodyLevel + log (modulus part : ℝ) := by
      linarith only [split, body]
    have absoluteLevel : log (modulus support : ℝ) ≤ (3 / 5) * log (N : ℝ) := by
      norm_num [centralEarlyTestedSlope] at bodyUpper
      linarith only [size, headSize, log105, bodyUpper, lower]
    have estimate := ordinary_actual_quadratic_distribution_with_pruning χ bases primeBases
      (show 42.83 ≤ log (N : ℝ) by linarith only [lower]) absoluteLevel
    have primitive : χ.conductor = modulus support := (mem_filter.mp family).2
    have poleBound : (if χ = 1 then (3 / 5 : ℝ) else 0) ≤ pole := by
      by_cases principal : χ = 1
      · have trivialModulus : modulus support = 1 := by
          rw [principal, DirichletCharacter.conductor_one] at primitive
          exact primitive.symm
        have empty : support = ∅ := (terminal_modulus_eq_one (fun p hp => (valid p (inside hp)).1)).mp trivialModulus
        have selectedEmpty : selected = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by
          have inSupport : p ∈ support := mem_union_right _ hp
          simpa [empty] using inSupport)
        simp [principal, pole, selectedEmpty]
      · simpa [principal] using poleNN
    have bounded : (50 / 193) * log (χ.conductor : ℝ) - (1 / 16 : ℝ) +
        (if χ = 1 then 3 / 5 else 0) ≤ (50 / 193) * (bodyLevel + log (modulus part : ℝ)) - 1 / 16 + pole := by
      rw [primitive]
      exact add_le_add (sub_le_sub_right (mul_le_mul_of_nonneg_left size (by norm_num)) _) poleBound
    have evaluated := estimate.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left bounded
      (sqrt_nonneg (N : ℝ))) le_rfl) le_rfl) le_rfl)
    have convertRate : sqrt (N : ℝ) * (50 / 193 * (bodyLevel + log (modulus part : ℝ)) - 1 / 16 + pole) + (2 : ℝ) +
        (4 / 5) * (log (N : ℝ))^2 + (bases.card : ℝ) * log (N : ℝ) / 4 = factor part := by
      unfold factor centralLateAPCorrection
      ring
    by_cases principal : χ = 1
    · simpa only [ite_eq_left principal] using evaluated.trans_eq convertRate
    · simpa only [ite_eq_right principal] using evaluated.trans_eq convertRate
  have sumFactor : (∑ part ∈ head.powerset, factor part) ≤ (head.powerset.card : ℝ) * rate := by
    have logSum := earlyHead_log_sum_le (filter_subset _ _ : head ⊆ ordinaryHeadPrimes)
    change (∑ part ∈ head.powerset, log (modulus part : ℝ)) ≤
      (head.powerset.card : ℝ) * (log 105 / 2) at logSum
    have expand : (∑ part ∈ head.powerset, factor part) =
        (head.powerset.card : ℝ) *
          (sqrt (N : ℝ) * (50 / 193 * bodyLevel - 1 / 16 + pole) + centralLateAPCorrection N bases) +
        (sqrt (N : ℝ) * (50 / 193)) * (∑ part ∈ head.powerset, log (modulus part : ℝ)) := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      apply sum_congr rfl
      intro _ _
      unfold factor
      ring
    rw [expand]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left logSum (by positivity))).trans_eq ?_
    unfold rate
    ring
  rw [sprintTailTerminal_centeredError_eq_CRT bases selected separate supported valid]
  have sumBound : (∑ part ∈ head.powerset, headVolume * tailProduct * factor part) ≤
      (5 / 2 : ℝ) * rate * tailProduct := by
    have h := terminal_headMass_le N
    rw [sprintTailTerminal_headVolume_eq] at h
    calc
      _ = headVolume * tailProduct * ∑ part ∈ head.powerset, factor part := by rw [mul_sum]
      _ ≤ headVolume * tailProduct * ((head.powerset.card : ℝ) * rate) :=
        mul_le_mul_of_nonneg_left sumFactor (mul_nonneg headNonnegative tailNonnegative)
      _ = (headVolume * (head.powerset.card : ℝ)) * rate * tailProduct := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h rateNN) tailNonnegative
  refine ((norm_sum_le _ _).trans (sum_le_sum fun part member => ?_)).trans sumBound
  have subset := mem_powerset.mp member
  have primes (p : ℕ) (hp : p ∈ part ∪ selected) : p.Prime ∧ 3 ≤ p := by
    have data := valid p (union_subset_union subset (by rfl) hp)
    exact ⟨data.1, data.2.1⟩
  have coefficient := terminal_headCoefficient_nonneg subset (fun p hp => (valid p (mem_union_left _ hp)).2.1)
  have term (χ : DirichletCharacter ℂ (modulus (part ∪ selected)))
      (present : χ ∈ primitiveFamily (modulus (part ∪ selected))) :
      ‖star (χ (N : ZMod (modulus (part ∪ selected)))) *
        (prunedQuadraticColumn N (modulus (part ∪ selected)) bases χ - if χ = 1 then (N : ℂ) / 6 else 0)‖ ≤ factor part := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (point part member χ present)
  have total := (norm_sum_le _ _).trans (sum_le_sum term)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg coefficient]
  refine (mul_le_mul_of_nonneg_left total coefficient).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc,
    ordinaryHighHeadExpansion_mass head part selected (separate.mono_left subset) primes]

#print axioms centralEarly_centeredError_le

end
end UnifiedSievePilot



