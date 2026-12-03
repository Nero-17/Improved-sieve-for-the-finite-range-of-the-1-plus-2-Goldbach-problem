import SprintTailTerminalCenterCRT

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.SectionFourProgression
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

private theorem terminal_headMass_le (N : ℕ) :
    ordinaryHeadVolume N * ((ordinaryActiveHead N).powerset.card : ℝ) ≤ 5 / 2 := by
  have head : ordinaryHeadPrimes = ({3, 5, 7} : Finset ℕ) := by decide +kernel
  have checked : ∀ d ∈ ({3, 5, 7} : Finset ℕ).powerset,
      (∏ p ∈ d, (1 - (1 : ℚ) / ((p : ℚ) - 1))) * (d.powerset.card : ℚ) ≤ 5 / 2 := by
    decide +kernel
  have contained : ordinaryActiveHead N ∈ ({3, 5, 7} : Finset ℕ).powerset := by
    rw [← head]
    exact mem_powerset.mpr (filter_subset _ _)
  have scalar := (Rat.cast_le (K := ℝ)).mpr (checked _ contained)
  push_cast at scalar
  rw [sprintTailTerminal_headVolume_eq]
  simpa only [ordinaryPrimeDensity, Rat.cast_ofNat, Rat.cast_div] using scalar

private theorem terminal_headCoefficient_nonneg {head conductor : Finset ℕ} (inside : conductor ⊆ head)
    (large : ∀ p ∈ head, 3 ≤ p) :
    0 ≤ ordinaryHighHeadExpansionCoefficient head conductor := by
  unfold ordinaryHighHeadExpansionCoefficient
  apply mul_nonneg (prod_nonneg ?_) (prod_nonneg ?_)
  · intro p hp
    have pLarge : (3 : ℝ) ≤ p := by exact_mod_cast large p hp
    unfold ordinaryPrimeDensity
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith only [pLarge])).mpr (by linarith only [pLarge]))
  · intro p hp
    have pLarge : (3 : ℝ) ≤ p := by exact_mod_cast large p (inside hp)
    exact div_nonneg zero_le_one (by linarith only [pLarge])

set_option maxHeartbeats 1300000 in
/-- Collapse the exact active head with its primitive multiplicities.
The coefficient (5/2) holds for every possible deleted-head pattern. -/
theorem sprintTailTerminal_centeredError_le_of_columns {N : ℕ} (bases selected : Finset ℕ)
    (separate : Disjoint (ordinaryActiveHead N) selected)
    (supported : ordinaryActiveHead N ∪ selected ⊆ bases)
    (valid : ∀ p ∈ ordinaryActiveHead N ∪ selected, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N)
    {price : ℝ} (nonnegative : 0 ≤ price)
    (each : ∀ conductor ∈ (ordinaryActiveHead N).powerset,
      ∀ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
        ‖prunedQuadraticColumn N (modulus (conductor ∪ selected)) bases χ -
          if χ = 1 then (N : ℂ) / 6 else 0‖ ≤ price) :
    ‖sprintTailTerminalCenteredError N bases selected‖ ≤
      (5 / 2 : ℝ) * price * ∏ p ∈ selected, ((p : ℝ) - 2) := by
  let head := ordinaryActiveHead N
  let tailProduct := ∏ p ∈ selected, ((p : ℝ) - 2)
  let headVolume := ∏ p ∈ head, (1 - ordinaryPrimeDensity p)
  have tailNonnegative : 0 ≤ tailProduct := prod_nonneg fun p hp => by
    have bound : (3 : ℝ) ≤ p := by exact_mod_cast (valid p (mem_union_right _ hp)).2.1
    linarith only [bound]
  rw [sprintTailTerminal_centeredError_eq_CRT bases selected separate supported valid]
  calc
    _ ≤ ∑ conductor ∈ head.powerset, headVolume * tailProduct * price := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun conductor member => ?_)
      have subset := mem_powerset.mp member
      have primes (p : ℕ) (hp : p ∈ conductor ∪ selected) : p.Prime ∧ 3 ≤ p :=
        let data := valid p (union_subset_union subset (by rfl) hp); ⟨data.1,data.2.1⟩
      have coefficient := terminal_headCoefficient_nonneg subset (fun p hp => (valid p (mem_union_left _ hp)).2.1)
      have point (χ : DirichletCharacter ℂ (modulus (conductor ∪ selected)))
          (present : χ ∈ primitiveFamily (modulus (conductor ∪ selected))) :
          ‖star (χ (N : ZMod (modulus (conductor ∪ selected)))) *
            (prunedQuadraticColumn N (modulus (conductor ∪ selected)) bases χ -
              if χ = 1 then (N : ℂ) / 6 else 0)‖ ≤ price := by
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (each conductor member χ present)
      have total := (norm_sum_le _ _).trans (sum_le_sum point)
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg coefficient]
      refine (mul_le_mul_of_nonneg_left total coefficient).trans_eq ?_
      rw [sum_const, nsmul_eq_mul, ← mul_assoc,
        ordinaryHighHeadExpansion_mass head conductor selected (separate.mono_left subset) primes]
    _ = (headVolume * (head.powerset.card : ℝ)) * price * tailProduct := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have h := terminal_headMass_le N
      rw [sprintTailTerminal_headVolume_eq] at h
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h nonnegative) tailNonnegative

def sprintTailTerminalCharacterPrice (N : ℕ) (bases : Finset ℕ) (logBound : ℝ) : ℝ :=
  sqrt (N : ℝ) * ((50 / 193) * logBound + 3 / 5) + 2 +
    (4 / 5) * (log (N : ℝ))^2 + (bases.card : ℝ) * log (N : ℝ) / 4

theorem sprintTailTerminal_centeredError_le_GRH [GeneralizedRiemannHypothesis] {N : ℕ} (bases selected : Finset ℕ)
    (lengthLower : 90 ≤ log (N : ℝ)) (primeBases : ∀ p ∈ bases, p.Prime)
    (separate : Disjoint (ordinaryActiveHead N) selected)
    (supported : ordinaryActiveHead N ∪ selected ⊆ bases)
    (valid : ∀ p ∈ ordinaryActiveHead N ∪ selected, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N)
    {logBound : ℝ} (level : log (modulus (ordinaryActiveHead N ∪ selected) : ℝ) ≤ logBound)
    (levelLarge : logBound ≤ (3 / 5) * log (N : ℝ)) :
    ‖sprintTailTerminalCenteredError N bases selected‖ ≤
      (5 / 2 : ℝ) * sprintTailTerminalCharacterPrice N bases logBound * ∏ p ∈ selected, ((p : ℝ) - 2) := by
  have logNonnegative : 0 ≤ logBound := (log_natCast_nonneg _).trans level
  have lengthNonnegative : 0 ≤ log (N : ℝ) := by linarith only [lengthLower]
  apply sprintTailTerminal_centeredError_le_of_columns bases selected separate supported valid
    (by unfold sprintTailTerminalCharacterPrice; positivity)
  intro conductor member χ family
  let support := conductor ∪ selected
  have contained : support ⊆ ordinaryActiveHead N ∪ selected := union_subset_union (mem_powerset.mp member) (by rfl)
  have prime (p : ℕ) (inside : p ∈ support) := (valid p (contained inside)).1
  have positive : 0 < modulus support := prod_pos fun p hp => (prime p hp).pos
  let _ : NeZero (modulus support) := ⟨positive.ne'⟩
  have fullPositive : 0 < modulus (ordinaryActiveHead N ∪ selected) :=
    prod_pos fun p hp => (valid p hp).1.pos
  have divides : modulus support ∣ modulus (ordinaryActiveHead N ∪ selected) :=
    prod_dvd_prod_of_subset _ _ _ contained
  have order : modulus support ≤ modulus (ordinaryActiveHead N ∪ selected) := Nat.le_of_dvd fullPositive divides
  have size := (log_le_log (Nat.cast_pos.mpr positive) (Nat.cast_le.mpr order)).trans level
  have estimate := ordinary_actual_quadratic_distribution_with_pruning χ bases primeBases
    (show 42.83 ≤ log (N : ℝ) by linarith only [lengthLower]) (size.trans levelLarge)
  have primitive : χ.conductor = modulus support := (mem_filter.mp family).2
  have pole : (if χ = 1 then (3 / 5 : ℝ) else 0) ≤ 3 / 5 := by split <;> norm_num
  rw [primitive] at estimate
  unfold sprintTailTerminalCharacterPrice
  have scaled := mul_le_mul_of_nonneg_left
    (show (50 / 193) * log (modulus support : ℝ) - 1 / 16 +
        (if χ = 1 then (3 / 5 : ℝ) else 0) ≤ (50 / 193) * logBound + 3 / 5 by
      linarith only [size, pole]) (sqrt_nonneg (N : ℝ))
  have evaluated := estimate.trans (add_le_add (add_le_add (add_le_add scaled le_rfl) le_rfl) le_rfl)
  by_cases principal : χ = 1
  · simpa only [ite_eq_left principal] using evaluated
  · simpa only [ite_eq_right principal] using evaluated

#print axioms sprintTailTerminal_centeredError_le_of_columns
#print axioms sprintTailTerminal_centeredError_le_GRH

end

end UnifiedSievePilot
