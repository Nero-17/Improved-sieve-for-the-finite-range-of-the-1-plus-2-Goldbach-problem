import SprintTailTerminalHeadPrice
import SprintCentralOrdinarySingletonActualScalar
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real Finset ChenSections ChenSections.SectionFourProgression
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical BigOperators
open private terminal_headMass_le terminal_headCoefficient_nonneg from SprintTailTerminalHeadPrice

noncomputable section

def centralLateAPCorrection (N : ℕ) (bases : Finset ℕ) : ℝ :=
  2 + (4 / 5) * (log (N : ℝ))^2 + (bases.card : ℝ) * log (N : ℝ) / 4

def centralLateAPMainRate (N : ℕ) : ℝ :=
  sqrt (N : ℝ) * ((50 / 193) * (centralSingletonEffective * log (N : ℝ)))

def centralLateAPRate (N : ℕ) (bases : Finset ℕ) : ℝ := centralLateAPMainRate N + centralLateAPCorrection N bases

private def centralLateHeadLogWeight (head : Finset ℕ) : ℕ := ∑ p ∈ head, if p = 3 then 2 else 3

private theorem centralLateHead_class {head : Finset ℕ} (support : head ⊆ ordinaryHeadPrimes) :
    modulus head ≤ 2^centralLateHeadLogWeight head ∧ centralLateHeadLogWeight head ≤ 8 ∧
      (∑ part ∈ head.powerset, centralLateHeadLogWeight part) ≤ 4 * head.powerset.card := by
  have audited : ∀ h ∈ ({3,5,7} : Finset ℕ).powerset,
      modulus h ≤ 2^centralLateHeadLogWeight h ∧ centralLateHeadLogWeight h ≤ 8 ∧
        (∑ part ∈ h.powerset, centralLateHeadLogWeight part) ≤ 4 * h.powerset.card := by decide +kernel
  exact audited head (mem_powerset.mpr (by simpa [ordinaryHeadPrimes] using support))

private theorem centralLateHead_log_le {head : Finset ℕ} (support : head ⊆ ordinaryHeadPrimes) :
    log (modulus head : ℝ) ≤ (centralLateHeadLogWeight head : ℝ) * log 2 := by
  have prime (p : ℕ) (hp : p ∈ head) := (mem_ordinaryHeadPrimes_iff p).mp (support hp)
  have positive : 0 < modulus head := prod_pos (fun p hp => (prime p hp).2.2.pos)
  have bound := log_le_log (Nat.cast_pos.mpr positive)
    (show (modulus head : ℝ) ≤ (2 : ℝ)^centralLateHeadLogWeight head by exact_mod_cast (centralLateHead_class support).1)
  rwa [log_pow] at bound

private theorem centralLateHead_price_sum {N : ℕ} (bases : Finset ℕ) (lower : 108 ≤ log (N : ℝ)) :
    (∑ part ∈ (ordinaryActiveHead N).powerset,
      (sqrt (N : ℝ) * ((50 / 193) * (centralSingletonEffective * log (N : ℝ) - 2.9 +
        (centralLateHeadLogWeight part : ℝ) * log 2)) + centralLateAPCorrection N bases)) ≤
      (((ordinaryActiveHead N).powerset.card : ℝ) * centralLateAPRate N bases) := by
  let head := ordinaryActiveHead N
  let weight := fun part => (centralLateHeadLogWeight part : ℝ)
  let rate := centralSingletonEffective * log (N : ℝ)
  have averageWeight : (∑ part ∈ head.powerset, weight part) ≤ 4 * (head.powerset.card : ℝ) := by
    change (∑ part ∈ head.powerset, (centralLateHeadLogWeight part : ℝ)) ≤ _
    have h : (∑ part ∈ head.powerset, centralLateHeadLogWeight part) ≤ 4 * head.powerset.card :=
      (centralLateHead_class (filter_subset _ _ : head ⊆ ordinaryHeadPrimes)).2.2
    exact_mod_cast h
  have averageLog : (∑ part ∈ head.powerset, weight part) * log (2 : ℝ) ≤ 2.9 * (head.powerset.card : ℝ) := by
    have positive : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
    have logBound : log (2 : ℝ) ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
    calc
      _ ≤ (4 * (head.powerset.card : ℝ)) * log 2 := mul_le_mul_of_nonneg_right averageWeight positive
      _ ≤ (4 * (head.powerset.card : ℝ)) * 0.7 := mul_le_mul_of_nonneg_left logBound (by positivity)
      _ ≤ _ := by linarith only [Nat.cast_nonneg (α := ℝ) head.powerset.card]
  have sumIdentity : (∑ part ∈ head.powerset, (rate - 2.9 + weight part * log (2 : ℝ))) =
      (head.powerset.card : ℝ) * (rate - 2.9) + (∑ part ∈ head.powerset, weight part) * log 2 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_mul]
  have bodyBound : (∑ part ∈ head.powerset, (rate - 2.9 + weight part * log (2 : ℝ))) ≤
      (head.powerset.card : ℝ) * rate := by
    rw [sumIdentity]
    linarith only [averageLog]
  change (∑ part ∈ head.powerset, (sqrt (N : ℝ) * ((50 / 193) * (rate - 2.9 + weight part * log 2)) +
    centralLateAPCorrection N bases)) ≤ _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bodyBound (by norm_num : (0 : ℝ) ≤ 50 / 193))
    (sqrt_nonneg (N : ℝ))) le_rfl).trans_eq ?_
  simp only [centralLateAPRate, centralLateAPMainRate, rate, head]
  ring

set_option maxHeartbeats 1900000 in
/-- The primitive CRT head average costs the full exact manuscript rate.
The supplied body gap already covers the mean of the head logarithms. -/
theorem centralLate_centeredError_le [GeneralizedRiemannHypothesis] {N : ℕ} (bases selected : Finset ℕ)
    (lower : 108 ≤ log (N : ℝ)) (primeBases : ∀ p ∈ bases, p.Prime)
    (separate : Disjoint (ordinaryActiveHead N) selected)
    (supported : ordinaryActiveHead N ∪ selected ⊆ bases)
    (valid : ∀ p ∈ ordinaryActiveHead N ∪ selected, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N)
    (body : log (modulus selected : ℝ) ≤ centralSingletonEffective * log (N : ℝ) - 2.9) :
    ‖sprintTailTerminalCenteredError N bases selected‖ ≤
      (5 / 2 : ℝ) * centralLateAPRate N bases * ∏ p ∈ selected, ((p : ℝ) - 2) := by
  let head := ordinaryActiveHead N
  let tailProduct := ∏ p ∈ selected, ((p : ℝ) - 2)
  let headVolume := ∏ p ∈ head, (1 - ordinaryPrimeDensity p)
  let length := log (N : ℝ)
  let level := centralSingletonEffective * length - 2.9
  let factor := fun part => sqrt (N : ℝ) * ((50 / 193) *
    (level + (centralLateHeadLogWeight part : ℝ) * log 2)) + centralLateAPCorrection N bases
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [lower]
  have levelNN : 0 ≤ level := (log_natCast_nonneg _).trans body
  have levelPole : (3 / 5 : ℝ) ≤ (50 / 193) * level := by
    unfold level centralSingletonEffective length
    linarith only [lower]
  have log2NN : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have log2Upper : log (2 : ℝ) ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
  have priceNonneg (part : Finset ℕ) : 0 ≤ factor part := by
    unfold factor centralLateAPCorrection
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
    have headSize := centralLateHead_log_le partInside
    have split : log (modulus support : ℝ) = log (modulus part : ℝ) + log (modulus selected : ℝ) := by
      unfold support modulus
      rw [prod_union (separate.mono_left (mem_powerset.mp member)), Nat.cast_mul,
        log_mul (Nat.cast_ne_zero.mpr (ne_of_gt (prod_pos fun p hp => (valid p (mem_union_left _ ((mem_powerset.mp member) hp))).1.pos)))
          (Nat.cast_ne_zero.mpr (ne_of_gt (prod_pos fun p hp => (valid p (mem_union_right _ hp)).1.pos)))]
    have size : log (modulus support : ℝ) ≤ level + (centralLateHeadLogWeight part : ℝ) * log 2 := by
      change log (modulus support : ℝ) ≤ centralSingletonEffective * log (N : ℝ) - 2.9 + _
      linarith only [split, headSize, body]
    have selectedWeight : (centralLateHeadLogWeight part : ℝ) ≤ 8 := by exact_mod_cast (centralLateHead_class partInside).2.1
    have absoluteLevel : log (modulus support : ℝ) ≤ (3 / 5) * log (N : ℝ) := by
      have h := mul_le_mul selectedWeight log2Upper log2NN (by norm_num : (0 : ℝ) ≤ 8)
      unfold level centralSingletonEffective length at size
      linarith only [size, h, lower]
    have estimate := ordinary_actual_quadratic_distribution_with_pruning χ bases primeBases
      (show 42.83 ≤ log (N : ℝ) by linarith only [lower]) absoluteLevel
    have bounded : (50 / 193) * log (χ.conductor : ℝ) - (1 / 16 : ℝ) +
        (if χ = 1 then 3 / 5 else 0) ≤ (50 / 193) * (level + (centralLateHeadLogWeight part : ℝ) * log 2) := by
      by_cases principal : χ = 1
      · rw [principal, DirichletCharacter.conductor_one, Nat.cast_one, log_one, ite_eq_left rfl]
        have h : 0 ≤ (centralLateHeadLogWeight part : ℝ) * log 2 := by positivity
        linarith only [levelPole, h]
      · rw [ite_eq_right principal, (mem_filter.mp family).2]
        change (50 / 193) * log (modulus support : ℝ) - (1 / 16 : ℝ) + 0 ≤ _
        linarith only [size]
    have evaluated := estimate.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left bounded
      (sqrt_nonneg (N : ℝ))) le_rfl) le_rfl) le_rfl)
    have convertRate : sqrt (N : ℝ) * ((50 / 193) *
         (level + (centralLateHeadLogWeight part : ℝ) * log 2)) + (2 : ℝ) +
         (4 / 5) * (log (N : ℝ))^2 + (bases.card : ℝ) * log (N : ℝ) / 4 = factor part := by
      unfold factor centralLateAPCorrection
      ring
    by_cases principal : χ = 1
    · simpa only [ite_eq_left principal] using evaluated.trans_eq convertRate
    · simpa only [ite_eq_right principal] using evaluated.trans_eq convertRate
  rw [sprintTailTerminal_centeredError_eq_CRT bases selected separate supported valid]
  have sumBound : (∑ part ∈ head.powerset, headVolume * tailProduct * factor part) ≤
      (5 / 2 : ℝ) * centralLateAPRate N bases * tailProduct := by
    have h := terminal_headMass_le N
    rw [sprintTailTerminal_headVolume_eq] at h
    have rateNN : 0 ≤ centralLateAPRate N bases := by unfold centralLateAPRate centralLateAPMainRate centralLateAPCorrection centralSingletonEffective; positivity
    calc
      _ = headVolume * tailProduct * ∑ part ∈ head.powerset, factor part := by rw [mul_sum]
      _ ≤ headVolume * tailProduct * ((head.powerset.card : ℝ) * centralLateAPRate N bases) :=
        mul_le_mul_of_nonneg_left (centralLateHead_price_sum bases lower) (mul_nonneg headNonnegative tailNonnegative)
      _ = (headVolume * (head.powerset.card : ℝ)) * centralLateAPRate N bases * tailProduct := by ring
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

#print axioms centralLate_centeredError_le

end
end UnifiedSievePilot



