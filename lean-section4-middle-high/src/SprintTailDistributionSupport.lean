import OrdinaryRosser
import Mathlib.Tactic

namespace UnifiedSievePilot

/-- Extract the gate at the physically tested last prime, with every preceding
ordinary label and the accumulated exterior mark still present. -/
theorem tail_rosser_gate_at_tested_letter (parity : OrdinaryParity) (label : ℕ → ℝ)
    {level preceding : ℝ} {position prime : ℕ} {predecessors suffix : List ℕ}
    (passes : ordinaryRosserPassesFrom parity label level position preceding (predecessors ++ prime :: suffix))
    (tested : parity.tested (position + predecessors.length)) :
    preceding + (predecessors.map label).sum + 3 * label prime < level := by
  induction predecessors generalizing position preceding with
  | nil =>
    have atPrime : (parity.tested position → preceding + 3 * label prime < level) ∧
        ordinaryRosserPassesFrom parity label level (position + 1) (preceding + label prime) suffix := passes
    simpa using atPrime.1 (by simpa using tested)
  | cons head rest ih =>
    have next := passes.2
    have testedNext : parity.tested (position + 1 + rest.length) := by
      convert tested using 1
      simp
      omega
    have gate := ih next testedNext
    simpa only [List.map_cons, List.sum_cons, add_assoc] using gate

private theorem tail_log_prime_product (predecessors : List ℕ)
    (positive : ∀ p ∈ predecessors, 0 < p) :
    0 < (predecessors.map (fun p : ℕ => (p : ℝ))).prod ∧
      Real.log (predecessors.map (fun p : ℕ => (p : ℝ))).prod =
        (predecessors.map (fun p : ℕ => Real.log (p : ℝ))).sum := by
  induction predecessors with
  | nil => simp
  | cons p rest ih =>
    have pPositive : (0 : ℝ) < p := Nat.cast_pos.mpr (positive p (by simp))
    obtain ⟨restPositive, restLog⟩ := ih (fun q member => positive q (List.mem_cons_of_mem _ member))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_pos pPositive restPositive, by rw [Real.log_mul pPositive.ne' restPositive.ne', restLog]⟩

private theorem tail_sum_labels_ge_log_product (label : ℕ → ℝ) (predecessors : List ℕ) {scale : ℝ}
    (labels : ∀ p ∈ predecessors, scale * Real.log (p : ℝ) ≤ label p) :
    scale * (predecessors.map (fun p : ℕ => Real.log (p : ℝ))).sum ≤ (predecessors.map label).sum := by
  induction predecessors with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (labels p (by simp)) (ih (fun q member => labels q (List.mem_cons_of_mem _ member)))

/-- Exact real cutoff for the physical predecessors product of a passing Rosser letter.
With the upper-lane exterior mark, `exterior` is the marked prime. -/
theorem tail_rosser_tested_prefix_product_lt (parity : OrdinaryParity) (label : ℕ → ℝ)
    {level preceding scale exterior : ℝ} {position prime : ℕ} {predecessors suffix : List ℕ}
    (scalePositive : 0 < scale) (exteriorPositive : 0 < exterior)
    (exteriorLabel : scale * Real.log exterior ≤ preceding)
    (positive : ∀ p ∈ predecessors, 0 < p)
    (labels : ∀ p ∈ predecessors, scale * Real.log (p : ℝ) ≤ label p)
    (passes : ordinaryRosserPassesFrom parity label level position preceding (predecessors ++ prime :: suffix))
    (tested : parity.tested (position + predecessors.length)) :
    exterior * (predecessors.map (fun p : ℕ => (p : ℝ))).prod < Real.exp ((level - 3 * label prime) / scale) := by
  obtain ⟨productPositive, logProduct⟩ := tail_log_prime_product predecessors positive
  have gate := tail_rosser_gate_at_tested_letter parity label passes tested
  have sumLabels := tail_sum_labels_ge_log_product label predecessors labels
  have logCutoff : Real.log (exterior * (predecessors.map (fun p : ℕ => (p : ℝ))).prod) <
      (level - 3 * label prime) / scale := by
    rw [Real.log_mul exteriorPositive.ne' productPositive.ne', logProduct, lt_div_iff₀ scalePositive,
      mul_comm _ scale, mul_add]
    linarith only [gate, sumLabels, exteriorLabel]
  simpa only [Real.exp_log (mul_pos exteriorPositive productPositive)] using Real.exp_lt_exp.mpr logCutoff

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_rosser_gate_at_tested_letter
#print axioms UnifiedSievePilot.tail_rosser_tested_prefix_product_lt
