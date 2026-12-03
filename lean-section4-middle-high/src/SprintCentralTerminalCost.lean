import SprintCentralTerminalPrimeSquare
import SprintCentralTerminalColumns
import SprintTailBaseRestoration
import PilotBudgetAssembly

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical

noncomputable section

open private sprintTailBase_squareMass from SprintTailBaseRestoration
open private terminalSurvival terminalSurvival_pos from OrdinaryTerminalArithmetic

set_option maxRecDepth 14000 in
private theorem centralTerminal_cutoff_large {length : ℝ} (lower : 90 ≤ length) :
    (4500 : ℝ) ≤ exp ((3 / 32) * length) := by
  have checked : (4500 : ℚ) ≤ (ordinaryRationalExp (135 / 16) 32 24).1 := by decide +kernel
  have certified := (Rat.cast_le (K := ℝ)).mpr checked
  have sound := (ordinaryRationalExp_sound (argument := 135 / 16) (scale := 32) (terms := 24)
    (by norm_num) (by norm_num) (by decide) (by decide)).1
  have anchor : (4500 : ℝ) ≤ exp (135 / 16) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using certified.trans sound
  exact anchor.trans (exp_le_exp.mpr (by linarith only [lower]))

private theorem centralTerminal_decay {length : ℝ} (lower : 90 ≤ length) :
    length ^ 2 / exp ((5 / 32) * length) ≤ 0.009 := by
  have nonnegative : 0 ≤ length / 90 := by linarith only [lower]
  have tangent : length / 90 ≤ exp (length / 90 - 1) :=
    by linarith only [add_one_le_exp (length / 90 - 1)]
  have square := pow_le_pow_left₀ nonnegative tangent 2
  rw [div_pow, ← exp_nat_mul] at square
  have ratio : length ^ 2 / (90 : ℝ)^2 ≤ exp ((5 / 32) * length) / exp ((5 / 32) * 90) := by
    rw [← exp_sub, ← mul_sub]
    exact square.trans (exp_le_exp.mpr (by norm_num; linarith only [lower]))
  have anchor : (900000 : ℝ) ≤ exp ((5 / 32) * 90) := by
    have base : (2.7 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
    calc
      _ ≤ (2.7 : ℝ)^14 := by norm_num
      _ ≤ (exp 1)^14 := pow_le_pow_left₀ (by norm_num) base 14
      _ = exp 14 := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have crossed := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 90 ^ 2) (exp_pos _)).mp ratio
  apply (div_le_iff₀ (exp_pos _)).mpr
  nlinarith only [crossed, mul_le_mul_of_nonneg_right anchor (sq_nonneg length)]

set_option maxHeartbeats 1800000 in
/-- The actual terminal cost, including repeated prime squares, Mangoldt
restoration and the physical set of removed bases. -/
theorem sprintCentralTerminalCost_le_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) :
    ordinaryTerminalCost N ordinaryPilotPruningBases ≤
      (0.306 * exp (-(3 / 32) * log (N : ℝ))) * sieveScale N := by
  let length := log (N : ℝ)
  let cutoff := exp ((3 / 32) * length)
  let radius := exp (length / 4)
  let near := (actualSquareIndices N).filter (fun q : ℕ => (q : ℝ) ≤ radius)
  let far := (actualSquareIndices N).filter (fun q : ℕ => ¬ (q : ℝ) ≤ radius)
  let charge := centralOrdinaryComplementSquare length
  let headCost := ((N : ℝ) / 6) * terminalSquareHeadVolume N
  let remainderScale := exp (3 * length / 4)
  have lengthPositive : 0 < length := by linarith only [lower]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num [length] at lengthPositive)
  have realPositive : (0 : ℝ) < N := Nat.cast_pos.mpr positive
  have scalePositive := sieveScale_pos positive
  have cutoffLarge : 4500 ≤ cutoff := centralTerminal_cutoff_large lower
  have cutoffPositive : 0 < cutoff := exp_pos _
  have radiusPositive : 0 < radius := exp_pos _
  have radiusOrder : cutoff ≤ radius := exp_le_exp.mpr (by linarith only [lengthPositive])
  have headBelow : (11 : ℝ) ≤ cutoff := (by norm_num : (11 : ℝ) ≤ 4500).trans cutoffLarge
  have radiusLarge : 1000 ≤ radius := (by norm_num : (1000 : ℝ) ≤ 4500).trans (cutoffLarge.trans radiusOrder)
  have normalization := sprintCentralTerminal_volume lower headBelow
  change (21 / 16) * ((N : ℝ) / length) ≤ sieveScale N ∧
    headCost ≤ (length / 28) * sieveScale N at normalization
  have headNonnegative : 0 ≤ headCost := by
    unfold headCost terminalSquareHeadVolume
    apply mul_nonneg (by positivity)
    exact prod_nonneg (fun _ member => (terminalSurvival_pos (mem_filter.mp (mem_filter.mp member).1).2.2.1).le)
  have nearPrime (q : ℕ) (member : q ∈ near) : q.Prime :=
    (mem_filter.mp (mem_filter.mp member).1).2.1
  have nearWindow (q : ℕ) (member : q ∈ near) : cutoff < (q : ℝ) ∧ (q : ℝ) ≤ radius :=
    ⟨(mem_filter.mp (mem_filter.mp member).1).2.2, (mem_filter.mp member).2⟩
  have nearMass := sprintCentralTerminal_primeSquare_le cutoffLarge radiusOrder near nearPrime nearWindow
  have nearCount : (near.card : ℝ) ≤ 2 * radius := by
    have contained : near ⊆ range (⌊radius⌋₊ + 1) := by
      intro q member
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff radiusPositive.le).mpr (nearWindow q member).2))
    have count : near.card ≤ ⌊radius⌋₊ + 1 := by simpa only [card_range] using card_le_card contained
    have realCount : (near.card : ℝ) ≤ (⌊radius⌋₊ : ℝ) + 1 := by exact_mod_cast count
    linarith only [realCount, Nat.floor_le radiusPositive.le, radiusLarge]
  have rootExp : sqrt (N : ℝ) = exp (length / 2) := by
    dsimp [length]
    rw [← log_sqrt realPositive.le, exp_log (sqrt_pos.mpr realPositive)]
  have rootProduct : sqrt (N : ℝ) * radius = remainderScale := by
    rw [rootExp]
    unfold radius remainderScale
    rw [← exp_add]
    congr 1
    ring
  have rawQuotient : (N : ℝ) / radius = remainderScale := by
    rw [← exp_log realPositive]
    unfold radius remainderScale
    rw [← exp_sub]
    congr 1
    ring
  have nearPrincipal :
      headCost * (1.25 / (cutoff * log cutoff)) / 2 ≤ (5 / 21) * (sieveScale N / cutoff) := by
    have logCutoff : log cutoff = (3 / 32) * length := log_exp _
    have multiplied := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right normalization.2 (show 0 ≤ 1.25 / (cutoff * log cutoff) by
        rw [logCutoff]; positivity)) (by norm_num : (0 : ℝ) ≤ 2)
    exact multiplied.trans_eq (by
      rw [logCutoff]
      field_simp [lengthPositive.ne', cutoffPositive.ne']
      <;> ring)
  have nearBound : (∑ q ∈ near, charge q * actualSquareProgression N q) ≤
      (5 / 21) * (sieveScale N / cutoff) + 2.64 * length * remainderScale := by
    have half (q : ℕ) (member : q ∈ near) : charge q = 1 / 2 := by
      unfold charge centralOrdinaryComplementSquare
      exact if_pos ((nearWindow q member).2.trans
        (exp_le_exp.mpr (by linarith only [lengthPositive])))
    have physical : (∑ q ∈ near, charge q * actualSquareProgression N q) =
        (∑ q ∈ near, actualSquareProgression N q) / 2 := by
      rw [sum_div]
      exact sum_congr rfl (fun q member => by rw [half q member]; ring)
    have columns := sum_le_sum (s := near) (fun q member =>
      sprintCentralTerminal_squareColumn_le lower (nearPrime q member)
        (by exact_mod_cast headBelow.trans_lt (nearWindow q member).1) headBelow (nearWindow q member).2)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at columns
    change (∑ q ∈ near, actualSquareProgression N q) ≤
      headCost * (∑ q ∈ near, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) +
      (near.card : ℝ) * ((2.64 * length) * sqrt (N : ℝ)) at columns
    have main := mul_le_mul_of_nonneg_left nearMass headNonnegative
    have residue := mul_le_mul_of_nonneg_right nearCount (show 0 ≤ (2.64 * length) * sqrt (N : ℝ) by positivity)
    rw [physical]
    calc
      _ ≤ (headCost * (1.25 / (cutoff * log cutoff)) +
          2 * radius * ((2.64 * length) * sqrt (N : ℝ))) / 2 :=
        div_le_div_of_nonneg_right (columns.trans (add_le_add main residue)) (by norm_num)
      _ = headCost * (1.25 / (cutoff * log cutoff)) / 2 +
          2.64 * length * (sqrt (N : ℝ) * radius) := by ring
      _ ≤ _ := by rw [rootProduct]; exact add_le_add nearPrincipal le_rfl
  have sqrtNat_le : (N.sqrt : ℝ) ≤ sqrt (N : ℝ) := by
    apply le_sqrt_of_sq_le
    rw [pow_two]
    exact_mod_cast (Nat.le_sqrt.mp (le_refl N.sqrt))
  have one_le_root : 1 ≤ sqrt (N : ℝ) := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt (Nat.one_le_cast.mpr positive)
  have farCount : (far.card : ℝ) ≤ 2 * sqrt (N : ℝ) := by
    have contained : far ⊆ range (N.sqrt + 1) := by
      intro q member
      exact (mem_filter.mp (mem_filter.mp member).1).1
    have count : far.card ≤ N.sqrt + 1 := by simpa only [card_range] using card_le_card contained
    have realCount : (far.card : ℝ) ≤ (N.sqrt : ℝ) + 1 := by exact_mod_cast count
    linarith only [realCount, sqrtNat_le, one_le_root]
  have farPrime (q : ℕ) (member : q ∈ far) : q.Prime :=
    (mem_filter.mp (mem_filter.mp member).1).2.1
  have farMass := sprintTailBase_squareMass ((by norm_num : (840 : ℝ) ≤ 1000).trans radiusLarge)
    far farPrime (fun q member => lt_of_not_ge ((mem_filter.mp member).2))
  have farBound : (∑ q ∈ far, charge q * actualSquareProgression N q) ≤
      (length / 4) * (48 * (remainderScale / 210 + 2 * sqrt (N : ℝ))) := by
    calc
      _ ≤ ∑ q ∈ far, (length / 4) * (48 * (((N : ℝ) / 210) * (1 / (q : ℝ)^2) + 1)) := by
        apply sum_le_sum
        intro q member
        have weight : charge q ≤ 1 := by unfold charge centralOrdinaryComplementSquare; split <;> norm_num
        exact (mul_le_of_le_one_left (actualSquareProgression_nonneg N q) weight).trans
          ((actualSquareProgression_le_wheel (N := N) (q := q) ((by norm_num : (7 : ℝ) ≤ 11).trans headBelow)
            (farPrime q member).pos lengthPositive.le).trans_eq (by ring))
      _ = (length / 4) * (48 * (((N : ℝ) / 210) * (∑ q ∈ far, 1 / (q : ℝ)^2) + (far.card : ℝ))) := by
        rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]
        simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have main := mul_le_mul_of_nonneg_left farMass (show 0 ≤ (N : ℝ) / 210 by positivity)
        rw [show ((N : ℝ) / 210) * (1 / radius) = ((N : ℝ) / radius) / 210 by ring, rawQuotient] at main
        exact add_le_add main farCount
  have restored : ((N.sqrt : ℝ) + 1) * (length / 4) +
      6 * ((ordinaryPilotPruningBases.card : ℝ) * (length / 4)) ≤
      (length / 4) * (134 * sqrt (N : ℝ)) := by
    rw [ordinaryPilotPruningBases_card]
    push_cast
    have count : (N.sqrt : ℝ) + 1 + 6 * 22 ≤ 134 * sqrt (N : ℝ) := by
      linarith only [sqrtNat_le, one_le_root]
    calc
      _ = ((N.sqrt : ℝ) + 1 + 6 * 22) * (length / 4) := by ring
      _ ≤ (134 * sqrt (N : ℝ)) * (length / 4) :=
        mul_le_mul_of_nonneg_right count (by positivity)
      _ = _ := by ring
  have rootPaid : 1000 * sqrt (N : ℝ) ≤ remainderScale := by
    rw [← rootProduct, mul_comm 1000]
    exact mul_le_mul_of_nonneg_left radiusLarge (sqrt_nonneg _)
  have combined : ordinaryTerminalCost N ordinaryPilotPruningBases ≤
      (5 / 21) * (sieveScale N / cutoff) + 4 * length * remainderScale := by
    unfold ordinaryTerminalCost
    rw [actualOrdinarySquareDeduction_eq_progressions,
      ← sum_filter_add_sum_filter_not (actualSquareIndices N) (fun q : ℕ => (q : ℝ) ≤ radius)]
    change (((N.sqrt : ℝ) + 1) * (length / 4) +
      6 * ((ordinaryPilotPruningBases.card : ℝ) * (length / 4))) +
      ((∑ q ∈ near, charge q * actualSquareProgression N q) +
        ∑ q ∈ far, charge q * actualSquareProgression N q) ≤ _
    have paid := mul_le_mul_of_nonneg_left rootPaid lengthPositive.le
    nlinarith only [restored, nearBound, farBound, paid, mul_nonneg lengthPositive.le (exp_pos (3 * length / 4)).le]
  have residual : 4 * length * remainderScale ≤ (0.03 / cutoff) * sieveScale N := by
    have decay := centralTerminal_decay lower
    have scalar : 4 * (length ^ 2 / exp ((5 / 32) * length)) ≤ (0.03 : ℝ) * (21 / 16) := by linarith only [decay]
    have ratio : remainderScale = ((N : ℝ) / cutoff) / exp ((5 / 32) * length) := by
      rw [← exp_log realPositive]
      unfold remainderScale cutoff
      rw [← exp_sub, ← exp_sub]
      congr 1
      ring
    calc
      _ = (4 * (length ^ 2 / exp ((5 / 32) * length))) * ((N : ℝ) / cutoff) / length := by
        rw [ratio]
        field_simp [lengthPositive.ne']
        <;> ring
      _ ≤ (0.03 * (21 / 16)) * ((N : ℝ) / cutoff) / length :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right scalar (by positivity)) lengthPositive.le
      _ = (0.03 / cutoff) * ((21 / 16) * ((N : ℝ) / length)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left normalization.1 (by positivity)
  have price : (5 / 21) * (sieveScale N / cutoff) + (0.03 / cutoff) * sieveScale N ≤
      (0.306 * exp (-(3 / 32) * length)) * sieveScale N := by
    rw [show -(3 / 32 : ℝ) * length = -((3 / 32) * length) by ring, exp_neg]
    change _ ≤ 0.306 * cutoff⁻¹ * sieveScale N
    calc
      _ = (5 / 21 + 0.03) * (sieveScale N / cutoff) := by ring
      _ ≤ 0.306 * (sieveScale N / cutoff) :=
        mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg scalePositive.le cutoffPositive.le)
      _ = _ := by ring
  exact combined.trans ((add_le_add_right residual _).trans price)

#print axioms sprintCentralTerminalCost_le_GRH

end

end UnifiedSievePilot
