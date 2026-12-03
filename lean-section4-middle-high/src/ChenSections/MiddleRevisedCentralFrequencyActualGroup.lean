import ChenSections.MiddleRevisedCentralFrequencyHighSupport
import ChenSections.MiddleRevisedCentralFrequencyBetaActual
import ChenSections.MiddleRevisedCentralFrequencyConductorCap

namespace ChenSections.MiddleRevised

open Finset Real Section4Windows SquarefreeCharacters PrimitiveCharacters
open scoped Classical

noncomputable section

def commonFrequencyHighK (length : ℝ) : ℝ := 1.252 * upperSwitchSelbergLevel length ^ (1 / 100 : ℝ)

def commonFrequencyHighShortTop (length : ℝ) : ℝ := exp ((1 - 2 * (31 / 96)) * length)

/-- The actual primitive family over the fixed high group, with the same three physical Mellin columns. -/
def commonFrequencyActualHighGroupValue {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (head r j v : ℕ) (frequency : ℝ) : ℝ :=
  if positive : 0 < head * j * v then
    letI : NeZero (head * j * v) := ⟨positive.ne'⟩
    commonFrequencyHighGroupValue lengthLower (head * j * v) r
      (commonFrequencyHighUSet N (log (N : ℝ)) head r j v) primitiveFamily upperSwitchSelbergWeight frequency
  else 0

private theorem commonFrequency_odd_of_coprime_head {n : ℕ} (coprime : n.Coprime 210) : Odd n := by
  rcases Nat.even_or_odd n with even | odd
  · obtain ⟨k, equal⟩ := even
    have divides : 2 ∣ n := ⟨k, by omega⟩
    have gcd := Nat.dvd_gcd divides (by decide : (2 : ℕ) ∣ 210)
    rw [coprime.gcd_eq_one] at gcd
    norm_num at gcd
  · exact odd

/-- The fixed-group large sieve uses the true Selberg coefficient and frozen short companion cap. -/
theorem commonFrequency_actual_high_group_full_le [GeneralizedRiemannHypothesis]
    {N head r j v : ℕ} {freeze shortMass longMass lastCap : ℝ}
    (tail : 280 ≤ log (N : ℝ))
    (lengthLower : 90 ≤ log (N : ℝ))
    (freezeLower : 90 ≤ freeze) (anchor : freeze ≤ log (N : ℝ)) (headDvd : head ∣ 105)
    (rMem : r ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel (log (N : ℝ))))
    (jMem : j ∈ commonFrequencyHighColumns N (log (N : ℝ)))
    (vMem : v ∈ commonFrequencyHighVSet N (log (N : ℝ)) head r j)
    (shortMassPos : 0 < shortMass) (lastCapNonneg : 0 ≤ lastCap) (frequency : ℝ)
    (shortDiagonal : (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ shortMass)
    (longDiagonal : (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ longMass)
    (lastColumn : ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ 105 * upperSwitchSelbergLevel (log (N : ℝ)) ^ 2 →
      ∀ χ : DirichletCharacter ℂ q, 1 < χ.conductor →
        ‖primeColumn ((Finset.range N).filter Nat.Prime)
          (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
          frequency χ‖ ≤ lastCap) :
    let length := log (N : ℝ)
    let R := upperSwitchSelbergLevel length
    let U := commonFrequencyGroupWidth R r j
    let beta := commonFrequencyShortBeta freeze shortMass
    commonFrequencyActualHighGroupValue lengthLower head r j v frequency ≤
      lastCap * sqrt (shortMass * (∑ u ∈ commonFrequencyHighUSet N length head r j v,
        commonFrequencySelbergC u * (1 + commonFrequencyHighShortTop length * beta /
          (2 * ((head : ℝ) * j * v * u))))) * sqrt (longMass * (2 * commonFrequencyHighK length * U)) := by
  intro length R U beta
  let m := head * j * v
  let uSet := commonFrequencyHighUSet N length head r j v
  obtain ⟨mPos, modulusBound, lowerMinimum, lowerWidth⟩ := commonFrequency_highV_bounds headDvd rMem jMem vMem
  have jCoprime := (mem_commonFrequencyCoprimePrefix.mp (mem_filter.mp jMem).1).2.2
  have vIndexed := (mem_filter.mp vMem).1
  have vCoprime := (Nat.coprime_mul_iff_right.mp (mem_upperSwitchSelbergIndices.mp vIndexed).2.2.2).1
  have mOdd : Odd m := (((by decide : Odd (105 : ℕ)).of_dvd_nat headDvd).mul
    (commonFrequency_odd_of_coprime_head jCoprime)).mul (commonFrequency_odd_of_coprime_head vCoprime)
  have mCoprime : (2 : ℕ).Coprime m := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (by
    rintro ⟨k, equal⟩
    obtain ⟨l, odd⟩ := mOdd
    omega)
  let : NeZero m := ⟨mPos.ne'⟩
  have support (u : ℕ) (uMem : u ∈ uSet) :
      commonFrequencyCut length / sqrt (m : ℝ) < (u : ℝ) ∧ (u : ℝ) ≤ U ∧ (2 * m).Coprime u :=
    (mem_filter.mp uMem).2
  have primitive (u : ℕ) (_ : u ∈ uSet) (χ : DirichletCharacter ℂ u) (member : χ ∈ primitiveFamily u) : χ.IsPrimitive :=
    (mem_filter.mp member).2
  have companions := commonFrequency_actual_short_companions_full_le tail freezeLower anchor r
  have lastBound (u : ℕ) (uMem : u ∈ uSet) (χ : DirichletCharacter ℂ u) (member : χ ∈ primitiveFamily u)
      (ξ : DirichletCharacter ℂ m) :
      ‖primeColumn ((Finset.range N).filter Nat.Prime)
        (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
        frequency (glue m u (ξ, χ))‖ ≤ lastCap := by
    have uGreater : (1 : ℝ) < u := (by norm_num : (1 : ℝ) < 9000).trans
      (((commonFrequency_minimumConductor_gt lengthLower).trans_le lowerMinimum).trans (support u uMem).1)
    have uLower : 1 < u := by exact_mod_cast uGreater
    have uPos : 0 < u := zero_lt_one.trans uLower
    let : NeZero u := ⟨uPos.ne'⟩
    have coprime := (Nat.coprime_mul_iff_left.mp (support u uMem).2.2).2
    have conductor : 1 < (glue m u (ξ, χ)).conductor := by
      rw [conductor_glue coprime, (primitive u uMem χ member : χ.conductor = u)]
      exact uLower.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ξ.conductor_ne_zero))
    have rPos : 0 < r := (mem_upperSwitchSelbergIndices.mp rMem).1
    have jPos := (mem_commonFrequencyCoprimePrefix.mp (mem_filter.mp jMem).1).1
    have denominatorPos : (0 : ℝ) < (r : ℝ) * j := mul_pos (Nat.cast_pos.mpr rPos) (Nat.cast_pos.mpr jPos)
    have uLevel : ((r * j * u : ℕ) : ℝ) ≤ R := by
      simpa only [Nat.cast_mul, mul_comm (u : ℝ)] using (le_div_iff₀ denominatorPos).mp (support u uMem).2.1
    have vLevel : ((r * j * v : ℕ) : ℝ) ≤ R := by
      simpa only [Nat.cast_mul, mul_comm (v : ℝ)] using (le_div_iff₀ denominatorPos).mp (mem_filter.mp vMem).2.1
    have headLe := Nat.le_of_dvd (by decide : 0 < (105 : ℕ)) headDvd
    have headRLe : head ≤ 105 * r := headLe.trans (Nat.le_mul_of_pos_right 105 rPos)
    have smallModulus : m * u ≤ 105 * r * j * u * v := by
      calc
        _ = head * (j * u * v) := by dsimp [m]; ring
        _ ≤ (105 * r) * (j * u * v) := Nat.mul_le_mul_right _ headRLe
        _ = _ := by ring
    exact lastColumn (Nat.mul_pos mPos uPos) ((Nat.cast_le.mpr smallModulus).trans
      (commonFrequency_physical_modulus_le (Nat.mul_pos rPos jPos) uLevel vLevel)) (glue m u (ξ, χ)) conductor
  have KNonneg : 0 ≤ commonFrequencyHighK length := by unfold commonFrequencyHighK upperSwitchSelbergLevel; positivity
  have grouped := commonFrequency_high_group_with_frozen_cap lengthLower mOdd mCoprime r modulusBound uSet lowerWidth.le
    (K := commonFrequencyHighK length) KNonneg shortMassPos lastCapNonneg
    support primitiveFamily primitive upperSwitchSelbergWeight (fun u _ => upperSwitchSelbergWeight_nonneg u)
    (fun u uMem => commonFrequency_selbergWeight_totient_cap (mem_filter.mp uMem).1)
    frequency shortDiagonal companions longDiagonal lastBound
  unfold commonFrequencyActualHighGroupValue
  rw [dite_eq_left mPos]
  refine grouped.trans_eq ?_
  simp only [commonFrequencySelbergC, commonFrequencyHighShortTop, m, Nat.cast_mul, beta, uSet, U, R, length,
    mul_comm (commonFrequencyShortBeta freeze shortMass) (exp ((1 - 2 * (31 / 96)) * log (N : ℝ))),
    mul_comm (2 * commonFrequencyHighK (log (N : ℝ)) * commonFrequencyGroupWidth (upperSwitchSelbergLevel (log (N : ℝ))) r j) longMass]

#print axioms commonFrequency_actual_high_group_full_le

end

end ChenSections.MiddleRevised
