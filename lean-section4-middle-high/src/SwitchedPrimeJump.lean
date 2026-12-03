import RowAssembly
import SwitchedGeometry

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

noncomputable section

def switchedPrimeSupport (N : ℕ) (cutoff : ℝ) : Finset ℕ :=
  (range (⌊cutoff⌋₊ + 1)).filter fun p => p.Prime ∧ 2 < p ∧ ¬p ∣ N

def switchedPrimeVolume (N : ℕ) (cutoff : ℝ) : ℝ :=
  ∏ p ∈ switchedPrimeSupport N cutoff, (1 - 1 / ((p : ℝ) - 1))

/-- Exact finite volume comparison across an interval containing at most one
prime above the base cutoff. The prime contributes only if it remains active. -/
theorem switchedPrimeVolume_one_jump
    {N jump : ℕ} {base cutoff : ℝ} (baseNonnegative : 0 ≤ base)
    (ordered : base ≤ cutoff) (jumpPrime : jump.Prime) (jumpLarge : 2 < jump)
    (beyondBase : base < (jump : ℝ))
    (onlyJump : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ cutoff → base < (p : ℝ) → p = jump) :
    switchedPrimeVolume N cutoff =
      switchedPrimeVolume N base *
        if (jump : ℝ) ≤ cutoff ∧ ¬jump ∣ N then 1 - 1 / ((jump : ℝ) - 1) else 1 := by
  have cutoffNonnegative := baseNonnegative.trans ordered
  have support_spec (t : ℝ) (nonnegative : 0 ≤ t) (p : ℕ) :
      p ∈ switchedPrimeSupport N t ↔ (p : ℝ) ≤ t ∧ p.Prime ∧ 2 < p ∧ ¬p ∣ N := by
    simp only [switchedPrimeSupport, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff nonnegative]
  have baseSupport := support_spec base baseNonnegative
  have cutoffSupport := support_spec cutoff cutoffNonnegative
  have jumpNotMem : jump ∉ switchedPrimeSupport N base := fun member =>
    beyondBase.not_ge ((baseSupport jump).mp member).1
  by_cases active : (jump : ℝ) ≤ cutoff ∧ ¬jump ∣ N
  · rw [if_pos active]
    have supportEq : switchedPrimeSupport N cutoff = insert jump (switchedPrimeSupport N base) := by
      ext p
      rw [cutoffSupport, Finset.mem_insert, baseSupport]
      constructor
      · intro ⟨below, prime, large, divides⟩
        rcases le_or_gt (p : ℝ) base with smaller | larger
        · exact Or.inr ⟨smaller, prime, large, divides⟩
        · exact Or.inl (onlyJump p prime below larger)
      · rintro (rfl | ⟨below, prime, large, divides⟩)
        · exact ⟨active.1, jumpPrime, jumpLarge, active.2⟩
        · exact ⟨below.trans ordered, prime, large, divides⟩
    unfold switchedPrimeVolume
    rw [supportEq, prod_insert jumpNotMem, mul_comm]
  · rw [if_neg active, mul_one]
    have supportEq : switchedPrimeSupport N cutoff = switchedPrimeSupport N base := by
      ext p
      rw [cutoffSupport, baseSupport]
      constructor
      · intro ⟨below, prime, large, divides⟩
        have smaller : (p : ℝ) ≤ base := by
          by_contra! larger
          have equal := onlyJump p prime below larger
          subst p
          exact active ⟨below, divides⟩
        exact ⟨smaller, prime, large, divides⟩
      · rintro ⟨below, prime, large, divides⟩
        exact ⟨below.trans ordered, prime, large, divides⟩
    unfold switchedPrimeVolume
    rw [supportEq]

/-- In the pilot the only change of the exact physical cutoff product is
the one at 79. -/
theorem switchedPilot_volume_jump {N : ℕ}
    (lower : 46.43 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 46.67) :
    sieveScale N =
      (N : ℝ) / 6 * switchedPrimeVolume N 73 *
        if (79 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) ∧ ¬79 ∣ N then (77 : ℝ) / 78 else 1 := by
  have geom := switched_pilot_geometry lower upper
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  have cutoffLower : (77 : ℝ) < cutoff := by
    dsimp [cutoff]
    convert geom.2.2.1 using 2 <;> ring
  have cutoffUpper : cutoff < (80 : ℝ) := by
    dsimp [cutoff]
    convert geom.2.2.2 using 2 <;> ring
  have jumpOnly (p : ℕ) (prime : p.Prime) (below : (p : ℝ) ≤ cutoff) (after : (73 : ℝ) < p) :
      p = 79 := by
    have belowInt : p < 80 := by exact_mod_cast below.trans_lt cutoffUpper
    have afterInt : 73 < p := by exact_mod_cast after
    interval_cases p <;> first | rfl | exact False.elim ((by decide : ¬Nat.Prime _) prime)
  have price := switchedPrimeVolume_one_jump (N := N) (jump := 79)
    (by norm_num : (0 : ℝ) ≤ 73) (by linarith : (73 : ℝ) ≤ cutoff)
    (by decide) (by decide) (by norm_num) jumpOnly
  change (N : ℝ) / 6 * switchedPrimeVolume N cutoff =
    (N : ℝ) / 6 * switchedPrimeVolume N 73 *
      (if ((79 : ℕ) : ℝ) ≤ cutoff ∧ ¬(79 : ℕ) ∣ N then (77 : ℝ) / 78 else 1)
  rw [price, mul_assoc]
  congr 1
  split_ifs <;> norm_num

/-- Removing the crossing prime does not increase the normalized radial
price when its discarded contribution pays for the exact volume jump. -/
theorem switchedNormalizedPrice_le_before_jump {p : ℕ} {volume before after removed : ℝ}
    (primeLarge : 2 < p) (volumePositive : 0 < volume)
    (removedLower : removed / (p : ℝ) ≤ before - after)
    (payment : before ≤ ((p : ℝ) - 1) / p * removed) :
    after / (volume * (1 - 1 / ((p : ℝ) - 1))) ≤ before / volume := by
  have castLarge : (2 : ℝ) < p := by exact_mod_cast primeLarge
  have denominatorPositive : 0 < (p : ℝ) - 1 := by linarith
  have fraction : (1 : ℝ) / ((p : ℝ) - 1) < 1 :=
    (div_lt_one denominatorPositive).mpr (by linarith)
  have correctionPositive : 0 < 1 - 1 / ((p : ℝ) - 1) := sub_pos.mpr fraction
  have charge : before / ((p : ℝ) - 1) ≤ removed / (p : ℝ) := by
    apply (div_le_iff₀ denominatorPositive).mpr
    exact payment.trans_eq (by ring)
  have afterBound : after ≤ before * (1 - 1 / ((p : ℝ) - 1)) := by
    calc
      _ ≤ before - removed / (p : ℝ) := by linarith
      _ ≤ before - before / ((p : ℝ) - 1) := sub_le_sub_left charge before
      _ = _ := by ring
  apply (div_le_div_iff₀ (mul_pos volumePositive correctionPositive) volumePositive).mpr
  exact (mul_le_mul_of_nonneg_right afterBound volumePositive.le).trans_eq (by ring)

#print axioms switchedPrimeVolume_one_jump
#print axioms switchedPilot_volume_jump
#print axioms switchedNormalizedPrice_le_before_jump

end
end UnifiedSievePilot
