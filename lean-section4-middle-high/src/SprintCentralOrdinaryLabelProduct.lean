import SprintCentralVolumeTicks
import SprintTailBaseLabels

namespace UnifiedSievePilot

open Finset Real

private def centralVolumeCeilingStep (ticks prime : ℕ) : ℕ :=
  (ticks * (prime - 2) + (prime - 2)) / (prime - 1)

def centralVolumeCeilingTicks (endpoint : ℕ) : ℕ :=
  (centralVolumePrimePrefix endpoint).foldl centralVolumeCeilingStep centralVolumeTickScale

private theorem centralVolumeCeilingStep_le (ticks : ℕ) {prime : ℕ} (large : 2 < prime) :
    (ticks : ℝ) * centralVolumePrimeFactor prime ≤ centralVolumeCeilingStep ticks prime := by
  have oneBelow : 1 ≤ prime := by omega
  have twoBelow : 2 ≤ prime := by omega
  have realLower : (2 : ℝ) < prime := by exact_mod_cast large
  have denominator : 0 < (prime : ℝ) - 1 := by linarith only [realLower]
  have divBound : ticks * (prime - 2) ≤ centralVolumeCeilingStep ticks prime * (prime - 1) := by
    let numerator := ticks * (prime - 2) + (prime - 2)
    have decomposition := Nat.mod_add_div numerator (prime - 1)
    have remainder := Nat.mod_lt numerator (by omega : 0 < prime - 1)
    unfold centralVolumeCeilingStep
    change ticks * (prime - 2) ≤ (numerator / (prime - 1)) * (prime - 1)
    rw [mul_comm (numerator / (prime - 1))]
    dsimp [numerator] at decomposition remainder ⊢
    omega
  have casted : (ticks : ℝ) * ((prime : ℝ) - 2) ≤
      (centralVolumeCeilingStep ticks prime : ℝ) * ((prime : ℝ) - 1) := by
    have compared := (Nat.cast_le (α := ℝ)).mpr divBound
    simpa only [Nat.cast_mul, Nat.cast_sub oneBelow, Nat.cast_sub twoBelow, Nat.cast_one, Nat.cast_ofNat] using
      (compared : ((ticks * (prime - 2) : ℕ) : ℝ) ≤
        ((centralVolumeCeilingStep ticks prime * (prime - 1) : ℕ) : ℝ))
  unfold centralVolumePrimeFactor
  rw [← mul_div_assoc]
  exact (div_le_iff₀ denominator).mpr casted

private theorem centralVolumeCeilingFold_le (primes : List ℕ) (ticks : ℕ)
    (large : ∀ prime ∈ primes, 2 < prime) :
    (ticks : ℝ) * (primes.map centralVolumePrimeFactor).prod ≤
      ((primes.foldl centralVolumeCeilingStep ticks : ℕ) : ℝ) := by
  induction primes generalizing ticks with
  | nil => simp
  | cons prime rest recurse =>
    have first := large prime (by simp)
    have restLarge (q : ℕ) (member : q ∈ rest) := large q (List.mem_cons_of_mem _ member)
    have remaining : 0 ≤ (rest.map centralVolumePrimeFactor).prod := by
      apply List.prod_nonneg
      intro factor member
      obtain ⟨q, present, rfl⟩ := List.mem_map.mp member
      have qLarge : (2 : ℝ) < q := by exact_mod_cast restLarge q present
      exact div_nonneg (by linarith only [qLarge]) (by linarith only [qLarge])
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (centralVolumeCeilingStep_le ticks first) remaining).trans
      (recurse _ restLarge)

/-- The directed upper sieve-volume certificate uses the strict cutoff
at the successor of the last allowed integer. -/
theorem centralVolume_le_ceilingTicks {endpoint : ℕ} (covered : endpoint * endpoint ≤ PsiFinite.baseCover) :
    ordinaryPrimeVolumeBefore ((endpoint : ℝ) + 1) ≤
      (centralVolumeCeilingTicks endpoint : ℝ) / (centralVolumeTickScale : ℝ) := by
  let primes := centralVolumePrimePrefix endpoint
  let survival (p : ℕ) := (1 : ℝ) - 1 / ((p : ℝ) - 1)
  have large (p : ℕ) (member : p ∈ primes) := ((centralVolumePrimePrefix_mem covered).mp member).2.1
  have product : (primes.map centralVolumePrimeFactor).prod =
      ordinaryPrimeVolumeBefore ((endpoint : ℝ) + 1) := by
    change _ = ∏ p ∈ centralVolumePrimesBefore ((endpoint : ℝ) + 1), survival p
    rw [← centralVolumePrimePrefix_set covered]
    rw [← List.prod_toFinset _ (centralVolumePrimePrefix_nodup endpoint)]
    apply prod_congr rfl
    intro p member
    have realLower : (2 : ℝ) < p := by exact_mod_cast large p (List.mem_toFinset.mp member)
    unfold centralVolumePrimeFactor survival
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [realLower]]
    <;> ring
  have scale : (0 : ℝ) < centralVolumeTickScale := by norm_num [centralVolumeTickScale]
  apply (le_div_iff₀ scale).mpr
  rw [← product, mul_comm]
  exact centralVolumeCeilingFold_le primes centralVolumeTickScale large

def centralVolumeUpperCell_check (threshold : ℚ) (left right : ℕ) : Bool :=
  decide (2 ≤ left) && decide ((left - 1) * (left - 1) ≤ PsiFinite.baseCover) &&
    decide (2 ^ Nat.log2 right ≤ right) &&
    decide ((centralVolumeCeilingTicks (left - 1) : ℚ) / centralVolumeTickScale *
      (ordinaryRationalLog right (Nat.log2 right) 12).2 ≤ threshold)

theorem centralVolumeUpperCell_sound {threshold : ℚ} {left right : ℕ}
    (checked : centralVolumeUpperCell_check threshold left right = true)
    {point : ℝ} (inside : point ∈ Set.Icc (left : ℝ) (right : ℝ)) :
    ordinaryPrimeVolumeBefore point * log point ≤ (threshold : ℝ) := by
  simp only [centralVolumeUpperCell_check, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at checked
  obtain ⟨positive, covered, scale, validated⟩ := checked
  have leftPositive : (0 : ℝ) < left := Nat.cast_pos.mpr (by omega)
  have logNonnegative : 0 ≤ log point := log_nonneg ((show (1 : ℝ) ≤ left by exact_mod_cast (by omega : 1 ≤ left)).trans inside.1)
  have volume := centralVolume_le_ceilingTicks covered
  rw [Nat.cast_sub (by omega : 1 ≤ left), Nat.cast_one, sub_add_cancel] at volume
  have logBound := (ordinaryRationalLog_sound (input := right) (scale := Nat.log2 right) scale 12).2
  have bound := (Rat.cast_le (K := ℝ)).mpr validated
  push_cast at bound
  refine (mul_le_mul ((centralOrdinaryVolume_antitone inside.1).trans volume)
    ((log_le_log (leftPositive.trans_le inside.1) inside.2).trans (by simpa using logBound))
    logNonnegative (by positivity)).trans ?_
  simpa only using bound

def centralVolumeUpperGrid_check (threshold : ℚ) (last : ℕ) : ℕ → List ℕ → Bool
  | left, [] => left == last + 1
  | left, right :: rest => centralVolumeUpperCell_check threshold left right &&
      centralVolumeUpperGrid_check threshold last (right + 1) rest

theorem centralVolumeUpperGrid_sound {threshold : ℚ} {left last : ℕ} {rights : List ℕ}
    (checked : centralVolumeUpperGrid_check threshold last left rights = true)
    {point : ℕ} (inside : point ∈ Set.Icc left last) :
    ordinaryPrimeVolumeBefore (point : ℝ) * log (point : ℝ) ≤ (threshold : ℝ) := by
  induction rights generalizing left with
  | nil =>
    have final : left = last + 1 := by simpa [centralVolumeUpperGrid_check] using checked
    have leftBound := inside.1
    have rightBound := inside.2
    exact (by omega : False).elim
  | cons right rest recurse =>
    simp only [centralVolumeUpperGrid_check, Bool.and_eq_true] at checked
    by_cases below : point ≤ right
    · exact centralVolumeUpperCell_sound checked.1 ⟨by exact_mod_cast inside.1, by exact_mod_cast below⟩
    · exact recurse checked.2 ⟨by omega, inside.2⟩

#print axioms centralVolume_le_ceilingTicks
#print axioms centralVolumeUpperGrid_sound

end UnifiedSievePilot
