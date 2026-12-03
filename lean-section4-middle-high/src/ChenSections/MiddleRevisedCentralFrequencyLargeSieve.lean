import ChenSections.MiddleRevisedCentralFrequencyColumns
import ChenSections.SectionFourLargeSieve

namespace ChenSections.MiddleRevised

open Finset OAI.Ostmann Real LowerSwitchedProofMellin
open ChenSections.SectionFour.LargeSieve
open scoped BigOperators

noncomputable section

/-- A character column restricted to an affine progression. -/
def commonFrequencyProgressionColumn {M q : ℕ} (step : ℕ) (origin start : ℤ)
    (a : Fin M → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ j, a j * χ ((origin + (step : ℤ) * (start + (j.val : ℤ)) : ℤ) : ZMod q)

private def commonFrequencyReducedNumeratorEquiv (q : ℕ) [NeZero q] :
    (ZMod q)ˣ ≃ {h : ℕ // h ∈ reducedNumerators q} where
  toFun u := ⟨(u : ZMod q).val,
    mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩⟩
  invFun h := ZMod.unitOfCoprime h.val (mem_filter.mp h.property).2
  left_inv u := Units.ext (ZMod.natCast_zmod_val _)
  right_inv h := Subtype.ext (ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp h.property).1))

private theorem commonFrequency_additivePhase (q h : ℕ) [NeZero q] (n : ℤ) :
    sieveAdditivePhase q h n = ZMod.stdAddChar ((h : ZMod q) * (n : ZMod q)) := by
  have castProduct : (h : ZMod q) * (n : ZMod q) = (((h : ℤ) * n : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [castProduct, ZMod.stdAddChar_coe]
  unfold sieveAdditivePhase
  congr 1
  push_cast
  ring

private theorem commonFrequency_progression_energy (q : ℕ) [NeZero q] {step : ℕ}
    (coprime : Nat.Coprime step q) (family : Finset (DirichletCharacter ℂ q))
    (primitive : ∀ χ ∈ family, χ.IsPrimitive) {M : ℕ} (origin start : ℤ) (a : Fin M → ℂ) :
    ((q : ℝ) / q.totient) * (∑ χ ∈ family, ‖commonFrequencyProgressionColumn step origin start a χ‖ ^ 2) ≤
      ∑ h ∈ reducedNumerators q, ‖additiveSieveSum (fun j => star (a j)) start q h‖ ^ 2 := by
  classical
  let unitStep := ZMod.unitOfCoprime step coprime
  let position (j : Fin M) : ZMod q := ((start + (j.val : ℤ) : ℤ) : ZMod q)
  let energy (u : (ZMod q)ˣ) := ‖∑ j, star (a j) * ZMod.stdAddChar ((u : ZMod q) * position j)‖ ^ 2
  have bound := primitive_inverse_energy family primitive (fun j => star (a j))
    (fun j => ((origin + (step : ℤ) * (start + (j.val : ℤ)) : ℤ) : ZMod q))
  have characterNorm (χ : DirichletCharacter ℂ q) :
      ‖∑ j, star (a j) * χ⁻¹ ((origin + (step : ℤ) * (start + (j.val : ℤ)) : ℤ) : ZMod q)‖ =
        ‖commonFrequencyProgressionColumn step origin start a χ‖ := by
    rw [← norm_star (commonFrequencyProgressionColumn step origin start a χ)]
    congr 1
    simp only [commonFrequencyProgressionColumn, star_sum, star_mul, MulChar.star_apply', mul_comm]
  have additiveNorm (u : (ZMod q)ˣ) :
      ‖∑ j, star (a j) * ZMod.stdAddChar
        ((u : ZMod q) * ((origin + (step : ℤ) * (start + (j.val : ℤ)) : ℤ) : ZMod q))‖ ^ 2 =
        energy (u * unitStep) := by
    have term (j : Fin M) :
        star (a j) * ZMod.stdAddChar
          ((u : ZMod q) * ((origin + (step : ℤ) * (start + (j.val : ℤ)) : ℤ) : ZMod q)) =
        ZMod.stdAddChar ((u : ZMod q) * (origin : ZMod q)) *
          (star (a j) * ZMod.stdAddChar (((u * unitStep : (ZMod q)ˣ) : ZMod q) * position j)) := by
      have split : (u : ZMod q) * ((origin + (step : ℤ) * (start + (j.val : ℤ)) : ℤ) : ZMod q) =
          (u : ZMod q) * (origin : ZMod q) + (((u * unitStep : (ZMod q)ˣ) : ZMod q) * position j) := by
        change (u : ZMod q) * _ = (u : ZMod q) * (origin : ZMod q) +
          ((u : ZMod q) * ((step : ℕ) : ZMod q)) * position j
        dsimp [position]
        push_cast
        ring
      rw [split, AddChar.map_add_eq_mul]
      ring
    simp_rw [term]
    rw [← mul_sum, norm_mul]
    simp [energy, ZMod.stdAddChar_apply]
  simp_rw [characterNorm, additiveNorm] at bound
  rw [show (∑ u, energy (u * unitStep)) = ∑ u, energy u from
    (Equiv.mulRight unitStep).bijective.sum_comp energy] at bound
  have totientPos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have sumNumerators (f : ℕ → ℝ) : (∑ h ∈ reducedNumerators q, f h) =
      ∑ u : (ZMod q)ˣ, f (u : ZMod q).val := by
    rw [← Finset.sum_coe_sort]
    exact ((commonFrequencyReducedNumeratorEquiv q).sum_comp (fun h => f h.val)).symm
  rw [sumNumerators, div_mul_eq_mul_div, div_le_iff₀ totientPos]
  simpa only [energy, position, additiveSieveSum, commonFrequency_additivePhase, ZMod.natCast_zmod_val,
    mul_comm] using bound

/-- The primitive-character large sieve on an affine progression of invertible step. -/
theorem commonFrequency_progression_band_mean_square (denominators : Finset ℕ) {T : ℝ} (TPos : 0 < T)
    {step M : ℕ} (support : ∀ q ∈ denominators, 0 < q ∧ (q : ℝ) ≤ T ∧ Nat.Coprime step q)
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (primitive : ∀ q ∈ denominators, ∀ χ ∈ family q, χ.IsPrimitive) (origin start : ℤ) (a : Fin M → ℂ) :
    (∑ q ∈ denominators, ((q : ℝ) / q.totient) *
      (∑ χ ∈ family q, ‖commonFrequencyProgressionColumn step origin start a χ‖ ^ 2)) ≤
      ((M : ℝ) + T ^ 2) * (∑ j, ‖a j‖ ^ 2) := by
  calc
    _ ≤ ∑ q ∈ denominators, ∑ h ∈ reducedNumerators q,
          ‖additiveSieveSum (fun j => star (a j)) start q h‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro q member
      letI : NeZero q := ⟨(support q member).1.ne'⟩
      exact commonFrequency_progression_energy q (support q member).2.2 (family q)
        (primitive q member) origin start a
    _ ≤ _ := by
      simpa only [Nat.cast_one, div_one, norm_star] using additive_band denominators (g := 1) Nat.one_pos TPos
        (fun q member => ⟨(support q member).1, (support q member).2.1, one_dvd _⟩) start (fun j => star (a j))

private def commonFrequencyProgressionPoint (m residue index : ℕ) : ℕ :=
  residue + 2 * m * (1 + index)

private theorem commonFrequency_sum_residue {A : Type*} [AddCommMonoid A] (points : Finset ℕ)
    {m residue : ℕ} (mPos : 0 < m) (residueLt : residue < 2 * m) {F : ℝ}
    (support : ∀ p ∈ points, 2 * (m : ℝ) < p ∧ (p : ℝ) < 2 * F ^ 2) (b : ℕ → A) :
    (∑ p ∈ points.filter (fun p => p % (2 * m) = residue), b p) =
      ∑ j : Fin ⌊F ^ 2 / (m : ℝ)⌋₊,
        if commonFrequencyProgressionPoint m residue j ∈ points then b (commonFrequencyProgressionPoint m residue j) else 0 := by
  classical
  let point (j : Fin ⌊F ^ 2 / (m : ℝ)⌋₊) := commonFrequencyProgressionPoint m residue j
  have stepPos : 0 < 2 * m := by positivity
  have mRealPos : (0 : ℝ) < m := Nat.cast_pos.mpr mPos
  have injective : Function.Injective point := by
    intro j k equal
    apply Fin.ext
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left stepPos (Nat.add_left_cancel equal))
  have pointResidue (j : Fin ⌊F ^ 2 / (m : ℝ)⌋₊) : point j % (2 * m) = residue := by
    have divisible : (2 * m * (1 + (j : ℕ))) % (2 * m) = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨1 + (j : ℕ), rfl⟩
    change (residue + 2 * m * (1 + (j : ℕ))) % (2 * m) = residue
    rw [Nat.add_mod, divisible, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt residueLt]
  have image : (Finset.univ.filter (fun j => point j ∈ points)).image point =
      points.filter (fun p => p % (2 * m) = residue) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, member, rfl⟩
      exact ⟨member, pointResidue j⟩
    · rintro ⟨member, inResidue⟩
      have aboveStep : 2 * m < p := by exact_mod_cast (support p member).1
      have quotientPos : 1 ≤ p / (2 * m) :=
        (Nat.le_div_iff_mul_le stepPos).2 (by simpa only [one_mul] using aboveStep.le)
      have productLe : (2 * m) * (p / (2 * m)) ≤ p := Nat.mul_div_le p (2 * m)
      have castProductLe : 2 * (m : ℝ) * ((p / (2 * m) : ℕ) : ℝ) ≤ p := by exact_mod_cast productLe
      have quotientCap : p / (2 * m) ≤ ⌊F ^ 2 / (m : ℝ)⌋₊ := by
        apply Nat.le_floor
        apply (le_div_iff₀ mRealPos).2
        linarith only [castProductLe, (support p member).2]
      let j : Fin ⌊F ^ 2 / (m : ℝ)⌋₊ := ⟨p / (2 * m) - 1, by omega⟩
      have reaches : point j = p := by
        change residue + 2 * m * (1 + (p / (2 * m) - 1)) = p
        rw [show 1 + (p / (2 * m) - 1) = p / (2 * m) by omega, ← inResidue]
        exact Nat.mod_add_div p (2 * m)
      exact ⟨j, by simpa only [reaches] using member, reaches⟩
  rw [← image, Finset.sum_image (fun j _ k _ equal => injective equal), Finset.sum_filter]

/-- One residue class modulo `2m` contributes the sharp length price `F²/m + T²`. -/
theorem commonFrequency_residue_band_mean_square (points denominators : Finset ℕ) {m residue : ℕ}
    (mPos : 0 < m) (residueLt : residue < 2 * m) {F T : ℝ} (TPos : 0 < T)
    (pointSupport : ∀ p ∈ points, 2 * (m : ℝ) < p ∧ (p : ℝ) < 2 * F ^ 2)
    (denominatorSupport : ∀ q ∈ denominators, 0 < q ∧ (q : ℝ) ≤ T ∧ Nat.Coprime (2 * m) q)
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (primitive : ∀ q ∈ denominators, ∀ χ ∈ family q, χ.IsPrimitive) (a : ℕ → ℂ) :
    (∑ q ∈ denominators, ((q : ℝ) / q.totient) * (∑ χ ∈ family q,
        ‖∑ p ∈ points.filter (fun p => p % (2 * m) = residue), a p * χ (p : ZMod q)‖ ^ 2)) ≤
      (F ^ 2 / (m : ℝ) + T ^ 2) * (∑ p ∈ points.filter (fun p => p % (2 * m) = residue), ‖a p‖ ^ 2) := by
  classical
  let coefficient (j : Fin ⌊F ^ 2 / (m : ℝ)⌋₊) :=
    if commonFrequencyProgressionPoint m residue j ∈ points then a (commonFrequencyProgressionPoint m residue j) else 0
  have columnEq {q : ℕ} (χ : DirichletCharacter ℂ q) :
      (∑ p ∈ points.filter (fun p => p % (2 * m) = residue), a p * χ (p : ZMod q)) =
        commonFrequencyProgressionColumn (2 * m) residue 1 coefficient χ := by
    rw [commonFrequency_sum_residue points mPos residueLt pointSupport]
    unfold commonFrequencyProgressionColumn
    apply Finset.sum_congr rfl
    intro j _
    simp only [coefficient, ite_mul, zero_mul]
    unfold commonFrequencyProgressionPoint
    push_cast <;> rfl
  have energyEq : (∑ p ∈ points.filter (fun p => p % (2 * m) = residue), ‖a p‖ ^ 2) =
      ∑ j, ‖coefficient j‖ ^ 2 := by
    rw [commonFrequency_sum_residue points mPos residueLt pointSupport]
    apply Finset.sum_congr rfl
    intro j _
    by_cases member : commonFrequencyProgressionPoint m residue j ∈ points <;> simp [coefficient, member]
  rw [energyEq]
  simp_rw [columnEq]
  refine (commonFrequency_progression_band_mean_square denominators TPos denominatorSupport
    family primitive residue 1 coefficient).trans ?_
  have floorLe : (⌊F ^ 2 / (m : ℝ)⌋₊ : ℝ) ≤ F ^ 2 / (m : ℝ) := Nat.floor_le (by positivity)
  exact mul_le_mul_of_nonneg_right (add_le_add floorLe le_rfl) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The true lower long-prime gate lies above `2m` for all groups with `m ≤ 105R`. -/
theorem commonFrequency_two_modulus_lt_long_gate {L : ℝ} (lengthLower : 90 ≤ L) {m : ℕ}
    (modulusBound : (m : ℝ) ≤ 105 * exp (19 / 80 * L - 4)) :
    2 * (m : ℝ) < exp (31 / 96 * L) := by
  have expEight : (210 : ℝ) < exp 8 := by
    calc
      _ < (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ 210 * exp (19 / 80 * L - 4) := by linarith
    _ < exp 8 * exp (19 / 80 * L - 4) := mul_lt_mul_of_pos_right expEight (Real.exp_pos _)
    _ = exp (8 + (19 / 80 * L - 4)) := by rw [Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Apply the residue-class large sieve to the actual R009 `H − K` Mellin column. -/
theorem commonFrequency_high_long_residue_mean_square {N m residue : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (mPos : 0 < m) (residueLt : residue < 2 * m)
    (modulusBound : (m : ℝ) ≤ 105 * exp (19 / 80 * log (N : ℝ) - 4))
    (denominators : Finset ℕ) {T : ℝ} (TPos : 0 < T)
    (denominatorSupport : ∀ q ∈ denominators, 0 < q ∧ (q : ℝ) ≤ T ∧ Nat.Coprime (2 * m) q)
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (primitive : ∀ q ∈ denominators, ∀ χ ∈ family q, χ.IsPrimitive) (frequency : ℝ) :
    let primes := (commonFrequencyLongDifferencePrimes N).filter (fun p => p % (2 * m) = residue)
    let a (p : ℕ) : ℂ :=
      (((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (-critical frequency)
    (∑ q ∈ denominators, ((q : ℝ) / q.totient) *
      (∑ χ ∈ family q, ‖∑ p ∈ primes, a p * χ (p : ZMod q)‖ ^ 2)) ≤
      (commonFrequencyCut (log (N : ℝ)) ^ 2 / (m : ℝ) + T ^ 2) * (∑ p ∈ primes, ‖a p‖ ^ 2) := by
  intro primes a
  apply commonFrequency_residue_band_mean_square (commonFrequencyLongDifferencePrimes N) denominators
    mPos residueLt TPos _ denominatorSupport family primitive a
  intro p member
  obtain ⟨_, lower, upper⟩ := Finset.mem_filter.mp member
  exact ⟨(commonFrequency_two_modulus_lt_long_gate lengthLower modulusBound).trans lower, upper⟩

private def commonFrequencyOddResidue {m : ℕ} (coprime : Nat.Coprime 2 m) (u : (ZMod m)ˣ) : ℕ :=
  ((ZMod.chineseRemainder coprime).symm (1, (u : ZMod m))).val

private theorem commonFrequency_odd_residue_iff {m p : ℕ} [NeZero m]
    (coprime : Nat.Coprime 2 m) (odd : Odd p) (u : (ZMod m)ˣ) :
    p % (2 * m) = commonFrequencyOddResidue coprime u ↔ (p : ZMod m) = (u : ZMod m) := by
  letI : NeZero (2 * m) := ⟨(Nat.mul_pos (by decide : 0 < 2) (NeZero.pos m)).ne'⟩
  let split := ZMod.chineseRemainder coprime
  have modTwo : p % 2 = 1 := by obtain ⟨witness, equal⟩ := odd; omega
  have parity : (p : ZMod 2) = 1 := by
    calc
      _ = (((p : ZMod 2).val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val _).symm
      _ = _ := by rw [ZMod.val_natCast, modTwo, Nat.cast_one]
  have splitCast : split (p : ZMod (2 * m)) = (1, (p : ZMod m)) := by
    rw [map_natCast, ← parity] <;> rfl
  constructor
  · intro residueEqual
    have castEqual : (p : ZMod (2 * m)) = split.symm (1, (u : ZMod m)) := by
      calc
        _ = (((p : ZMod (2 * m)).val : ℕ) : ZMod (2 * m)) := (ZMod.natCast_zmod_val _).symm
        _ = (commonFrequencyOddResidue coprime u : ZMod (2 * m)) := by rw [ZMod.val_natCast, residueEqual]
        _ = _ := ZMod.natCast_zmod_val _
    have splitEqual := congrArg split castEqual
    rw [splitCast, split.apply_symm_apply] at splitEqual
    exact congrArg Prod.snd splitEqual
  · intro unitEqual
    have castEqual : (p : ZMod (2 * m)) = split.symm (1, (u : ZMod m)) := by
      apply split.injective
      rw [splitCast, split.apply_symm_apply, unitEqual]
    simpa only [ZMod.val_natCast, commonFrequencyOddResidue, split] using congrArg ZMod.val castEqual

private theorem commonFrequency_character_average_eq {m : ℕ} [NeZero m] (points : Finset ℕ)
    (pointCoprime : ∀ p ∈ points, Nat.Coprime p m) (a : ℕ → ℂ) :
    (∑ ξ : DirichletCharacter ℂ m, ‖∑ p ∈ points, a p * ξ (p : ZMod m)‖ ^ 2) / (m.totient : ℝ) =
      ∑ u : (ZMod m)ˣ, ‖∑ p ∈ points.filter (fun p : ℕ => (p : ZMod m) = (u : ZMod m)), a p‖ ^ 2 := by
  classical
  let fiber (u : (ZMod m)ˣ) : Finset ℕ := points.filter (fun p : ℕ => (p : ZMod m) = (u : ZMod m))
  have columnEq (ξ : DirichletCharacter ℂ m) :
      (∑ p ∈ points, a p * ξ (p : ZMod m)) = ∑ u : (ZMod m)ˣ, ξ (u : ZMod m) * ∑ p ∈ fiber u, a p := by
    simp only [fiber, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p member
    let unit := ZMod.unitOfCoprime p (pointCoprime p member)
    have equal (u : (ZMod m)ˣ) : ((p : ZMod m) = (u : ZMod m)) ↔ unit = u := by
      constructor
      · intro eq
        exact Units.ext eq
      · intro eq
        exact congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) eq
    simp_rw [equal]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact mul_comm _ _
  have totientNe : (m.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))).ne'
  change _ = ∑ u : (ZMod m)ˣ, ‖∑ p ∈ fiber u, a p‖ ^ 2
  apply (div_eq_iff totientNe).2
  simp_rw [columnEq]
  rw [character_unit_parseval (fun u => ∑ p ∈ fiber u, a p), mul_comm]

/-- Orthogonality on the complete character group modulo `m` separates the odd
residue classes modulo `2m` before applying the primitive large sieve. -/
theorem commonFrequency_full_primitive_band_mean_square (points denominators : Finset ℕ) {m : ℕ} [NeZero m]
    (twoCoprime : Nat.Coprime 2 m) {F T : ℝ} (TPos : 0 < T)
    (pointSupport : ∀ p ∈ points, 2 * (m : ℝ) < p ∧ (p : ℝ) < 2 * F ^ 2)
    (pointOdd : ∀ p ∈ points, Odd p) (pointCoprime : ∀ p ∈ points, Nat.Coprime p m)
    (denominatorSupport : ∀ q ∈ denominators, 0 < q ∧ (q : ℝ) ≤ T ∧ Nat.Coprime (2 * m) q)
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (primitive : ∀ q ∈ denominators, ∀ χ ∈ family q, χ.IsPrimitive) (a : ℕ → ℂ) :
    (∑ q ∈ denominators, ((q : ℝ) / q.totient) * (∑ χ ∈ family q,
      (∑ ξ : DirichletCharacter ℂ m,
        ‖∑ p ∈ points, a p * χ (p : ZMod q) * ξ (p : ZMod m)‖ ^ 2) / (m.totient : ℝ))) ≤
      (F ^ 2 / (m : ℝ) + T ^ 2) * (∑ p ∈ points, ‖a p‖ ^ 2) := by
  classical
  letI : NeZero (2 * m) := ⟨(Nat.mul_pos (by decide : 0 < 2) (NeZero.pos m)).ne'⟩
  let fiber (u : (ZMod m)ˣ) := points.filter (fun p => p % (2 * m) = commonFrequencyOddResidue twoCoprime u)
  have fiberEq (u : (ZMod m)ˣ) :
      points.filter (fun p : ℕ => (p : ZMod m) = (u : ZMod m)) = fiber u := by
    ext p
    simp only [Finset.mem_filter, fiber]
    exact and_congr_right (fun member => (commonFrequency_odd_residue_iff twoCoprime (pointOdd p member) u).symm)
  have averageEq (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∑ ξ : DirichletCharacter ℂ m, ‖∑ p ∈ points, a p * χ (p : ZMod q) * ξ (p : ZMod m)‖ ^ 2) /
        (m.totient : ℝ) = ∑ u : (ZMod m)ˣ, ‖∑ p ∈ fiber u, a p * χ (p : ZMod q)‖ ^ 2 := by
    simpa only [fiberEq] using commonFrequency_character_average_eq points pointCoprime
      (fun p : ℕ => a p * χ (p : ZMod q))
  have energyPartition : (∑ u : (ZMod m)ˣ, ∑ p ∈ fiber u, ‖a p‖ ^ 2) = ∑ p ∈ points, ‖a p‖ ^ 2 := by
    simp_rw [← fiberEq, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p member
    let unit := ZMod.unitOfCoprime p (pointCoprime p member)
    have equal (u : (ZMod m)ˣ) : ((p : ZMod m) = (u : ZMod m)) ↔ unit = u := by
      constructor
      · intro eq
        exact Units.ext eq
      · intro eq
        exact congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) eq
    simp_rw [equal]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ = ∑ u : (ZMod m)ˣ, ∑ q ∈ denominators, ((q : ℝ) / q.totient) *
          ∑ χ ∈ family q, ‖∑ p ∈ fiber u, a p * χ (p : ZMod q)‖ ^ 2 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod m)ˣ)) (t := denominators)]
      apply Finset.sum_congr rfl
      intro q _
      simp_rw [averageEq, Finset.mul_sum]
      rw [Finset.sum_comm (s := family q) (t := (Finset.univ : Finset (ZMod m)ˣ))]
    _ ≤ ∑ u : (ZMod m)ˣ, (F ^ 2 / (m : ℝ) + T ^ 2) * ∑ p ∈ fiber u, ‖a p‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro u _
      exact commonFrequency_residue_band_mean_square points denominators (NeZero.pos m) (ZMod.val_lt _)
        TPos pointSupport denominatorSupport family primitive a
    _ = _ := by rw [← Finset.mul_sum, energyPartition]

/-- The high-conductor long mean square for the actual R009 `H − K` column,
with the complete character average at `m` and primitive characters at `u`. -/
theorem commonFrequency_high_long_mean_square {N m : ℕ} [NeZero m] (lengthLower : 90 ≤ log (N : ℝ))
    (twoCoprime : Nat.Coprime 2 m) (modulusBound : (m : ℝ) ≤ 105 * exp (19 / 80 * log (N : ℝ) - 4))
    (denominators : Finset ℕ) {T : ℝ} (TPos : 0 < T)
    (denominatorSupport : ∀ q ∈ denominators, 0 < q ∧ (q : ℝ) ≤ T ∧ Nat.Coprime (2 * m) q)
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (primitive : ∀ q ∈ denominators, ∀ χ ∈ family q, χ.IsPrimitive) (frequency : ℝ) :
    let primes := commonFrequencyLongDifferencePrimes N
    let a (p : ℕ) : ℂ :=
      (((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (-critical frequency)
    (∑ q ∈ denominators, ((q : ℝ) / q.totient) * (∑ χ ∈ family q,
      (∑ ξ : DirichletCharacter ℂ m,
        ‖∑ p ∈ primes, a p * χ (p : ZMod q) * ξ (p : ZMod m)‖ ^ 2) / (m.totient : ℝ))) ≤
      (commonFrequencyCut (log (N : ℝ)) ^ 2 / (m : ℝ) + T ^ 2) * (∑ p ∈ primes, ‖a p‖ ^ 2) := by
  intro primes a
  have pointSupport (p : ℕ) (member : p ∈ primes) :
      2 * (m : ℝ) < p ∧ (p : ℝ) < 2 * commonFrequencyCut (log (N : ℝ)) ^ 2 := by
    obtain ⟨_, lower, upper⟩ := Finset.mem_filter.mp member
    exact ⟨(commonFrequency_two_modulus_lt_long_gate lengthLower modulusBound).trans lower, upper⟩
  have pointPrime (p : ℕ) (member : p ∈ primes) : p.Prime :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2
  have aboveStep (p : ℕ) (member : p ∈ primes) : 2 * m < p := by exact_mod_cast (pointSupport p member).1
  refine commonFrequency_full_primitive_band_mean_square primes denominators twoCoprime TPos pointSupport
    ?_ ?_ denominatorSupport family primitive a
  · intro p member
    have step := aboveStep p member
    have mPos := NeZero.pos m
    exact (pointPrime p member).odd_of_ne_two (by omega)
  · intro p member
    have step := aboveStep p member
    exact (pointPrime p member).coprime_iff_not_dvd.mpr (fun divides =>
      (not_le_of_gt (show m < p by omega)) (Nat.le_of_dvd (NeZero.pos m) divides))

#print axioms commonFrequency_progression_band_mean_square
#print axioms commonFrequency_residue_band_mean_square
#print axioms commonFrequency_high_long_residue_mean_square
#print axioms commonFrequency_full_primitive_band_mean_square
#print axioms commonFrequency_high_long_mean_square

end

end ChenSections.MiddleRevised
