import ChenSections.MiddleRevisedCentralFrequencyShortEnergy
import ChenSections.MiddleRevisedCentralFrequencyWeighted
import ChenSections.SectionFourBandCost

namespace ChenSections.MiddleRevised

open Finset Real Section4Windows SquarefreeCharacters LowerSwitchedProofMellin
open scoped BigOperators

noncomputable section

private theorem commonFrequency_glue_apply_nat {m u : ℕ} (ξ : DirichletCharacter ℂ m)
    (χ : DirichletCharacter ℂ u) (p : ℕ) :
    glue m u (ξ, χ) (p : ZMod (m * u)) = ξ (p : ZMod m) * χ (p : ZMod u) := by
  by_cases coprime : p.Coprime (m * u)
  · simpa only [Int.cast_natCast] using glue_apply ξ χ (p : ℤ) (Nat.isCoprime_iff_coprime.mpr coprime)
  · have notUnit : ¬ IsUnit (p : ZMod (m * u)) := fun h => coprime ((ZMod.isUnit_iff_coprime _ _).mp h)
    rw [(glue m u (ξ, χ)).map_nonunit notUnit]
    by_cases left : p.Coprime m
    · have rightNotUnit : ¬ IsUnit (p : ZMod u) := fun h =>
        coprime (Nat.coprime_mul_iff_right.mpr ⟨left, (ZMod.isUnit_iff_coprime _ _).mp h⟩)
      rw [χ.map_nonunit rightNotUnit, mul_zero]
    · have leftNotUnit : ¬ IsUnit (p : ZMod m) := fun h => left ((ZMod.isUnit_iff_coprime _ _).mp h)
      rw [ξ.map_nonunit leftNotUnit, zero_mul]

private theorem commonFrequency_split_character_le_full {m u : ℕ} [NeZero m] [NeZero u]
    [NeZero (m * u)] (coprime : m.Coprime u) (family : Finset (DirichletCharacter ℂ u))
    (value : DirichletCharacter ℂ (m * u) → ℝ) (valueNonneg : ∀ η, 0 ≤ value η) :
    (∑ χ ∈ family, (∑ ξ : DirichletCharacter ℂ m, value (glue m u (ξ, χ))) / (m.totient : ℝ)) ≤
      (u.totient : ℝ) * ((∑ η : DirichletCharacter ℂ (m * u), value η) / ((m * u).totient : ℝ)) := by
  classical
  let pairs := (Finset.univ : Finset (DirichletCharacter ℂ m)) ×ˢ family
  have grouped : (∑ χ ∈ family, ∑ ξ : DirichletCharacter ℂ m, value (glue m u (ξ, χ))) =
      ∑ η ∈ pairs.image (glue m u), value η := by
    rw [Finset.sum_image (fun _ _ _ _ equality => (glue_bijective coprime).injective equality)]
    unfold pairs
    rw [Finset.sum_product, Finset.sum_comm]
  rw [← Finset.sum_div, grouped]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg (fun η => valueNonneg η))
    (Nat.cast_nonneg _)).trans_eq ?_
  have mTotient : (m.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))).ne'
  have uTotient : (u.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos u))).ne'
  rw [Nat.totient_mul coprime, Nat.cast_mul]
  field_simp [mTotient, uTotient]

/-- The weighted Cauchy--Schwarz bound on the actual short and long columns
for one fixed factor `m`, before summing over the Selberg square indices. -/
theorem commonFrequency_high_group_bilinear {N m : ℕ} [NeZero m] (lengthLower : 90 ≤ log (N : ℝ))
    (mOdd : Odd m) (mCoprimeTwo : Nat.Coprime 2 m) (r : ℕ)
    (modulusBound : (m : ℝ) ≤ 105 * exp (19 / 80 * log (N : ℝ) - 4))
    (denominators : Finset ℕ) {U K : ℝ} (ordered : commonFrequencyCut (log (N : ℝ)) / sqrt (m : ℝ) ≤ U)
    (K_nonneg : 0 ≤ K) (support : ∀ u ∈ denominators,
      commonFrequencyCut (log (N : ℝ)) / sqrt (m : ℝ) < (u : ℝ) ∧ (u : ℝ) ≤ U ∧ Nat.Coprime (2 * m) u)
    (family : (u : ℕ) → Finset (DirichletCharacter ℂ u))
    (primitive : ∀ u ∈ denominators, ∀ χ ∈ family u, χ.IsPrimitive)
    (coefficient : ℕ → ℝ) (coefficientNonneg : ∀ u ∈ denominators, 0 ≤ coefficient u)
    (coefficientBound : ∀ u ∈ denominators, coefficient u ≤ K / (u.totient : ℝ))
    (frequency : ℝ) :
    let shortWeight := (commonFrequencyShortWindow lengthLower).ramp
    let longWeight (x : ℝ) := (commonFrequencyLongWindow lengthLower).ramp x -
      (commonFrequencyUpperWindow lengthLower).ramp x
    let shortPoints := commonFrequencyShortEnergyPrimes N r
    let shortTop := exp ((1 - 2 * (31 / 96)) * log (N : ℝ))
    let shortMass := ∑ p ∈ shortPoints, (shortWeight (log (p : ℝ))) ^ 2 / (p : ℝ)
    let shortCap (u : ℕ) := shortMass + min (shortMass * shortTop / (2 * ((m * u : ℕ) : ℝ)))
      ((2 * ∑ p ∈ shortPoints, (sqrt shortTop / sqrt (p : ℝ) - 1)) / ((m * u : ℕ) : ℝ))
    let longPoints := commonFrequencyLongDifferencePrimes N
    let longMass := ∑ p ∈ longPoints, (longWeight (log (p : ℝ))) ^ 2 / (p : ℝ)
    (∑ u ∈ denominators, coefficient u / (m.totient : ℝ) * (∑ χ ∈ family u,
      ∑ ξ : DirichletCharacter ℂ m,
        ‖primeColumn (commonFrequencyShortPrimes N r) shortWeight frequency (glue m u (ξ, χ))‖ *
        ‖primeColumn longPoints longWeight frequency (glue m u (ξ, χ))‖)) ≤
      sqrt (∑ u ∈ denominators, coefficient u * (u.totient : ℝ) * shortCap u) * sqrt (2 * K * U * longMass) := by
  classical
  intro shortWeight longWeight shortPoints shortTop shortMass shortCap longPoints longMass
  let pairs (u : ℕ) := family u ×ˢ (Finset.univ : Finset (DirichletCharacter ℂ m))
  let short (u : ℕ) (pair : DirichletCharacter ℂ u × DirichletCharacter ℂ m) :=
    primeColumn (commonFrequencyShortPrimes N r) shortWeight frequency (glue m u (pair.2, pair.1))
  let long (u : ℕ) (pair : DirichletCharacter ℂ u × DirichletCharacter ℂ m) :=
    primeColumn longPoints longWeight frequency (glue m u (pair.2, pair.1))
  let price (u : ℕ) := coefficient u / (m.totient : ℝ)
  have rateNonneg (u : ℕ) (member : u ∈ denominators) : 0 ≤ price u :=
    div_nonneg (coefficientNonneg u member) (Nat.cast_nonneg _)
  have cutPos : 0 < commonFrequencyCut (log (N : ℝ)) := by unfold commonFrequencyCut; positivity
  have gatePos := div_pos cutPos (sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m)))
  have uPos (u : ℕ) (member : u ∈ denominators) : 0 < u :=
    Nat.cast_pos.mp (gatePos.trans (support u member).1)
  have normShort (u : ℕ) (member : u ∈ denominators) :
      (∑ χ ∈ family u, (∑ ξ : DirichletCharacter ℂ m, ‖short u (χ, ξ)‖ ^ 2) / (m.totient : ℝ)) ≤
        (u.totient : ℝ) * shortCap u := by
    let : NeZero u := ⟨(uPos u member).ne'⟩
    let : NeZero (m * u) := ⟨(Nat.mul_pos (NeZero.pos m) (uPos u member)).ne'⟩
    obtain ⟨coprimeTwo, coprime⟩ := Nat.coprime_mul_iff_left.mp (support u member).2.2
    have notDiv : ¬ (2 : ℕ) ∣ u := Nat.prime_two.coprime_iff_not_dvd.mp coprimeTwo
    rw [Nat.dvd_iff_mod_eq_zero] at notDiv
    have uOdd : Odd u := ⟨u / 2, by omega⟩
    have exactWindow := commonFrequency_high_short_mean_square lengthLower (n := m * u) (mOdd.mul uOdd) r frequency
    refine (commonFrequency_split_character_le_full coprime (family u)
      (fun η => ‖primeColumn (commonFrequencyShortPrimes N r) shortWeight frequency η‖ ^ 2)
      (fun _ => sq_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left exactWindow (Nat.cast_nonneg _)
  have distribute (u : ℕ) (energy : DirichletCharacter ℂ u → DirichletCharacter ℂ m → ℝ) :
      price u * (∑ χ ∈ family u, ∑ ξ : DirichletCharacter ℂ m, energy χ ξ) =
      coefficient u * (∑ χ ∈ family u, (∑ ξ : DirichletCharacter ℂ m, energy χ ξ) / (m.totient : ℝ)) := by
    rw [← Finset.sum_div]
    unfold price
    ring
  have shortBound : (∑ u ∈ denominators, price u * ∑ pair ∈ pairs u, ‖short u pair‖ ^ 2) ≤
      ∑ u ∈ denominators, coefficient u * (u.totient : ℝ) * shortCap u := by
    simp only [pairs, Finset.sum_product]
    apply Finset.sum_le_sum
    intro u member
    rw [distribute, mul_assoc]
    exact mul_le_mul_of_nonneg_left (normShort u member) (coefficientNonneg u member)
  have longEq (u : ℕ) (χ : DirichletCharacter ℂ u) (ξ : DirichletCharacter ℂ m) :
      long u (χ, ξ) = ∑ p ∈ longPoints, (longWeight (log (p : ℝ)) : ℂ) * (p : ℂ) ^ (-critical frequency) *
        χ (p : ZMod u) * ξ (p : ZMod m) := by
    unfold long primeColumn
    apply Finset.sum_congr rfl
    intro p _
    rw [commonFrequency_glue_apply_nat]
    unfold critical
    ring
  have longBound : (∑ u ∈ denominators, price u * ∑ pair ∈ pairs u, ‖long u pair‖ ^ 2) ≤
      2 * K * U * longMass := by
    simp only [pairs, Finset.sum_product]
    simp_rw [distribute, longEq]
    exact commonFrequency_high_long_weighted_mean_square lengthLower mCoprimeTwo modulusBound denominators
      ordered K_nonneg support family primitive coefficient coefficientBound frequency
  have combined := SectionFour.LargeSieve.bilinear_cost denominators pairs price rateNonneg
    (fun u pair => ‖short u pair‖) (fun u pair => ‖long u pair‖) shortBound longBound
  simpa only [pairs, Finset.sum_product, price, short, long] using combined

#print axioms commonFrequency_high_group_bilinear

end

end ChenSections.MiddleRevised

namespace ChenSections.MiddleRevised

open Finset SquarefreeCharacters PrimitiveCharacters

noncomputable section

/-- Split the actual tail primitive family and enlarge the fixed coprime head and middle factors to all characters. -/
theorem commonFrequency_primitive_crt_group_le {head middle u : ℕ} [NeZero head] [NeZero middle] [NeZero u]
    (headMiddle : head.Coprime middle) (middleU : middle.Coprime u)
    (value : (ℕ → ℂ) → ℝ) (nonneg : ∀ ξ, 0 ≤ value ξ) :
    (∑ ξ : DirichletCharacter ℂ head, ∑ χ ∈ primitiveFamily (middle * u),
      value (fun p => glue head (middle * u) (ξ, χ) (p : ZMod (head * (middle * u))))) ≤
      ∑ ψ ∈ primitiveFamily u, ∑ η : DirichletCharacter ℂ (head * middle),
        value (fun p => glue (head * middle) u (η, ψ) (p : ZMod ((head * middle) * u))) := by
  classical
  let term (ξ : DirichletCharacter ℂ head) (ζ : DirichletCharacter ℂ middle) (ψ : DirichletCharacter ℂ u) :=
    value (fun p => glue (head * middle) u (glue head middle (ξ, ζ), ψ) (p : ZMod ((head * middle) * u)))
  have split (ξ : DirichletCharacter ℂ head) :
      (∑ χ ∈ primitiveFamily (middle * u), value (fun p => glue head (middle * u) (ξ, χ)
        (p : ZMod (head * (middle * u))))) =
      ∑ ζ ∈ primitiveFamily middle, ∑ ψ ∈ primitiveFamily u, term ξ ζ ψ := by
    let : DecidableEq (DirichletCharacter ℂ (middle * u)) := Classical.decEq _
    rw [← primitiveFamily_image middleU]
    calc
      _ = ∑ pair ∈ primitiveFamily middle ×ˢ primitiveFamily u,
          value (fun p => glue head (middle * u) (ξ, glue middle u pair) (p : ZMod (head * (middle * u)))) := by
        exact Finset.sum_image (glue_bijective middleU).injective.injOn
      _ = _ := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro ζ _
        apply Finset.sum_congr rfl
        intro ψ _
        unfold term
        congr 1
        funext p
        simp only [commonFrequency_glue_apply_nat, mul_assoc]
  have move : (∑ ξ : DirichletCharacter ℂ head, ∑ ζ ∈ primitiveFamily middle, ∑ ψ ∈ primitiveFamily u, term ξ ζ ψ) =
      ∑ ψ ∈ primitiveFamily u, ∑ ξ : DirichletCharacter ℂ head, ∑ ζ ∈ primitiveFamily middle, term ξ ζ ψ := by
    calc
      _ = ∑ ξ : DirichletCharacter ℂ head, ∑ ψ ∈ primitiveFamily u, ∑ ζ ∈ primitiveFamily middle, term ξ ζ ψ :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have complete (ψ : DirichletCharacter ℂ u) :
      (∑ ξ : DirichletCharacter ℂ head, ∑ ζ ∈ primitiveFamily middle, term ξ ζ ψ) ≤
      ∑ η : DirichletCharacter ℂ (head * middle), value (fun p => glue (head * middle) u (η, ψ)
        (p : ZMod ((head * middle) * u))) := by
    let pairs := (Finset.univ : Finset (DirichletCharacter ℂ head)) ×ˢ primitiveFamily middle
    calc
      _ = ∑ η ∈ pairs.image (glue head middle), value (fun p => glue (head * middle) u (η, ψ)
          (p : ZMod ((head * middle) * u))) := by
        rw [Finset.sum_image (glue_bijective headMiddle).injective.injOn]
        unfold pairs
        rw [Finset.sum_product]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => nonneg _)
  simp_rw [split]
  rw [move]
  exact Finset.sum_le_sum (fun ψ _ => complete ψ)

theorem commonFrequency_primitive_crt_group_reordered_le {head middle u tail fixed : ℕ}
    [NeZero head] [NeZero middle] [NeZero u] (tailEq : tail = middle * u) (fixedEq : fixed = head * middle)
    (headMiddle : head.Coprime middle) (middleU : middle.Coprime u)
    (value : (ℕ → ℂ) → ℝ) (nonneg : ∀ ξ, 0 ≤ value ξ) :
    (∑ ξ : DirichletCharacter ℂ head, ∑ χ ∈ primitiveFamily tail,
      value (fun p => glue head tail (ξ, χ) (p : ZMod (head * tail)))) ≤
      ∑ ψ ∈ primitiveFamily u, ∑ η : DirichletCharacter ℂ fixed,
        value (fun p => glue fixed u (η, ψ) (p : ZMod (fixed * u))) := by
  subst tail
  subst fixed
  exact commonFrequency_primitive_crt_group_le headMiddle middleU value nonneg

#print axioms commonFrequency_primitive_crt_group_le
#print axioms commonFrequency_primitive_crt_group_reordered_le

end

end ChenSections.MiddleRevised
