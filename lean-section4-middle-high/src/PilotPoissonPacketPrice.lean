import PilotPoissonPacket

namespace UnifiedSievePilot

open Finset Real ChenSections.PrimitiveCharacters
open scoped Classical

noncomputable section

def pilotPoissonPacketMass (first second selected : Finset ℕ) : ℝ :=
  switchedDivisorWeight ((first ∩ second) \ selected) *
    ∏ p ∈ selected, (((p : ℝ) - 3) / ((p : ℝ) - 2))

def pilotPoissonPacketBandPrice (length : ℝ) (modulus : ℕ) (upperBand : Bool) (k : ℝ) : ℝ :=
  sqrt ((pilotPoissonShortHarmonicCap upperBand + pilotPoissonShortPairCap length upperBand *
    ∏ p ∈ modulus.primeFactors, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) *
    switchedSpectralFourth k (log (modulus : ℝ)) (pilotPoissonSlopeCap upperBand)
      (pilotPoissonInterceptCap upperBand) (pilotPoissonMassCap upperBand)
      (pilotPoissonChargeCap upperBand))

private theorem packet_series_le [ChenSections.GeneralizedRiemannHypothesis] {f N : ℕ}
    [NeZero f] (fLarge : 1 < f) (squarefree : Squarefree f) (odd : Odd f)
    (NPositive : 0 < N) (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (upperBand : Bool) (principal : Finset ℕ) {k : ℝ} (kPos : 0 < k) (kSmall : 3 * k < 1) :
    ‖pilotPoissonPacketBandSeries N f (by linarith) upperBand principal‖ ≤
      sqrt (N : ℝ) * ((1 + 4 / sqrt 3) / 13) * ((primitiveFamily f).card : ℝ) *
        pilotPoissonPacketBandPrice (log (N : ℝ)) f upperBand k := by
  have totientPos : (0 : ℝ) < f.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos f))
  have estimate := pilotPoissonSample_chernoff_le fLarge squarefree odd NPositive upperBand principal
    left right le_rfl kPos kSmall
  dsimp only at estimate
  have family := (div_le_iff₀ totientPos).mp estimate
  unfold pilotPoissonPacketBandSeries
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun χ _ => ?_)).trans (family.trans_eq ?_)
  · rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  · unfold pilotPoissonPacketBandPrice
    rw [← pilotPoissonPrimitiveFamilyDensity squarefree]
    field_simp [totientPos.ne']

private theorem packet_active_properties {N radius : ℕ} {first second head selected : Finset ℕ}
    (eligible : first ∪ second ⊆ switchedEligiblePrimes radius)
    (headSubset : head ⊆ switchedActiveHead N) (selection : selected ⊆ first ∩ second)
    (nondiagonal : ¬ (second = first ∧ head = ∅ ∧ selected = ∅)) :
    let active := head ∪ (selected ∪ ((first \ second) ∪ (second \ first)))
    let modulus := ∏ p ∈ active, p
    1 < modulus ∧ Odd modulus ∧ Squarefree modulus := by
  intro active modulus
  have tailEligible (p : ℕ) (member : p ∈ selected ∪ ((first \ second) ∪ (second \ first))) :
      p ∈ switchedEligiblePrimes radius := by
    apply eligible
    rcases mem_union.mp member with chosen | diff
    · exact mem_union_left _ (mem_inter.mp (selection chosen)).1
    · exact (mem_union.mp diff).elim (fun h => mem_union_left _ (mem_sdiff.mp h).1)
        (fun h => mem_union_right _ (mem_sdiff.mp h).1)
  have primeSpec (p : ℕ) (member : p ∈ active) : 2 < p ∧ p.Prime := by
    rcases mem_union.mp member with headMember | tailMember
    · obtain ⟨large, _, prime⟩ :=
        (mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp (headSubset headMember)).1
      exact ⟨large, prime⟩
    · obtain ⟨large, _, prime⟩ := switchedEligiblePrimes_spec (tailEligible p tailMember)
      exact ⟨by omega, prime⟩
  have nonempty : active.Nonempty := by
    by_contra absent
    have empty := Finset.not_nonempty_iff_eq_empty.mp absent
    have noHead : head = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro p hp
      exact Finset.notMem_empty p (empty ▸ mem_union_left _ hp : p ∈ (∅ : Finset ℕ))
    have noSelected : selected = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro p hp
      exact Finset.notMem_empty p (empty ▸ mem_union_right head (mem_union_left _ hp) :
        p ∈ (∅ : Finset ℕ))
    have equal : second = first := by
      ext p
      constructor
      · intro hp
        by_contra hf
        have inActive : p ∈ active :=
          mem_union_right head (mem_union_right selected (mem_union_right _ (mem_sdiff.mpr ⟨hp,hf⟩)))
        exact Finset.notMem_empty p (empty ▸ inActive)
      · intro hp
        by_contra hs
        have inActive : p ∈ active :=
          mem_union_right head (mem_union_right selected (mem_union_left _ (mem_sdiff.mpr ⟨hp,hs⟩)))
        exact Finset.notMem_empty p (empty ▸ inActive)
    exact nondiagonal ⟨equal,noHead,noSelected⟩
  have pos : 0 < modulus := prod_pos fun p member => (primeSpec p member).2.pos
  obtain ⟨p, member⟩ := nonempty
  have divisor : p ∣ modulus := Finset.dvd_prod_of_mem (fun p : ℕ => p) member
  have oddFactors : ∀ q ∈ active, Odd q := fun q mem =>
    (primeSpec q mem).2.odd_of_ne_two (by have := (primeSpec q mem).1; omega)
  have allOdd (support : Finset ℕ) (each : ∀ p ∈ support, Odd p) : Odd (∏ p ∈ support, p) := by
    induction support using Finset.induction_on with
    | empty => simp
    | @insert p rest outside previous =>
      rw [Finset.prod_insert outside]
      exact (each p (mem_insert_self _ _)).mul (previous fun q member => each q (mem_insert_of_mem member))
  have oddProduct : Odd modulus := allOdd active oddFactors
  exact ⟨(by have := (primeSpec p member).1; omega : 1 < p).trans_le (Nat.le_of_dvd pos divisor),
    oddProduct, ChenSections.SharedWindows.squarefree_prime_product active (fun q h => (primeSpec q h).2)⟩

private theorem packet_abs_factor {radius : ℕ} {first second head selected : Finset ℕ}
    (eligible : first ∪ second ⊆ switchedEligiblePrimes radius)
    (selection : selected ⊆ first ∩ second)
    (headLarge : ∀ p ∈ head, 2 < p) :
    |(switchedDivisorWeight first * switchedDivisorWeight second) * switchedDivisorWeight head *
      (∏ p ∈ selected, (3 - (p : ℝ))) * (∏ p ∈ (first ∩ second) \ selected, ((p : ℝ) - 2))| =
      switchedDivisorWeight first * switchedDivisorWeight second * switchedDivisorWeight head *
      (∏ p ∈ (first ∩ second) \ selected, ((p : ℝ) - 2)) * (∏ p ∈ selected, ((p : ℝ) - 3)) := by
  have tailLarge (p : ℕ) (member : p ∈ first ∪ second) : (3 : ℝ) ≤ p := by
    have := (switchedEligiblePrimes_spec (eligible member)).1
    exact_mod_cast (show 3 ≤ p by omega)
  have primalNonnegative (points : Finset ℕ) (large : ∀ p ∈ points, 2 < p) :
      0 ≤ switchedDivisorWeight points := by
    unfold switchedDivisorWeight
    apply Finset.prod_nonneg
    intro p member
    have low : (2 : ℝ) < p := by exact_mod_cast large p member
    exact div_nonneg zero_le_one (by linarith)
  have nonnegFirst := primalNonnegative first (fun p member => by
    have := (switchedEligiblePrimes_spec (eligible (mem_union_left _ member))).1
    omega)
  have nonnegSecond := primalNonnegative second (fun p member => by
    have := (switchedEligiblePrimes_spec (eligible (mem_union_right _ member))).1
    omega)
  have nonnegHead := primalNonnegative head headLarge
  have nonnegPrincipal : 0 ≤ ∏ p ∈ (first ∩ second) \ selected, ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p member => by
      have := tailLarge p (mem_union_left _ (mem_inter.mp (mem_sdiff.mp member).1).1)
      linarith
  have selectedAbs : |∏ p ∈ selected, (3 - (p : ℝ))| = ∏ p ∈ selected, ((p : ℝ) - 3) := by
    rw [Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro p member
    have := tailLarge p (mem_union_left _ (mem_inter.mp (selection member)).1)
    rw [abs_of_nonpos (by linarith : 3 - (p : ℝ) ≤ 0)]
    ring
  simp only [abs_mul, abs_of_nonneg nonnegFirst, abs_of_nonneg nonnegSecond,
    abs_of_nonneg nonnegHead, abs_of_nonneg nonnegPrincipal, selectedAbs]
  ring

set_option maxHeartbeats 1800000 in
/-- Each actual nonprincipal packet is priced before grouping. The primitive
character count pays the head and the two exclusive coordinate weights. -/
theorem pilotPoissonPhysicalPacket_norm_le [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67) (NPositive : 0 < N)
    {first second head selected : Finset ℕ}
    (eligible : first ∪ second ⊆ switchedEligiblePrimes ⌊switchedRadius (log (N : ℝ))⌋₊)
    (headSubset : head ⊆ switchedActiveHead N) (selection : selected ⊆ first ∩ second)
    (nondiagonal : ¬ (second = first ∧ head = ∅ ∧ selected = ∅))
    {k : ℝ} (kPos : 0 < k) (kSmall : 3 * k < 1) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let active := head ∪ (selected ∪ ((first \ second) ∪ (second \ first)))
    let modulus := ∏ p ∈ active, p
    let total := switchedDivisorMass (switchedEligiblePrimes radius) radius
    ‖switchedCorePacketTerm N radius (pilotPoissonPacketProfileWeight N) first second head selected‖ ≤
      (length / 4 * total⁻¹ ^ 2 * sqrt (N : ℝ) * ((1 + 4 / sqrt 3) / 13)) *
        pilotPoissonPacketMass first second selected *
        (pilotPoissonCollisionScale false * pilotPoissonPacketBandPrice length modulus false k +
          pilotPoissonCollisionScale true * pilotPoissonPacketBandPrice length modulus true k) := by
  intro length radius active modulus total
  have positive : 0 < length := by dsimp [length]; linarith
  let principal := (first ∩ second) \ selected
  let multiplier := length / 4 * total⁻¹ ^ 2
  let coefficient := (switchedDivisorWeight first * switchedDivisorWeight second) *
    switchedDivisorWeight head * (∏ p ∈ selected, (3 - (p : ℝ))) *
      (∏ p ∈ principal, ((p : ℝ) - 2))
  have zeroBelow : 0 ≤ (length / 4 * total⁻¹ ^ 2 * sqrt (N : ℝ) * ((1 + 4 / sqrt 3) / 13)) *
      pilotPoissonPacketMass first second selected *
        (pilotPoissonCollisionScale false * pilotPoissonPacketBandPrice length modulus false k +
          pilotPoissonCollisionScale true * pilotPoissonPacketBandPrice length modulus true k) := by
    have mass : 0 ≤ pilotPoissonPacketMass first second selected := by
      unfold pilotPoissonPacketMass switchedDivisorWeight
      apply mul_nonneg
      · apply prod_nonneg
        intro p member
        have low := (switchedEligiblePrimes_spec (eligible (mem_union_left _
          (mem_inter.mp (mem_sdiff.mp member).1).1))).1
        have : (11 : ℝ) ≤ p := by exact_mod_cast low
        exact div_nonneg zero_le_one (by linarith)
      · apply prod_nonneg
        intro p member
        have low := (switchedEligiblePrimes_spec (eligible (mem_union_left _ (mem_inter.mp
          (selection member)).1))).1
        have : (11 : ℝ) ≤ p := by exact_mod_cast low
        exact div_nonneg (by linarith) (by linarith)
    have first := (pilotPoissonCollisionScale_pos false).le
    have second := (pilotPoissonCollisionScale_pos true).le
    unfold pilotPoissonPacketBandPrice
    positivity
  by_cases noMissing : ∀ p ∈ selected ∪ ((first \ second) ∪ (second \ first)),
      p ∉ switchedMissingPrimes N radius
  · obtain ⟨large, odd, squarefree⟩ := packet_active_properties eligible headSubset selection nondiagonal
    have modulusLarge : 1 < modulus := large
    letI : NeZero modulus := ⟨(Nat.zero_lt_of_lt modulusLarge).ne'⟩
    have equality := pilotPoissonPhysicalPacket_eq_bands left right NPositive first second head selected noMissing
    rw [equality]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    have factor (upperBand : Bool) : 0 ≤ pilotPoissonCollisionScale upperBand :=
      (pilotPoissonCollisionScale_pos upperBand).le
    have series (upperBand : Bool) := packet_series_le (f := modulus) modulusLarge squarefree odd
      NPositive left right upperBand principal kPos kSmall
    let seriesSum := Complex.ofReal (pilotPoissonCollisionScale false) *
            pilotPoissonPacketBandSeries N modulus positive false principal +
          Complex.ofReal (pilotPoissonCollisionScale true) *
            pilotPoissonPacketBandSeries N modulus positive true principal
    have seriesBound : ‖seriesSum‖ ≤
        sqrt (N : ℝ) * ((1 + 4 / sqrt 3) / 13) * ((primitiveFamily modulus).card : ℝ) *
          (pilotPoissonCollisionScale false * pilotPoissonPacketBandPrice length modulus false k +
            pilotPoissonCollisionScale true * pilotPoissonPacketBandPrice length modulus true k) := by
      unfold seriesSum
      apply (norm_add_le _ _).trans
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (factor _)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (series false) (factor false))
        (mul_le_mul_of_nonneg_left (series true) (factor true))).trans_eq (by ring)
    change _ * ‖seriesSum‖ ≤ _
    have hlength : 0 ≤ length / 4 * total⁻¹ ^ 2 := by positivity
    have absCoeff := packet_abs_factor eligible selection (fun p member =>
      ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp (headSubset member)).1).1)
    have exactMass := switchedHeadedPacket_mass_eq eligible selection headSubset
    change _ * ((primitiveFamily modulus).card : ℝ) = pilotPoissonPacketMass first second selected at exactMass
    have scaleIdentity : |length / 4 * total⁻¹ ^ 2 *
        (switchedDivisorWeight first * switchedDivisorWeight second) * switchedDivisorWeight head *
        (∏ p ∈ selected, (3 - (p : ℝ))) * (∏ p ∈ principal, ((p : ℝ) - 2))| =
          multiplier * |coefficient| := by
      calc
        _ = |multiplier * coefficient| := congrArg abs (by unfold multiplier coefficient; ring)
        _ = _ := by rw [abs_mul, abs_of_nonneg hlength]
    simp only [abs_mul, abs_pow] at scaleIdentity
    rw [scaleIdentity]
    apply (mul_le_mul_of_nonneg_left seriesBound (mul_nonneg hlength (abs_nonneg _))).trans_eq
    unfold coefficient
    rw [absCoeff]
    calc
      _ = (multiplier * sqrt (N : ℝ) * ((1 + 4 / sqrt 3) / 13)) *
          ((switchedDivisorWeight first * switchedDivisorWeight second * switchedDivisorWeight head *
            (∏ p ∈ principal, ((p : ℝ) - 2)) *
            (∏ p ∈ selected, ((p : ℝ) - 3))) * ((primitiveFamily modulus).card : ℝ)) *
          (pilotPoissonCollisionScale false * pilotPoissonPacketBandPrice length modulus false k +
            pilotPoissonCollisionScale true * pilotPoissonPacketBandPrice length modulus true k) := by
        dsimp only [principal]
        ring
      _ = _ := by rw [exactMass]
  · have zero : switchedCorePacketTerm N radius (pilotPoissonPacketProfileWeight N)
        first second head selected = 0 := by
      unfold switchedCorePacketTerm
      simp only [switchedHeadedPacketValue, if_neg noMissing, mul_zero, Finset.sum_const_zero]
    rw [zero, norm_zero]
    exact zeroBelow

#print axioms pilotPoissonPhysicalPacket_norm_le

end

end UnifiedSievePilot
