import OrdinaryPrefix
import PilotRosserCertificate
import Mathlib.Tactic.FieldSimp

namespace UnifiedSievePilot

private def ordinaryFiniteVolume (bound : ℕ) : ℚ :=
  ((Finset.range bound).filter (fun p : ℕ => 2 < p ∧ p.Prime)).prod
    (fun p => 1 - 1 / ((p : ℚ) - 1))

private theorem ordinaryPrimeVolumeBefore_eq_finite {cutoff : ℝ} {cap : ℕ}
    (membership : ∀ p : ℕ, p.Prime → ((p : ℝ) < cutoff ↔ p < cap)) :
    ordinaryPrimeVolumeBefore cutoff = (ordinaryFiniteVolume cap : ℝ) := by
  classical
  have support :
      (Finset.range (⌈cutoff⌉₊ + 1)).filter
        (fun p : ℕ => 2 < p ∧ p.Prime ∧ (p : ℝ) < cutoff) =
      (Finset.range cap).filter (fun p : ℕ => 2 < p ∧ p.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, odd, prime, below⟩
      exact ⟨(membership p prime).mp below, odd, prime⟩
    · rintro ⟨below, odd, prime⟩
      have realBelow := (membership p prime).mpr below
      exact ⟨(Nat.lt_ceil.mpr realBelow).trans (Nat.lt_succ_self _), odd, prime, realBelow⟩
  unfold ordinaryPrimeVolumeBefore ordinaryFiniteVolume
  push_cast
  rw [support]

private theorem ordinaryFiniteVolume_natural (prime : ℕ) :
    ordinaryPrimeVolumeBefore (prime : ℝ) = (ordinaryFiniteVolume prime : ℝ) :=
  ordinaryPrimeVolumeBefore_eq_finite (fun _ _ => Nat.cast_lt)

noncomputable def ordinaryPilotRootCap (cutoff : ℝ) : ℕ :=
  if cutoff ≤ 79 then 73 else 79

theorem rootPrimes_toFinset_eq_ordinaryPrimePrefix (cap : ℕ) :
    (rootPrimes cap).toFinset = ordinaryPrimePrefix cap := by
  ext p
  simp [rootPrimes, ordinaryPrimePrefix]

theorem ordinaryPilotPhysicalDivisors_eq {number : ℕ}
    (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ))
    (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ)) :
    let length := Real.log (number : ℝ)
    let cutoff := Real.exp ((3 / 32 : ℝ) * length)
    let cap := ordinaryPilotRootCap cutoff
    ordinaryPhysicalDivisors length =
      (rootPrimes cap).toFinset.powerset.image (fun subset => subset.sort (· ≥ ·)) := by
  dsimp only
  let cutoff := Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))
  have bound := ordinaryPilot_primeCutoff left right
  have notPrime : cutoff ≠ 79 :=
    ordinaryPrimeCutoff_ne_prime numberPositive (by decide : Nat.Prime 79)
  rw [rootPrimes_toFinset_eq_ordinaryPrimePrefix]
  unfold ordinaryPhysicalDivisors
  change (ordinaryPrimePrefix ⌊cutoff⌋₊).powerset.image _ =
    (ordinaryPrimePrefix (ordinaryPilotRootCap cutoff)).powerset.image _
  rw [ordinaryPilot_realPrefix bound.1 bound.2]
  unfold ordinaryPilotRootCap
  by_cases below : cutoff < 79
  · rw [if_pos below, if_pos below.le]
  · rw [if_neg below, if_neg (fun atMost => notPrime (le_antisymm atMost (le_of_not_gt below)))]

private theorem ordinaryPilotSmallGap :
    ∀ p : Fin 79, 77 ≤ p.val → ¬ p.val.Prime := by decide +kernel

private theorem ordinaryPilotCutoffBelow79 {cutoff : ℝ} (lower : 77 ≤ cutoff) (upper : cutoff ≤ 79) :
    ordinaryPrimeVolumeBefore cutoff = (ordinaryFiniteVolume 79 : ℝ) := by
  apply ordinaryPrimeVolumeBefore_eq_finite
  intro p prime
  constructor
  · intro below
    exact_mod_cast below.trans_le upper
  · intro below
    have strict : p < 77 := by
      by_contra! tooHigh
      exact ordinaryPilotSmallGap ⟨p, below⟩ tooHigh prime
    exact (show (p : ℝ) < 77 by exact_mod_cast strict).trans_le lower

private theorem ordinaryPilotCutoffAbove79 {cutoff : ℝ} (lower : 79 < cutoff) (upper : cutoff < 80) :
    ordinaryPrimeVolumeBefore cutoff = (ordinaryFiniteVolume 80 : ℝ) := by
  apply ordinaryPrimeVolumeBefore_eq_finite
  intro p _
  constructor
  · intro below
    exact_mod_cast below.trans upper
  · intro below
    have last : p ≤ 79 := by omega
    exact (show (p : ℝ) ≤ 79 by exact_mod_cast last).trans_lt lower

def ordinaryFiniteVolumeData (bound : ℕ) : ℚ := ordinaryFiniteVolume bound

theorem ordinaryPilotCutoffVolumeBelow79 {cutoff : ℝ} (lower : 77 ≤ cutoff) (upper : cutoff ≤ 79) :
    ordinaryPrimeVolumeBefore cutoff = (ordinaryFiniteVolumeData 79 : ℝ) :=
  ordinaryPilotCutoffBelow79 lower upper

theorem ordinaryPilotCutoffVolumeAbove79 {cutoff : ℝ} (lower : 79 < cutoff) (upper : cutoff < 80) :
    ordinaryPrimeVolumeBefore cutoff = (ordinaryFiniteVolumeData 80 : ℝ) :=
  ordinaryPilotCutoffAbove79 lower upper

private def ordinaryPilotCornerCheck (cap bound : ℕ) (item : RootCorner) : Bool :=
  let denominator : ℚ := (32 * rootPrimeProduct (rootPrimes cap) : ℕ)
  let density : ℚ := ordinaryFiniteVolume item.prime
  let scaledVolume : ℚ := (3 / 32 : ℚ) * ordinaryFiniteVolume bound
  decide (2 < item.prime ∧
    (item.lower : ℚ) / denominator = scaledVolume / density ∧
    (item.upper : ℚ) / denominator =
      scaledVolume / (density * (1 - 1 / ((item.prime : ℚ) - 1))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem ordinaryPilotCorners73 :
    ((rootCorners (rootPrimes 73) 1).all (ordinaryPilotCornerCheck 73 79)) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem ordinaryPilotCorners79 :
    ((rootCorners (rootPrimes 79) 1).all (ordinaryPilotCornerCheck 79 80)) = true := by
  decide +kernel

private theorem ordinaryPilotCorner_exact {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (item : RootCorner)
    (member : item ∈ rootCorners
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))) 1) :
    let cutoff := Real.exp ((3 / 32 : ℝ) * length)
    let cap := ordinaryPilotRootCap cutoff
    let denominator : ℝ := (32 * rootPrimeProduct (rootPrimes cap) : ℕ)
    let scaledVolume := (3 / 32 : ℝ) * ordinaryPrimeVolumeBefore cutoff
    2 < item.prime ∧
      (item.lower : ℝ) / denominator = scaledVolume / ordinaryPrimeVolumeBefore (item.prime : ℝ) ∧
      (item.upper : ℝ) / denominator = scaledVolume /
        (ordinaryPrimeVolumeBefore (item.prime : ℝ) * (1 - 1 / ((item.prime : ℝ) - 1))) := by
  dsimp only
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let cap := ordinaryPilotRootCap cutoff
  let bound : ℕ := if cutoff ≤ 79 then 79 else 80
  have interval := ordinaryPilot_primeCutoff left right
  change item ∈ rootCorners (rootPrimes cap) 1 at member
  have checked : ordinaryPilotCornerCheck cap bound item = true := by
    by_cases below : cutoff ≤ 79
    · have cell : item ∈ rootCorners (rootPrimes 73) 1 := by
        simpa only [cap, ordinaryPilotRootCap, if_pos below] using member
      simpa only [cap, bound, ordinaryPilotRootCap, if_pos below] using
        (List.all_eq_true.mp ordinaryPilotCorners73 item cell)
    · have cell : item ∈ rootCorners (rootPrimes 79) 1 := by
        simpa only [cap, ordinaryPilotRootCap, if_neg below] using member
      simpa only [cap, bound, ordinaryPilotRootCap, if_neg below] using
        (List.all_eq_true.mp ordinaryPilotCorners79 item cell)
  unfold ordinaryPilotCornerCheck at checked
  obtain ⟨primeLarge, lowerExact, upperExact⟩ := of_decide_eq_true checked
  have volumeEq : ordinaryPrimeVolumeBefore cutoff = (ordinaryFiniteVolume bound : ℝ) := by
    by_cases below : cutoff ≤ 79
    · simpa only [bound, if_pos below] using ordinaryPilotCutoffBelow79 interval.1 below
    · simpa only [bound, if_neg below] using ordinaryPilotCutoffAbove79 (lt_of_not_ge below) interval.2
  have primeEq := ordinaryFiniteVolume_natural item.prime
  have lowerReal := congrArg (fun value : ℚ => (value : ℝ)) lowerExact
  have upperReal := congrArg (fun value : ℚ => (value : ℝ)) upperExact
  push_cast at lowerReal upperReal ⊢
  rw [← volumeEq, ← primeEq] at lowerReal upperReal
  exact ⟨primeLarge, lowerReal, upperReal⟩

/-- The integer corner labels are valid bounds for the normalized *actual*
random label of the same prime, uniformly on the pilot's closed log interval. -/
theorem ordinaryPilotRootCorner_bounds {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (sample : ℕ → ℝ) (item : RootCorner)
    (member : item ∈ rootCorners
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))) 1)
    (sampleLower : 0 ≤ sample item.prime) (sampleUpper : sample item.prime ≤ 1) :
    let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
    let denominator : ℝ := (32 * rootPrimeProduct (rootPrimes cap) : ℕ)
    (item.lower : ℝ) / denominator ≤ ordinaryPhysicalLabel length sample item.prime / length ∧
      ordinaryPhysicalLabel length sample item.prime / length ≤ (item.upper : ℝ) / denominator := by
  dsimp only
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let cap := ordinaryPilotRootCap cutoff
  obtain ⟨primeLarge, lowerReal, upperReal⟩ := ordinaryPilotCorner_exact left right item member
  have lengthPositive : 0 < length := (by norm_num : (0 : ℝ) < 4643 / 100).trans_le left
  have endpoints := ordinaryPhysicalLabel_between lengthPositive.le primeLarge sampleLower sampleUpper
  have divide (d : ℝ) :
      ((3 / 32 : ℝ) * length * ordinaryPrimeVolumeBefore cutoff / d) / length =
        (3 / 32 : ℝ) * ordinaryPrimeVolumeBefore cutoff / d := by
    by_cases zero : d = 0
    · simp [zero]
    · field_simp [zero, lengthPositive.ne']
  have lowerNormalized := div_le_div_of_nonneg_right endpoints.1 lengthPositive.le
  have upperNormalized := div_le_div_of_nonneg_right endpoints.2 lengthPositive.le
  change ((3 / 32 : ℝ) * length * ordinaryPrimeVolumeBefore cutoff / ordinaryPrimeVolumeBefore (item.prime : ℝ)) /
      length ≤ ordinaryPhysicalLabel length sample item.prime / length at lowerNormalized
  change ordinaryPhysicalLabel length sample item.prime / length ≤
    ((3 / 32 : ℝ) * length * ordinaryPrimeVolumeBefore cutoff /
      (ordinaryPrimeVolumeBefore (item.prime : ℝ) * (1 - 1 / ((item.prime : ℝ) - 1)))) /
      length at upperNormalized
  rw [divide] at lowerNormalized upperNormalized
  change (item.lower : ℝ) / ((32 * rootPrimeProduct (rootPrimes cap) : ℕ) : ℝ) ≤ _ ∧
    _ ≤ (item.upper : ℝ) / ((32 * rootPrimeProduct (rootPrimes cap) : ℕ) : ℝ)
  rw [lowerReal, upperReal]
  exact ⟨lowerNormalized, upperNormalized⟩

/-- The normalized physical label at a slab endpoint is the exact rational
corner base divided by its local coordinate factor. -/
theorem ordinaryPilotRootCorner_exactSlabLabel {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (sample : ℕ → ℝ) (item : RootCorner)
    (member : item ∈ rootCorners
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))) 1)
    (sampleUpper : sample item.prime ≤ 1) :
    let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
    let denominator : ℝ := (32 * rootPrimeProduct (rootPrimes cap) : ℕ)
    ordinaryPhysicalLabel length sample item.prime / length =
      ((item.lower : ℝ) / denominator) / (1 - sample item.prime / ((item.prime : ℝ) - 1)) := by
  dsimp only
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let cap := ordinaryPilotRootCap cutoff
  obtain ⟨primeLarge, lowerReal, _⟩ := ordinaryPilotCorner_exact left right item member
  have lengthPositive : 0 < length := (by norm_num : (0 : ℝ) < 4643 / 100).trans_le left
  have primeAboveTwo : (2 : ℝ) < item.prime := by exact_mod_cast primeLarge
  have localPositive : 0 < 1 - sample item.prime / ((item.prime : ℝ) - 1) := by
    exact sub_pos.mpr ((div_lt_one (by linarith only [primeAboveTwo])).mpr
      (by linarith only [primeAboveTwo, sampleUpper]))
  change ordinaryPhysicalLabel length sample item.prime / length =
    ((item.lower : ℝ) / ((32 * rootPrimeProduct (rootPrimes cap) : ℕ) : ℝ)) /
      (1 - sample item.prime / ((item.prime : ℝ) - 1))
  rw [lowerReal, ordinaryPhysicalLabel]
  field_simp [(ordinaryPrimeVolumeBefore_pos (item.prime : ℝ)).ne', localPositive.ne', lengthPositive.ne']

#print axioms ordinaryPilotRootCorner_bounds
#print axioms ordinaryPilotRootCorner_exactSlabLabel

end UnifiedSievePilot
