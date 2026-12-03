import PilotRosserCertificateBounds
import RosserSandwich

namespace UnifiedSievePilot

noncomputable section

def rootPrimeDensity (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

private def rootContinuationMass (label : ℕ → ℝ) (level : ℝ) (selected : List ℕ)
    (word : RootWord) : ℝ := by
  classical
  exact if ordinaryRosserPassesFrom .lower label level (selected.length + 1)
      (selected.map label).sum (word.selected.map RootCorner.prime) then
    (if word.selected.length % 2 = 0 then (word.omittedWeight : ℝ) else -(word.omittedWeight : ℝ))
  else 0

private theorem rootContinuation_take (label : ℕ → ℝ) (level : ℝ)
    (selected : List ℕ) (item : RootCorner) (word : RootWord) :
    rootContinuationMass label level selected ⟨item :: word.selected, word.omittedWeight⟩ =
      if selected.length % 2 = 0 ∨ actualLabelPass label level selected item.prime = true
      then -rootContinuationMass label level (item.prime :: selected) word else 0 := by
  classical
  have tested : OrdinaryParity.lower.tested (selected.length + 1) ↔
      ¬ selected.length % 2 = 0 := by
    unfold OrdinaryParity.tested
    omega
  have flipped : (word.selected.length + 1) % 2 = 0 ↔ ¬ word.selected.length % 2 = 0 := by
    omega
  simp only [rootContinuationMass, List.map_cons, List.length_cons, List.sum_cons,
    ordinaryRosserPassesFrom, tested, actualLabelPass, decide_eq_true_eq, flipped]
  rw [add_comm (label item.prime)]
  by_cases previousEven : selected.length % 2 = 0 <;>
    by_cases passes : (selected.map label).sum + 3 * label item.prime < level <;>
    by_cases wordEven : word.selected.length % 2 = 0 <;>
    simp [previousEven, passes, wordEven] <;> split <;> simp_all

private theorem rootContinuation_skip (label : ℕ → ℝ) (level : ℝ)
    (selected : List ℕ) (item : RootCorner) (word : RootWord) (primeLarge : 1 ≤ item.prime) :
    rootContinuationMass label level selected
        ⟨word.selected, (item.prime - 1) * word.omittedWeight⟩ =
      ((item.prime : ℝ) - 1) * rootContinuationMass label level selected word := by
  classical
  unfold rootContinuationMass
  simp only [Nat.cast_mul, Nat.cast_sub primeLarge, Nat.cast_one]
  split <;> simp_all [mul_neg]

private theorem rootSum_scale {α : Type} (constant : ℝ) (terms : List α)
    (value : α → ℝ) :
    (terms.map fun term => constant * value term).sum = constant * (terms.map value).sum := by
  induction terms with
  | nil => simp
  | cons head tail ih => simp [ih, mul_add]

private theorem rootSum_take {α : Type} (condition : Prop) [Decidable condition]
    (terms : List α) (value : α → ℝ) :
    (terms.map fun term => if condition then -value term else 0).sum =
      if condition then -(terms.map value).sum else 0 := by
  by_cases accepted : condition
  · simp only [accepted, ite_eq_left]
    simpa using rootSum_scale (-1) terms value
  · induction terms with
    | nil => simp [accepted]
    | cons head tail ih => simp [accepted]

private theorem rootMass_odd_even (label : ℕ → ℝ) (level : ℝ)
    (rows : List RootCorner) (large : ∀ item ∈ rows, 1 < item.prime) (selected : List ℕ) :
    ((rootWords rows).map (rootContinuationMass label level selected)).sum =
      (rootPrimeProduct (rows.map RootCorner.prime) : ℝ) *
        (if selected.length % 2 = 0 then
          (rosserMass rootPrimeDensity (actualLabelPass label level) (rows.map RootCorner.prime) selected).2
         else
          (rosserMass rootPrimeDensity (actualLabelPass label level) (rows.map RootCorner.prime) selected).1) := by
  classical
  induction rows generalizing selected with
  | nil => by_cases even : selected.length % 2 = 0 <;>
      simp [rootPrimeProduct, rootWords, rootContinuationMass, ordinaryRosserPassesFrom, rosserMass, even]
  | cons item rest ih =>
    have itemLarge := large item (by simp)
    have restLarge : ∀ entry ∈ rest, 1 < entry.prime :=
      fun entry member => large entry (List.mem_cons_of_mem _ member)
    have castPrime : (1 : ℝ) < (item.prime : ℝ) := by exact_mod_cast itemLarge
    have primeNe := (sub_pos.mpr castPrime).ne'
    have selectedOpposite : (item.prime :: selected).length % 2 = 0 ↔
        ¬ selected.length % 2 = 0 := by
      simp only [List.length_cons]
      omega
    simp only [rootWords, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      rootContinuation_skip label level selected item _ itemLarge.le, rootContinuation_take,
      rootSum_scale, rootSum_take, ih restLarge, selectedOpposite, List.map_cons,
      rootPrimeProduct, List.prod_cons, Nat.cast_mul, Nat.cast_sub itemLarge.le, Nat.cast_one,
      rosserMass, rootPrimeDensity]
    by_cases even : selected.length % 2 = 0 <;>
      by_cases tested : actualLabelPass label level selected item.prime = true <;>
      simp [even, tested] <;> field_simp [primeNe] <;> ring

private theorem rootCorners_primes (primes : List ℕ) (prior : ℕ) :
    (rootCorners primes prior).map RootCorner.prime = primes := by
  induction primes generalizing prior with
  | nil => rfl
  | cons p ps ih => simp [rootCorners, ih]

private theorem rootTail_euler (primes : List ℕ) (large : ∀ p ∈ primes, 2 < p) :
    sieveProduct rootPrimeDensity primes * (rootPrimeProduct primes : ℝ) =
      (rootVolumeNumerator primes : ℝ) := by
  induction primes with
  | nil => simp [sieveProduct, rootPrimeProduct, rootVolumeNumerator]
  | cons p ps ih =>
    have headLarge := large p (by simp)
    have allLarge : ∀ q ∈ ps, 2 < q := fun q member => large q (List.mem_cons_of_mem _ member)
    have castPrime : (2 : ℝ) < (p : ℝ) := by exact_mod_cast headLarge
    have positive : 0 < (p : ℝ) - 1 := by linarith
    rw [sieveProduct, show rootPrimeProduct (p :: ps) = (p - 1) * rootPrimeProduct ps by rfl,
      show rootVolumeNumerator (p :: ps) = (p - 2) * rootVolumeNumerator ps by rfl,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one,
      Nat.cast_sub headLarge.le, Nat.cast_ofNat, ← ih allLarge, rootPrimeDensity]
    field_simp [positive.ne']
    ring

private theorem rootPrimes_large {cap : ℕ} {p : ℕ} (member : p ∈ rootPrimes cap) : 2 < p := by
  have witness : 7 < p ∧ p.Prime := by simpa [rootPrimes] using (List.mem_filter.mp member).2
  omega

private theorem rootPrimeProduct_reverse (primes : List ℕ) :
    rootPrimeProduct primes.reverse = rootPrimeProduct primes := by
  simp [rootPrimeProduct, List.map_reverse, List.prod_reverse]

private theorem rootVolumeNumerator_reverse (primes : List ℕ) :
    rootVolumeNumerator primes.reverse = rootVolumeNumerator primes := by
  simp [rootVolumeNumerator, List.map_reverse, List.prod_reverse]

theorem rootTailEuler_mul_rootPrimeProduct (cap : ℕ) :
    sieveProduct rootPrimeDensity (rootPrimes cap).reverse * (rootPrimeProduct (rootPrimes cap) : ℝ) =
      (rootVolumeNumerator (rootPrimes cap) : ℝ) := by
  have large : ∀ prime ∈ (rootPrimes cap).reverse, 2 < prime :=
    fun _ member => rootPrimes_large (List.mem_reverse.mp member)
  simpa only [rootPrimeProduct_reverse, rootVolumeNumerator_reverse] using
    rootTail_euler (rootPrimes cap).reverse large

/-- The declarative finite certificate computes the descending lower Rosser
recursion at the same labels, divided by the ordinary Euler tail. -/
theorem rootNormalizedPrincipal_mul_euler (cap : ℕ) (label : ℕ → ℝ) :
    rootNormalizedPrincipal cap label *
      sieveProduct rootPrimeDensity (rootPrimes cap).reverse =
      (rosserMass rootPrimeDensity
        (actualLabelPass label ((19 : ℝ) * (32 * rootPrimeProduct (rootPrimes cap) : ℕ) / 40))
        (rootPrimes cap).reverse []).2 := by
  classical
  let primes := rootPrimes cap
  let rows := (rootCorners primes 1).reverse
  let denominator := 32 * rootPrimeProduct primes
  have listEq : rows.map RootCorner.prime = primes.reverse := by
    simp [rows, List.map_reverse, rootCorners_primes]
  have large : ∀ item ∈ rows, 1 < item.prime := by
    intro item member
    have mapped : item.prime ∈ primes.reverse := by rw [← listEq]; exact List.mem_map_of_mem member
    exact (rootPrimes_large (List.mem_reverse.mp mapped)).trans' (by decide)
  have tailLarge : ∀ p ∈ primes.reverse, 2 < p :=
    fun _ member => rootPrimes_large (List.mem_reverse.mp member)
  have positive : 0 < rootVolumeNumerator primes := by
    change 0 < (primes.map fun p => p - 2).prod
    exact List.prod_pos (by
      intro value member
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp member
      exact Nat.sub_pos_of_lt (rootPrimes_large mem))
  have volumeNe : (rootVolumeNumerator primes : ℝ) ≠ 0 := (Nat.cast_pos.mpr positive).ne'
  have euler := rootTail_euler primes.reverse tailLarge
  rw [rootPrimeProduct_reverse, rootVolumeNumerator_reverse] at euler
  change ((rootWords rows).map (rootContinuationMass label ((19 : ℝ) * denominator / 40) [])).sum /
      (rootVolumeNumerator primes : ℝ) * sieveProduct rootPrimeDensity primes.reverse = _
  rw [rootMass_odd_even label _ rows large [], listEq, rootPrimeProduct_reverse]
  let mass := (rosserMass rootPrimeDensity (actualLabelPass label ((19 : ℝ) * denominator / 40))
    primes.reverse []).2
  change ((rootPrimeProduct primes : ℝ) * mass) / (rootVolumeNumerator primes : ℝ) *
      sieveProduct rootPrimeDensity primes.reverse = mass
  calc
    _ = (sieveProduct rootPrimeDensity primes.reverse * (rootPrimeProduct primes : ℝ)) *
        mass / (rootVolumeNumerator primes : ℝ) := by ring
    _ = mass := by rw [euler, mul_comm]; exact mul_div_cancel_right₀ _ volumeNe

#print axioms rootNormalizedPrincipal_mul_euler
#print axioms rootTailEuler_mul_rootPrimeProduct

end

end UnifiedSievePilot
