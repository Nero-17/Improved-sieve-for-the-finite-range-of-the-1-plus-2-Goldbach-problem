import SprintCentralActualVolume
import OrdinaryDirectedLog
import RSBounds.PsiFinite.BaseCert

namespace UnifiedSievePilot

open Finset Real

/-- The certified sorted odd-prime prefix, including the integer endpoint. -/
def centralVolumePrimePrefix (endpoint : ℕ) : List ℕ :=
  PsiFinite.basePrimes.takeWhile (fun prime => decide (prime ≤ endpoint))

private theorem centralVolume_takeWhile_eq_filter (endpoint : ℕ) (primes : List ℕ)
    (sorted : primes.Pairwise (· < ·)) :
    primes.takeWhile (fun prime => decide (prime ≤ endpoint)) =
      primes.filter (fun prime => decide (prime ≤ endpoint)) := by
  induction primes with
  | nil => rfl
  | cons prime rest recurse =>
    obtain ⟨after, tailSorted⟩ := List.pairwise_cons.mp sorted
    by_cases before : prime ≤ endpoint
    · simp [before, recurse tailSorted]
    · have empty : rest.filter (fun q => decide (q ≤ endpoint)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q member
        have above : ¬q ≤ endpoint := fun bound => before ((after q member).le.trans bound)
        simp [above]
      simp [before, empty]

theorem centralVolumePrimePrefix_eq_filter (endpoint : ℕ) :
    centralVolumePrimePrefix endpoint = PsiFinite.basePrimes.filter (fun prime => decide (prime ≤ endpoint)) :=
  centralVolume_takeWhile_eq_filter endpoint _ PsiFinite.baseFacts.sorted

theorem centralVolumePrimePrefix_nodup (endpoint : ℕ) : (centralVolumePrimePrefix endpoint).Nodup := by
  rw [centralVolumePrimePrefix_eq_filter]
  exact (PsiFinite.baseFacts.sorted.imp (fun less => ne_of_lt less)).filter _

theorem centralVolumePrimePrefix_mem {endpoint prime : ℕ} (covered : endpoint * endpoint ≤ PsiFinite.baseCover) :
    prime ∈ centralVolumePrimePrefix endpoint ↔ prime.Prime ∧ 2 < prime ∧ prime ≤ endpoint := by
  rw [centralVolumePrimePrefix_eq_filter]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨present, upper⟩
    obtain ⟨primality, odd⟩ := PsiFinite.baseFacts.prime prime present
    have atLeastTwo := primality.two_le
    exact ⟨primality, by omega, upper⟩
  · rintro ⟨primality, oddLower, upper⟩
    have odd : prime % 2 = 1 := by
      rcases primality.eq_two_or_odd with two | odd
      · omega
      · exact odd
    exact ⟨PsiFinite.baseFacts.complete prime primality odd ((Nat.mul_le_mul upper upper).trans covered), upper⟩

theorem centralVolumePrimePrefix_set {endpoint : ℕ} (covered : endpoint * endpoint ≤ PsiFinite.baseCover) :
    (centralVolumePrimePrefix endpoint).toFinset = centralVolumePrimesBefore ((endpoint : ℝ) + 1) := by
  classical
  ext prime
  simp only [List.mem_toFinset, centralVolumePrimePrefix_mem covered, centralVolumePrimesBefore, mem_filter, mem_range]
  constructor
  · rintro ⟨primality, odd, upper⟩
    have below : (prime : ℝ) < (endpoint : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le upper
    exact ⟨(Nat.lt_ceil.mpr below).trans (Nat.lt_succ_self _), odd, primality, below⟩
  · rintro ⟨_, odd, primality, below⟩
    exact ⟨primality, odd, Nat.le_of_lt_succ (by exact_mod_cast below)⟩

def centralVolumeTickStep (ticks prime : ℕ) : ℕ := ticks * (prime - 2) / (prime - 1)

def centralVolumeTickScale : ℕ := 10 ^ 18

/-- Each rounded product is taken downwards, and the initial mass is one. -/
def centralVolumeClosedTicks (endpoint : ℕ) : ℕ :=
  (centralVolumePrimePrefix endpoint).foldl centralVolumeTickStep centralVolumeTickScale

noncomputable def centralVolumePrimeFactor (prime : ℕ) : ℝ :=
  ((prime : ℝ) - 2) / ((prime : ℝ) - 1)

private theorem centralVolumeTickStep_le (ticks : ℕ) {prime : ℕ} (large : 2 < prime) :
    (centralVolumeTickStep ticks prime : ℝ) ≤ (ticks : ℝ) * centralVolumePrimeFactor prime := by
  have oneBelow : 1 ≤ prime := by omega
  have twoBelow : 2 ≤ prime := by omega
  have realLower : (2 : ℝ) < prime := by exact_mod_cast large
  have denominator : 0 < (prime : ℝ) - 1 := by linarith only [realLower]
  have divided : centralVolumeTickStep ticks prime * (prime - 1) ≤ ticks * (prime - 2) :=
    Nat.div_mul_le_self _ _
  have casted : (centralVolumeTickStep ticks prime : ℝ) * ((prime : ℝ) - 1) ≤
      (ticks : ℝ) * ((prime : ℝ) - 2) := by
    have comparison : ((centralVolumeTickStep ticks prime * (prime - 1) : ℕ) : ℝ) ≤
      ((ticks * (prime - 2) : ℕ) : ℝ) := Nat.cast_le.mpr divided
    simpa only [Nat.cast_mul, Nat.cast_sub oneBelow, Nat.cast_sub twoBelow, Nat.cast_one, Nat.cast_ofNat] using comparison
  unfold centralVolumePrimeFactor
  rw [← mul_div_assoc]
  exact (le_div_iff₀ denominator).mpr casted

private theorem centralVolumeTickFold_le (primes : List ℕ) (ticks : ℕ)
    (large : ∀ prime ∈ primes, 2 < prime) :
    ((primes.foldl centralVolumeTickStep ticks : ℕ) : ℝ) ≤
      (ticks : ℝ) * (primes.map centralVolumePrimeFactor).prod := by
  induction primes generalizing ticks with
  | nil => simp
  | cons prime rest recurse =>
    have first := large prime (by simp)
    have restLarge : ∀ q ∈ rest, 2 < q := fun q member => large q (List.mem_cons_of_mem _ member)
    have remaining : 0 ≤ (rest.map centralVolumePrimeFactor).prod := by
      apply List.prod_nonneg
      intro factor member
      obtain ⟨q, present, rfl⟩ := List.mem_map.mp member
      have qLarge : (2 : ℝ) < q := by exact_mod_cast restLarge q present
      exact div_nonneg (by linarith only [qLarge]) (by linarith only [qLarge])
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    exact (recurse _ restLarge).trans ((mul_le_mul_of_nonneg_right
      (centralVolumeTickStep_le ticks first) remaining).trans_eq (mul_assoc _ _ _))

theorem centralVolumeClosedTicks_le {endpoint : ℕ} (covered : endpoint * endpoint ≤ PsiFinite.baseCover) :
    (centralVolumeClosedTicks endpoint : ℝ) / (centralVolumeTickScale : ℝ) ≤
      ordinaryPrimeVolumeBefore (endpoint : ℝ) := by
  let primes := centralVolumePrimePrefix endpoint
  let survival (prime : ℕ) := (1 : ℝ) - 1 / ((prime : ℝ) - 1)
  have large (prime : ℕ) (member : prime ∈ primes) :=
    ((centralVolumePrimePrefix_mem covered).mp member).2.1
  have product : (primes.map centralVolumePrimeFactor).prod =
      ordinaryPrimeVolumeBefore ((endpoint : ℝ) + 1) := by
    change _ = ∏ prime ∈ centralVolumePrimesBefore ((endpoint : ℝ) + 1), survival prime
    rw [← centralVolumePrimePrefix_set covered]
    rw [← List.prod_toFinset _ (centralVolumePrimePrefix_nodup endpoint)]
    apply prod_congr rfl
    intro prime member
    have realLower : (2 : ℝ) < prime := by exact_mod_cast large prime (List.mem_toFinset.mp member)
    unfold centralVolumePrimeFactor survival
    field_simp [show (prime : ℝ) - 1 ≠ 0 by linarith only [realLower]]
    <;> ring
  have scale : (0 : ℝ) < centralVolumeTickScale := by norm_num [centralVolumeTickScale]
  have closedLower : (centralVolumeClosedTicks endpoint : ℝ) / (centralVolumeTickScale : ℝ) ≤
      ordinaryPrimeVolumeBefore ((endpoint : ℝ) + 1) := by
    apply (div_le_iff₀ scale).mpr
    rw [← product, mul_comm]
    exact centralVolumeTickFold_le primes centralVolumeTickScale large
  exact closedLower.trans (centralOrdinaryVolume_antitone
    (show (endpoint : ℝ) ≤ (endpoint : ℝ) + 1 by linarith))

theorem centralVolumeCell_of_ticks {left right logTicks productTicks scale : ℕ}
    (covered : right * right ≤ PsiFinite.baseCover)
    (leftPositive : 1 ≤ left) (dyadic : 2 ^ scale ≤ left)
    (productCertified : productTicks ≤ centralVolumeClosedTicks right)
    (logCertified : (logTicks : ℚ) / 10 ^ 10 ≤ (ordinaryRationalLog left scale 16).1)
    (validated : (189 : ℚ) / 256 ≤
      ((productTicks : ℚ) / centralVolumeTickScale) * ((logTicks : ℚ) / 10 ^ 10))
    {point : ℝ} (inside : point ∈ Set.Icc (left : ℝ) (right : ℝ)) :
    (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore point * log point := by
  have realLog : (logTicks : ℝ) / 10 ^ 10 ≤ log (left : ℝ) := by
    have casting : (((logTicks : ℚ) / 10 ^ 10 : ℚ) : ℝ) ≤
        ((ordinaryRationalLog left scale 16).1 : ℝ) := Rat.cast_le.mpr logCertified
    push_cast at casting
    exact casting.trans (ordinaryRationalLog_sound dyadic 16).1
  have volume : (productTicks : ℝ) / (centralVolumeTickScale : ℝ) ≤ ordinaryPrimeVolumeBefore (right : ℝ) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr productCertified) (Nat.cast_nonneg _)).trans
      (centralVolumeClosedTicks_le covered)
  have check : (((189 : ℚ) / 256 : ℚ) : ℝ) ≤
      ((((productTicks : ℚ) / centralVolumeTickScale) * ((logTicks : ℚ) / 10 ^ 10) : ℚ) : ℝ) :=
    Rat.cast_le.mpr validated
  push_cast at check
  have threshold : (0.73828125 : ℝ) = (189 : ℝ) / 256 := by norm_num
  rw [← threshold] at check
  apply centralOrdinaryVolume_of_cell (by exact_mod_cast leftPositive) inside
  exact check.trans (mul_le_mul volume realLog (by positivity) (ordinaryPrimeVolumeBefore_pos _).le)

#print axioms centralVolumeClosedTicks_le
#print axioms centralVolumeCell_of_ticks

end UnifiedSievePilot
