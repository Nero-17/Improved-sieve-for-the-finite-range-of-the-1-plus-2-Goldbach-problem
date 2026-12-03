import SwitchedLongPaymentTotal
import SwitchedRadialScale

namespace UnifiedSievePilot

open Real Finset Set

noncomputable section

/-- The actual admissible short primes for the normalized principal long sum. -/
def switchedPilotPhysicalShorts (length : ℝ) : Finset ℕ :=
  switchedRadialShortIndices.filter (fun q : ℕ => (3 / 32) * length < log (q : ℝ))

/-- The switched principal after the true Selberg normalization and the
short collision factors have been inserted. -/
def switchedPilotPhysicalLongPrincipal (N : ℕ) : ℝ :=
  let length := log (N : ℝ)
  let radius := ⌊switchedRadius length⌋₊
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  (∑ q ∈ switchedPilotPhysicalShorts length,
    switchedCollisionFactor radius q * switchedPilotLongAtom length (log (q : ℝ)) / (q : ℝ)) / mass

/-- The signed radial calculation, the actual long-window discrepancy, and
the actual short collision refund in the same physical normalization. -/
theorem switchedPilot_physicalLongPrincipal_le {N : ℕ}
    (lengthLower : 46.43 ≤ log (N : ℝ)) (lengthUpper : log (N : ℝ) ≤ 46.67)
    (finiteTheta : SwitchedLongFiniteTheta) (analyticTheta : SwitchedLongHighTheta)
    (finiteTail : ∀ x : ℝ, 4617 ≤ x → x < 15100000 →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
        (switchedRadialFiniteTailHeight x : ℝ) / switchedRadialTick)
    (radialCertificate : switchedRadialBeforeCutoff ≤ 0.24175) :
    (((N : ℝ) / 6) * ordinaryHeadVolume N) * switchedPilotPhysicalLongPrincipal N ≤
      (0.210727 + 0.001242 + 0.000599) *
        (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N) := by
  let length := log (N : ℝ)
  let radius := ⌊switchedRadius length⌋₊
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  let tail := switchedAllActiveTailVolume N
  let shortPrimes := switchedPilotPhysicalShorts length
  have before (q : ℕ) (member : q ∈ shortPrimes) : q ∈ switchedRadialShortIndices :=
    (Finset.mem_filter.mp member).1
  have prime (q : ℕ) (member : q ∈ shortPrimes) : q.Prime :=
    (Finset.mem_filter.mp (before q member)).2.1
  have above (q : ℕ) (member : q ∈ shortPrimes) :
      exp ((3 / 32 : ℝ) * length) < (q : ℝ) :=
    (lt_log_iff_exp_lt (Nat.cast_pos.mpr (prime q member).pos)).mp (Finset.mem_filter.mp member).2
  have subset : shortPrimes ⊆ switchedRadialShortIndices.filter (fun q : ℕ =>
      log (q : ℝ) ∈ Icc switchedRadialShortStart switchedRadialShortEnd) := by
    intro q member
    have cutoffBound : (3 / 32 : ℝ) * 46.43 ≤ (3 / 32) * length :=
      mul_le_mul_of_nonneg_left lengthLower (by norm_num)
    have qLower : switchedRadialShortStart ≤ log (q : ℝ) :=
      cutoffBound.trans (Finset.mem_filter.mp member).2.le
    have qFloor : q ≤ ⌊exp switchedRadialShortEnd⌋₊ := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp (before q member)).1
      omega
    have qPos : (0 : ℝ) < q := Nat.cast_pos.mpr (prime q member).pos
    have qUpper := (log_le_iff_le_exp qPos).mpr ((Nat.le_floor_iff (exp_pos _).le).mp qFloor)
    exact Finset.mem_filter.mpr ⟨before q member, qLower, qUpper⟩
  have radiusLower : 689 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos length).le).mpr
    (switched_pilot_geometry lengthLower lengthUpper).1.le
  have massLower : 2.14905 ≤ mass := (switchedPilot_divisorMass_lower radiusLower).le
  have massPos : 0 < mass := by linarith only [massLower]
  have tailLower : 0.52698 ≤ switchedAllActiveTailVolume N :=
    (by norm_num : (0.52698 : ℝ) ≤ 0.52698352).trans (switchedRadialTailVolume_lower lengthLower lengthUpper)
  have tailPos : 0 < tail := by change 0 < switchedAllActiveTailVolume N; linarith only [tailLower]
  have normalizationBound : 1 / (mass * tail) ≤ (0.883 : ℝ) := by
    have product := mul_le_mul massLower tailLower (by norm_num) massPos.le
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2.14905 * 0.52698) product).trans
      (by norm_num)
  have payments := switchedPilot_longPaymentTotal_le (normalizer := 1 / (mass * tail))
    lengthLower lengthUpper (by positivity) normalizationBound
    finiteTheta analyticTheta finiteTail shortPrimes subset prime above
  let head := ((N : ℝ) / 6) * ordinaryHeadVolume N
  have headNonneg : 0 ≤ head := by
    unfold head ordinaryHeadVolume
    apply mul_nonneg (by positivity) (Finset.prod_nonneg ?_)
    intro p member
    have odd : 2 < p := ((mem_ordinaryHeadPrimes_iff p).mp member).1
    have large : (2 : ℝ) < p := by exact_mod_cast odd
    by_cases divides : p ∣ N
    · simp [ordinaryLocalDensity, odd, divides]
    · simp only [ordinaryLocalDensity, odd, divides, and_false, not_false_eq_true, and_self,
        if_true, if_false, rootPrimeDensity]
      have bound := (div_le_iff₀ (show (0 : ℝ) < (p : ℝ) - 1 by linarith)).mpr
        (show (1 : ℝ) ≤ 1 * ((p : ℝ) - 1) by linarith)
      linarith only [bound]
  have radialBound := switchedRadialPrincipal_le_physicalScale lengthLower lengthUpper massLower radialCertificate
  have split :
      (∑ q ∈ shortPrimes,
        (switchedCollisionFactor radius q * switchedPilotLongAtom length (log (q : ℝ)) -
          switchedRadialFrozenKernel length (log (q : ℝ))) / (q : ℝ)) =
        mass * switchedPilotPhysicalLongPrincipal N - switchedRadialPrincipal length := by
    simp_rw [sub_div, Finset.sum_sub_distrib]
    congr 1
    · dsimp only [switchedPilotPhysicalLongPrincipal]
      rw [mul_div_cancel₀ _ massPos.ne']
    · unfold switchedRadialPrincipal
      apply Finset.sum_congr rfl
      intro q _
      ring
  change (1 / (mass * tail)) * (∑ q ∈ shortPrimes,
    (switchedCollisionFactor radius q * switchedPilotLongAtom length (log (q : ℝ)) -
      switchedRadialFrozenKernel length (log (q : ℝ))) / (q : ℝ)) ≤ _ at payments
  rw [split] at payments
  have paymentBound : switchedPilotPhysicalLongPrincipal N - switchedRadialPrincipal length / mass ≤
      (0.001242 + 0.000599) * tail := by
    rw [one_div_mul_eq_div] at payments
    have estimate := (div_le_iff₀ (mul_pos massPos tailPos)).mp payments
    have lhs : mass * (switchedPilotPhysicalLongPrincipal N - switchedRadialPrincipal length / mass) =
        mass * switchedPilotPhysicalLongPrincipal N - switchedRadialPrincipal length := by
      field_simp [massPos.ne']
    have scaled : mass * (switchedPilotPhysicalLongPrincipal N - switchedRadialPrincipal length / mass) ≤
        mass * ((0.001242 + 0.000599) * tail) := by
      rw [lhs]
      convert estimate using 1 <;> ring
    by_contra! opposite
    exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_left opposite massPos)
  have physicalPayments := mul_le_mul_of_nonneg_left paymentBound headNonneg
  change head * (switchedRadialPrincipal length / mass) ≤ 0.210727 * (head * tail) at radialBound
  change head * switchedPilotPhysicalLongPrincipal N ≤ (0.210727 + 0.001242 + 0.000599) * (head * tail)
  linarith only [radialBound, physicalPayments]

#print axioms switchedPilot_physicalLongPrincipal_le

end

end UnifiedSievePilot
