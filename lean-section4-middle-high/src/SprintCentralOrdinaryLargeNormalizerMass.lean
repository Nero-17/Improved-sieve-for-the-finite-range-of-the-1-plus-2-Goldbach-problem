import SprintChordSquare

namespace UnifiedSievePilot

open Finset Real

/-- A certificate keeps a subset of the support. The older rows need not be
factored again when either the radius or the prime cutoff increases. -/
def centralLargeNormalizerNewIndices (oldRadius oldCutoff newRadius newCutoff : ℕ) : Finset ℕ :=
  ((Ioc oldRadius newRadius).filter fun n =>
    decide (n.Coprime 30) && decide n.primeFactorsList.Nodup &&
      n.primeFactorsList.all (fun p => decide (p ≤ newCutoff))) ∪
  ((Ioc oldCutoff (min newCutoff oldRadius)).filter fun n =>
    decide (n.Coprime 30) && decide (n.primeFactorsList = [n]))

def centralLargeNormalizerReciprocalTicks (indices : Finset ℕ) : ℕ :=
  ∑ n ∈ indices, 10^9 / ∏ p ∈ n.primeFactors, (p - 2)

private theorem centralLargeNormalizer_mem_actual {n radius cutoff : ℕ}
    (bound : n ≤ radius) (squarefree : Squarefree n) (coprime : n.Coprime 30)
    (factorBound : ∀ p ∈ n.primeFactors, p ≤ cutoff) :
    n ∈ sprintChordSquareSupport (radius : ℝ) cutoff := by
  apply mem_filter.mpr
  simp only [Nat.floor_natCast]
  exact ⟨mem_range.mpr (Nat.lt_succ_iff.mpr bound), squarefree, coprime,
    fun p member => Nat.cast_le.mpr (factorBound p member)⟩

private theorem centralLargeNormalizer_new_subset {oldRadius oldCutoff radius cutoff : ℕ}
    (radiusOrder : oldRadius ≤ radius) :
    centralLargeNormalizerNewIndices oldRadius oldCutoff radius cutoff ⊆
      sprintChordSquareSupport (radius : ℝ) cutoff := by
  intro n member
  unfold centralLargeNormalizerNewIndices at member
  rcases mem_union.mp member with born | newlyAdmitted
  · obtain ⟨bounds, compatible⟩ := mem_filter.mp born
    rcases mem_Ioc.mp bounds with ⟨after, below⟩
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at compatible
    have positive : 0 < n := zero_le.trans_lt after
    apply centralLargeNormalizer_mem_actual below
      ((Nat.squarefree_iff_nodup_primeFactorsList positive.ne').mpr compatible.1.2) compatible.1.1
    intro p factor
    apply compatible.2 p
    exact (Nat.mem_primeFactorsList positive.ne').mpr ⟨Nat.prime_of_mem_primeFactors factor,
      Nat.dvd_of_mem_primeFactors factor⟩
  · obtain ⟨bounds, compatible⟩ := mem_filter.mp newlyAdmitted
    have below := le_min_iff.mp (mem_Ioc.mp bounds).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at compatible
    have selfFactor : n ∈ n.primeFactorsList := by rw [compatible.2]; exact List.mem_cons_self ..
    have prime := Nat.prime_of_mem_primeFactorsList selfFactor
    apply centralLargeNormalizer_mem_actual (below.2.trans radiusOrder) prime.squarefree compatible.1
    simpa only [prime.primeFactors, mem_singleton, forall_eq] using below.1

private theorem centralLargeNormalizer_new_disjoint {oldRadius oldCutoff radius cutoff : ℕ} :
    Disjoint (sprintChordSquareSupport (oldRadius : ℝ) oldCutoff)
      (centralLargeNormalizerNewIndices oldRadius oldCutoff radius cutoff) := by
  apply disjoint_left.mpr
  intro n before new
  obtain ⟨bounded, _, _, factors⟩ := mem_filter.mp before
  simp only [Nat.floor_natCast, mem_range, Nat.lt_succ_iff] at bounded
  unfold centralLargeNormalizerNewIndices at new
  rcases mem_union.mp new with born | newlyAdmitted
  · exact not_lt_of_ge bounded (mem_Ioc.mp (mem_filter.mp born).1).1
  · obtain ⟨bounds, compatible⟩ := mem_filter.mp newlyAdmitted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at compatible
    have selfFactor : n ∈ n.primeFactorsList := by rw [compatible.2]; exact List.mem_cons_self ..
    have prime := Nat.prime_of_mem_primeFactorsList selfFactor
    have self : n ∈ n.primeFactors := by rw [prime.primeFactors]; exact mem_singleton_self _
    exact not_lt_of_ge (Nat.cast_le.mp (factors n self)) (mem_Ioc.mp bounds).1

/-- A directed finite state, supported by an actual subset of the square. -/
def CentralLargeNormalizerState (radius cutoff ticks count : ℕ) : Prop :=
  ∃ included : Finset ℕ, included ⊆ sprintChordSquareSupport (radius : ℝ) cutoff ∧
    ticks = centralLargeNormalizerReciprocalTicks included ∧ count = included.card

theorem centralLargeNormalizerState_empty : CentralLargeNormalizerState 0 0 0 0 :=
  ⟨∅, empty_subset _, by simp [centralLargeNormalizerReciprocalTicks], by simp⟩

theorem centralLargeNormalizerState_extend {oldRadius oldCutoff oldTicks oldCount radius cutoff ticks count : ℕ}
    (old : CentralLargeNormalizerState oldRadius oldCutoff oldTicks oldCount)
    (radiusOrder : oldRadius ≤ radius) (cutoffOrder : oldCutoff ≤ cutoff)
    (ticksExact : ticks = oldTicks + centralLargeNormalizerReciprocalTicks
      (centralLargeNormalizerNewIndices oldRadius oldCutoff radius cutoff))
    (countExact : count = oldCount + (centralLargeNormalizerNewIndices oldRadius oldCutoff radius cutoff).card) :
    CentralLargeNormalizerState radius cutoff ticks count := by
  obtain ⟨included, subset, oldTicksExact, oldCountExact⟩ := old
  let new := centralLargeNormalizerNewIndices oldRadius oldCutoff radius cutoff
  have disjoint : Disjoint included new := centralLargeNormalizer_new_disjoint.mono_left subset
  refine ⟨included ∪ new, union_subset (subset.trans (sprintChordSquareSupport_mono
    (Nat.cast_le.mpr radiusOrder) (Nat.cast_le.mpr cutoffOrder))) (centralLargeNormalizer_new_subset radiusOrder), ?_, ?_⟩
  · rw [ticksExact, oldTicksExact]
    change centralLargeNormalizerReciprocalTicks included + centralLargeNormalizerReciprocalTicks new = _
    simp only [centralLargeNormalizerReciprocalTicks, sum_union disjoint]
  · rw [countExact, oldCountExact, card_union_of_disjoint disjoint]

theorem centralLargeNormalizerState_bound {radius cutoff ticks count : ℕ}
    (state : CentralLargeNormalizerState radius cutoff ticks count) (positive : 0 < radius) :
    ((ticks : ℝ) / 10^9) - (count : ℝ) / radius ≤ sprintChordSquareNormalizer (radius : ℝ) cutoff := by
  obtain ⟨included, subset, exactTicks, exactCount⟩ := state
  have rounded : (ticks : ℝ) / 10^9 ≤ ∑ n ∈ included, 1 / sprintChordSquareFactor n := by
    rw [exactTicks, centralLargeNormalizerReciprocalTicks, Nat.cast_sum, sum_div]
    apply sum_le_sum
    intro n _
    have casted : ((∏ p ∈ n.primeFactors, (p - 2) : ℕ) : ℝ) = sprintChordSquareFactor n := by
      unfold sprintChordSquareFactor
      rw [Nat.cast_prod]
      exact prod_congr rfl fun p member => Nat.cast_sub (Nat.prime_of_mem_primeFactors member).two_le
    have floorBound := Nat.cast_div_le (m := 10^9) (n := ∏ p ∈ n.primeFactors, (p - 2)) (α := ℝ)
    rw [casted] at floorBound
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10^9)).mpr
    simpa only [Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div, one_mul] using floorBound
  calc
    _ ≤ (∑ n ∈ included, 1 / sprintChordSquareFactor n) - (count : ℝ) / radius :=
      sub_le_sub_right rounded _
    _ = ∑ n ∈ included, sprintChordSquareCoefficient (radius : ℝ) n := by
      simp only [sprintChordSquareCoefficient, sum_sub_distrib, sum_const, nsmul_eq_mul, exactCount, div_eq_mul_inv]
      ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun n member _ =>
      sprintChordSquareCoefficient_nonneg (Nat.cast_pos.mpr positive) member)

#print axioms centralLargeNormalizerState_extend
#print axioms centralLargeNormalizerState_bound

end UnifiedSievePilot
