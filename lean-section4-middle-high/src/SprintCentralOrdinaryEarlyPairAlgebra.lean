import SprintCentralOrdinaryEarlyMarkedRates
import SprintCentralOrdinaryEarlyOrderedCover
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real Finset
open private centralEarlyPairInterval_left_le from SprintCentralOrdinaryEarlyOrderedCover
open private centralEarlyFrozenThreshold_pos from SprintCentralOrdinaryEarlyMarkedRates

theorem centralEarly_pairBox_primes_after {last : ℕ} {box : (ℕ × ℕ) × (ℕ × ℕ)}
    (member : box ∈ centralEarlyPairBoxes (centralEarlyPairIntervals last)) :
    last ≤ box.1.1 ∧ last ≤ box.2.1 := by
  have parts (cells : List (ℕ × ℕ)) :
      ∀ box ∈ centralEarlyPairBoxes cells, box.1 ∈ cells ∧ box.2 ∈ cells := by
    induction cells with
    | nil => simp [centralEarlyPairBoxes]
    | cons first rest recurse =>
      intro box inside
      simp only [centralEarlyPairBoxes, List.cons_append, List.mem_cons, List.mem_append] at inside
      rcases inside with equal | mapped | later
      · subst box
        simp
      · obtain ⟨second, secondIn, rfl⟩ := List.mem_map.mp mapped
        exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ secondIn⟩
      · obtain ⟨one, two⟩ := recurse box later
        exact ⟨List.mem_cons_of_mem _ one, List.mem_cons_of_mem _ two⟩
  have endpoints := parts _ box member
  have fromLast (cell : ℕ × ℕ) (inside : cell ∈ centralEarlyPairIntervals last) : last ≤ cell.1 := by
    unfold centralEarlyPairIntervals at inside
    exact centralEarlyPairInterval_left_le _ le_rfl (fun finish present =>
      (of_decide_eq_true (List.mem_filter.mp present).2).le) inside
  exact ⟨fromLast _ endpoints.1, fromLast _ endpoints.2⟩

theorem centralEarly_frozenRates_nonnegative (r left right : ℕ) :
    0 ≤ centralEarlyFrozenBoxRate r ∧ 0 ≤ centralEarlyFrozenCubeRate r right ∧
      0 ≤ centralEarlyFrozenHarmonicRate r left right := by
  have threshold := centralEarlyFrozenThreshold_pos r
  have atMax (x : ℝ) : 0 < max (centralEarlyFrozenThreshold r : ℝ) x :=
    threshold.trans_le (le_max_left _ _)
  have density (x : ℝ) (pos : 0 < x) : 0 ≤ centralEarlyPrimeDensityPrice x := by
    unfold centralEarlyPrimeDensityPrice
    positivity
  unfold centralEarlyFrozenBoxRate centralEarlyFrozenCubeRate centralEarlyFrozenHarmonicRate
  exact ⟨mul_nonneg (by positivity) (le_min (by positivity) (density _ (by norm_num))),
    mul_nonneg (exp_pos _).le (le_min (by positivity) (density _ (atMax _))),
    le_min (by positivity) (density _ (atMax _))⟩

theorem centralEarly_frozenRates_untempered {length price : ℝ} {r p s : ℕ}
    (height : 90 ≤ length)
    (cube : price ≤ (90 / length) * centralEarlyFrozenCubeRate r s * ((s : ℝ)⁻¹)^3)
    (harmonic : price ≤ (90 / length) * centralEarlyFrozenHarmonicRate r p s *
      ((p : ℝ)⁻¹ * (s : ℝ)⁻¹)) :
    price ≤ exp (centralLastPrimeMaxCharge r : ℝ) * ((s : ℝ)⁻¹)^3 / (centralEarlyFrozenThreshold r : ℝ) ∧
    price ≤ ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) / (centralEarlyFrozenThreshold r : ℝ) := by
  have positive : 0 < length := (by norm_num : (0 : ℝ) < 90).trans_le height
  have factor : 90 / length ≤ 1 := (div_le_one positive).mpr height
  obtain ⟨_, cubeNN, harmonicNN⟩ := centralEarly_frozenRates_nonnegative r p s
  refine ⟨?_, ?_⟩
  · have rate : centralEarlyFrozenCubeRate r s ≤
        exp (centralLastPrimeMaxCharge r : ℝ) * (1 / (centralEarlyFrozenThreshold r : ℝ)) := by
      unfold centralEarlyFrozenCubeRate
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (exp_pos _).le
    calc
      _ ≤ (90 / length) * centralEarlyFrozenCubeRate r s * ((s : ℝ)⁻¹)^3 := cube
      _ ≤ (exp (centralLastPrimeMaxCharge r : ℝ) * (1 / (centralEarlyFrozenThreshold r : ℝ))) *
          ((s : ℝ)⁻¹)^3 :=
        mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left cubeNN factor).trans rate) (by positivity)
      _ = _ := by ring
  · have rate : centralEarlyFrozenHarmonicRate r p s ≤ 1 / (centralEarlyFrozenThreshold r : ℝ) :=
      min_le_left _ _
    calc
      _ ≤ (90 / length) * centralEarlyFrozenHarmonicRate r p s *
          ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) := harmonic
      _ ≤ (1 / (centralEarlyFrozenThreshold r : ℝ)) * ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left harmonicNN factor).trans rate) (by positivity)
      _ = _ := by ring

theorem centralEarly_crossPointwise_le {p s : ℕ} {price charge threshold : ℝ}
    (newPrime : 4603 < s) (chargeNN : 0 ≤ charge) (thresholdPos : 0 < threshold)
    (cube : price ≤ charge * ((s : ℝ)⁻¹)^3 / threshold)
    (harmonic : price ≤ ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) / threshold) :
    price ≤ min (charge / 4603^2) ((p : ℝ)⁻¹) * (s : ℝ)⁻¹ / threshold := by
  have reciprocal : (s : ℝ)⁻¹ ≤ (4603 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast newPrime.le)
  have cubeCompare : ((s : ℝ)⁻¹)^3 ≤ ((4603 : ℝ)⁻¹)^2 * (s : ℝ)⁻¹ := by
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ (s : ℝ)⁻¹) reciprocal 2) (by positivity : 0 ≤ (s : ℝ)⁻¹)
  rcases le_total (charge / (4603 : ℝ)^2) ((p : ℝ)⁻¹) with compared | compared
  · rw [min_eq_left compared]
    refine cube.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left cubeCompare chargeNN) thresholdPos.le).trans_eq ?_)
    ring
  · simpa only [min_eq_right compared] using harmonic

theorem centralEarly_newPointwise_le {p s : ℕ} {price charge threshold : ℝ}
    (pPos : 0 < p) (sNew : 4603 < s) (order : p < s)
    (chargeNN : 0 ≤ charge) (thresholdPos : 0 < threshold)
    (cube : price ≤ charge * ((s : ℝ)⁻¹)^3 / threshold)
    (harmonic : price ≤ ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) / threshold) :
    price ≤ min 1 (charge / 4603) * ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) / threshold := by
  have old : (s : ℝ)⁻¹ ≤ (4603 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast sNew.le)
  have smaller : (s : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast pPos) (by exact_mod_cast order.le)
  have squares := mul_le_mul old smaller (by positivity : 0 ≤ (s : ℝ)⁻¹)
    (by positivity : 0 ≤ (4603 : ℝ)⁻¹)
  have cubeCompare : ((s : ℝ)⁻¹)^3 ≤ (4603 : ℝ)⁻¹ * ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) := by
    have scaled := mul_le_mul_of_nonneg_right squares (show 0 ≤ (s : ℝ)⁻¹ by positivity)
    convert scaled using 1 <;> ring
  rcases le_total (1 : ℝ) (charge / 4603) with compared | compared
  · simpa only [min_eq_left compared, one_mul] using harmonic
  · rw [min_eq_right compared]
    refine cube.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left cubeCompare chargeNN) thresholdPos.le).trans_eq ?_)
    ring

end UnifiedSievePilot
