import SprintTailOrdinaryWheelBounds
import SprintChordSquare
import ChenSections.MiddleRevisedCentralSelbergG7Estimate
import SprintTailOrdinaryVolumeSharp

namespace UnifiedSievePilot

open Real Finset ChenSections ChenSections.MiddleRevised UpperProduct
open scoped Classical

noncomputable section

private theorem gSeven_at_radius {radius : ℝ} (positive : 0 < radius) (logLower : 17.375 ≤ log radius) :
    (5 / (32 * infiniteTwinProduct)) * (log radius + 2.535) ≤ upperSwitchSelbergDenominator 1 radius := by
  let length := (80 / 19 : ℝ) * (log radius + 4)
  have atLeast : 90 ≤ length := by unfold length; linarith only [logLower]
  have radiusEq : upperSwitchSelbergLevel length = radius := by
    unfold upperSwitchSelbergLevel
    rw [show (19 / 80 : ℝ) * length - 4 = log radius by unfold length; ring, exp_log positive]
  have shift : (19 / 80 : ℝ) * length - 1.465 = log radius + 2.535 := by unfold length; ring
  have estimate := upperSwitchSelbergG7Estimate atLeast
  unfold UpperSwitchSelbergG7Estimate at estimate
  rwa [radiusEq, shift] at estimate

private theorem ordinaryGSeven_weight_eq (index : ℕ) :
    (1 : ℝ) / sprintChordSquareFactor index = upperSwitchSelbergWeight index := by
  unfold sprintChordSquareFactor upperSwitchSelbergWeight
  simp only [one_div, prod_inv_distrib]

theorem sprintTailOrdinarySquareSupport_of_bound {index : ℕ} {radius : ℝ}
    (squarefree : Squarefree index) (coprime : index.Coprime 30) (inside : (index : ℝ) ≤ radius) :
    index ∈ sprintChordSquareSupport radius radius := by
  have positive := Nat.pos_of_ne_zero squarefree.ne_zero
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor inside)), squarefree, coprime, ?_⟩
  intro p factor
  have pBound : p ≤ index := Nat.le_of_dvd positive (Nat.dvd_of_mem_primeFactors factor)
  exact (Nat.cast_le.mpr pBound).trans inside

private theorem ordinaryGSeven_with_seven {radius : ℝ} :
    upperSwitchSelbergDenominator 1 radius + upperSwitchSelbergDenominator 1 (radius / 7) / 5 ≤
      ∑ index ∈ sprintChordSquareSupport radius radius, 1 / sprintChordSquareFactor index := by
  let base := upperSwitchSelbergIndices 1 radius
  let small := upperSwitchSelbergIndices 1 (radius / 7)
  let withSeven := small.image (fun index => 7 * index)
  have sevenPrime : Nat.Prime 7 := by decide
  have coprimeThirty {index : ℕ} {cap : ℝ} (member : index ∈ upperSwitchSelbergIndices 1 cap) : index.Coprime 30 :=
    (mem_upperSwitchSelbergIndices.mp member).2.2.2.of_dvd_right (by decide)
  have coprimeSeven {index : ℕ} {cap : ℝ} (member : index ∈ upperSwitchSelbergIndices 1 cap) : index.Coprime 7 :=
    (mem_upperSwitchSelbergIndices.mp member).2.2.2.of_dvd_right (by decide)
  have baseIncluded : base ⊆ sprintChordSquareSupport radius radius := by
    intro index member
    have data := mem_upperSwitchSelbergIndices.mp member
    exact sprintTailOrdinarySquareSupport_of_bound data.2.2.1 (coprimeThirty member) data.2.1
  have sevenIncluded : withSeven ⊆ sprintChordSquareSupport radius radius := by
    intro index member
    obtain ⟨core, coreMember, rfl⟩ := mem_image.mp member
    have data := mem_upperSwitchSelbergIndices.mp coreMember
    have squarefree := (Nat.squarefree_mul (coprimeSeven coreMember).symm).mpr ⟨sevenPrime.squarefree, data.2.2.1⟩
    have coprime : (7 * core).Coprime 30 := Nat.coprime_mul_iff_left.mpr ⟨by decide, coprimeThirty coreMember⟩
    have bound : ((7 * core : ℕ) : ℝ) ≤ radius := by
      have scaled := (le_div_iff₀ (by norm_num : (0 : ℝ) < 7)).mp data.2.1
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using scaled
    exact sprintTailOrdinarySquareSupport_of_bound squarefree coprime bound
  have disjoint : Disjoint base withSeven := by
    rw [disjoint_left]
    intro index baseMember sevenMember
    obtain ⟨core, _, rfl⟩ := mem_image.mp sevenMember
    exact (sevenPrime.coprime_iff_not_dvd.mp (coprimeSeven baseMember).symm) (dvd_mul_right ..)
  have normalized (index : ℕ) (member : index ∈ small) :
      1 / sprintChordSquareFactor (7 * index) = upperSwitchSelbergWeight index / 5 := by
    have data := mem_upperSwitchSelbergIndices.mp member
    have fresh : 7 ∉ index.primeFactors := fun factor =>
      (sevenPrime.coprime_iff_not_dvd.mp (coprimeSeven member).symm) (Nat.dvd_of_mem_primeFactors factor)
    rw [ordinaryGSeven_weight_eq]
    unfold upperSwitchSelbergWeight
    rw [Nat.primeFactors_mul (by decide : (7 : ℕ) ≠ 0) data.2.2.1.ne_zero,
      sevenPrime.primeFactors, singleton_union, prod_insert fresh]
    norm_num <;> ring
  have torsion : Set.InjOn (fun index : ℕ => 7 * index) small := by
    intro left _ right _ same
    change 7 * left = 7 * right at same
    omega
  calc
    _ = ∑ index ∈ base ∪ withSeven, 1 / sprintChordSquareFactor index := by
      rw [sum_union disjoint]
      congr 1
      · exact sum_congr rfl fun index _ => (ordinaryGSeven_weight_eq index).symm
      · unfold withSeven
        rw [sum_image torsion]
        unfold upperSwitchSelbergDenominator
        rw [sum_div]
        exact sum_congr rfl fun index member => (normalized index member).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (union_subset baseIncluded sevenIncluded) fun index member _ =>
      div_nonneg zero_le_one (sprintChordSquareFactor_pos (mem_filter.mp member).2.2.1).le

/-- Recover the ordinary uncut harmonic mass by reinstating the prime 7
in the historical G₇ estimate. The missing logarithmic cutoff is priced separately. -/
theorem sprintTailOrdinaryUncutMass_lower {radius : ℝ} (positive : 0 < radius) (logLower : 19.5 ≤ log radius) :
    0.28395 * log radius + 0.625 ≤
      ∑ index ∈ sprintChordSquareSupport radius radius, 1 / sprintChordSquareFactor index := by
  have logSeven : log (7 : ℝ) ≤ 2 := by
    have expOne := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at expOne
    apply (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 7)).mpr
    have power := pow_le_pow_left₀ (show 0 ≤ (8 / 3 : ℝ) by norm_num) expOne 2
    rw [← exp_nat_mul] at power
    norm_num at power
    linarith only [power]
  have scaledLog : log (radius / 7) = log radius - log 7 := log_div positive.ne' (by norm_num)
  have first := gSeven_at_radius positive (by linarith only [logLower])
  have second := gSeven_at_radius (div_pos positive (by norm_num : (0 : ℝ) < 7))
    (by linarith only [scaledLog, logSeven, logLower])
  have coefficientBound : (5 / (32 * 0.66032) : ℝ) ≤ 5 / (32 * infiniteTwinProduct) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) ChenSections.Manuscript.oddPrime_product_pos)
      (mul_le_mul_of_nonneg_left sprintTail_infiniteTwin_upper (by norm_num))
  have base : (5 / (32 * 0.66032) : ℝ) * (log radius + 2.535) ≤ upperSwitchSelbergDenominator 1 radius :=
    (mul_le_mul_of_nonneg_right coefficientBound (by linarith only [logLower])).trans first
  have scaled : (5 / (32 * 0.66032) : ℝ) * (log radius - 2 + 2.535) ≤
      upperSwitchSelbergDenominator 1 (radius / 7) := by
    refine (mul_le_mul coefficientBound ?_ (by linarith only [logLower]) (by positivity [ChenSections.Manuscript.oddPrime_product_pos])).trans second
    linarith only [logSeven, scaledLog]
  calc
    _ ≤ (5 / (32 * 0.66032) : ℝ) * (log radius + 2.535) +
        ((5 / (32 * 0.66032) : ℝ) * (log radius - 2 + 2.535)) / 5 := by linarith only [logLower]
    _ ≤ _ := (add_le_add base (div_le_div_of_nonneg_right scaled (by norm_num))).trans ordinaryGSeven_with_seven

#print axioms sprintTailOrdinaryUncutMass_lower

end

end UnifiedSievePilot
