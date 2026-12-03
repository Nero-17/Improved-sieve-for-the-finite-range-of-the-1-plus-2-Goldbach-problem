import ChenSections.UpperErrorMertensLimit
import ChenSections.UpperErrorMertensPowers
import ChenSections.LowerRowProofMertensBase
import SprintCentralAbelSchoenfeld
import SprintCentralAbelTheta

namespace UnifiedSievePilot

open ChenSections ChenSections.MiddleRevised ChenSections.LowerRowProof ChenSections.UpperSupportProof
open scoped Topology
open Finset Filter Real

noncomputable section

/-- Cumulative harmonic sum including the raw right endpoint. -/
def centralHarmonicPrefix (x : ℝ) : ℝ :=
  ∑ prime ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, 1 / (prime : ℝ)

theorem centralHarmonicPrefix_add_mass {left right : ℝ} (ordered : left ≤ right) :
    centralHarmonicPrefix right = centralHarmonicPrefix left + reciprocalPrimeMass left right := by
  have floorOrder : ⌊left⌋₊ ≤ ⌊right⌋₊ := Nat.floor_mono ordered
  have disjoint : Disjoint ((Icc 0 ⌊left⌋₊).filter Nat.Prime)
      ((Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime) := by
    apply Finset.disjoint_left.mpr
    intro prime before after
    exact (not_lt_of_ge (mem_Icc.mp (mem_filter.mp before).1).2)
      (mem_Ioc.mp (mem_filter.mp after).1).1
  have partitions : (Icc 0 ⌊left⌋₊).filter Nat.Prime ∪
        (Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime =
      (Icc 0 ⌊right⌋₊).filter Nat.Prime := by
    ext prime
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc, Nat.zero_le, true_and]
    constructor
    · rintro (⟨upper, prime⟩ | ⟨⟨_, upper⟩, prime⟩)
      · exact ⟨upper.trans floorOrder, prime⟩
      · exact ⟨upper, prime⟩
    · rintro ⟨upper, prime⟩
      rcases le_or_gt _ ⌊left⌋₊ with before | after
      · exact Or.inl ⟨before, prime⟩
      · exact Or.inr ⟨⟨after, upper⟩, prime⟩
  unfold centralHarmonicPrefix reciprocalPrimeMass
  rw [← partitions, sum_union disjoint]

private theorem centralHarmonicPrefix_half_integer (n : ℕ) :
    centralHarmonicPrefix ((n : ℝ) + 1 / 2) =
      (∑ prime ∈ (Icc 1 n).filter Nat.Prime, log ((prime : ℝ) / ((prime : ℝ) - 1))) -
        ∑ prime ∈ range (n + 1), primeLoss prime := by
  have floor : ⌊(n : ℝ) + 1 / 2⌋₊ = n := by
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor <;> linarith
  have positiveRange : (Icc 0 n).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
    ext prime
    simp only [mem_filter, mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun ⟨upper, prop⟩ => ⟨⟨prop.one_le, upper⟩, prop⟩, fun ⟨inside, prop⟩ => ⟨inside.2, prop⟩⟩
  have intervalRange : (range (n + 1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
    rw [← positiveRange]
    ext prime
    simp only [mem_filter, mem_range, mem_Icc, Nat.zero_le, true_and, Nat.lt_succ_iff]
  have lossRange : (∑ prime ∈ range (n + 1), primeLoss prime) =
      ∑ prime ∈ (Icc 1 n).filter Nat.Prime, primeLoss prime := by
    rw [← intervalRange, sum_filter]
    apply sum_congr rfl
    intro prime _
    by_cases hp : prime.Prime <;> simp [primeLoss, hp]
  rw [centralHarmonicPrefix, floor, positiveRange, lossRange, ← sum_sub_distrib]
  apply sum_congr rfl
  intro prime member
  have hp := (mem_filter.mp member).2
  have primeLarge : (1 : ℝ) < prime := by exact_mod_cast hp.one_lt
  have primePositive := zero_lt_one.trans primeLarge
  have positiveDifference := sub_pos.mpr ((div_lt_one primePositive).2 primeLarge)
  have inverse : (prime : ℝ) / ((prime : ℝ) - 1) = (1 - 1 / (prime : ℝ))⁻¹ := by
    rw [← one_div]
    apply (div_eq_div_iff (sub_pos.mpr primeLarge).ne' positiveDifference.ne').2
    field_simp [primePositive.ne']
  rw [inverse, log_inv, primeLoss, if_pos hp]
  ring

private theorem centralMertens_remainder_tendsto :
    Tendsto (fun n : ℕ =>
      (∑ prime ∈ (Icc 1 n).filter Nat.Prime, log ((prime : ℝ) / ((prime : ℝ) - 1))) -
        ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / ((d : ℝ) * log d)) atTop (𝓝 0) := by
  have sqrtTends : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro lower
    filter_upwards [eventually_ge_atTop (lower * lower)] with n bound
    exact Nat.le_sqrt.2 bound
  have rootTends : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp sqrtTends
  have ratioTends : Tendsto (fun n : ℕ => 3 / (Nat.sqrt n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp rootTends).const_mul (3 : ℝ)
  apply squeeze_zero_norm' ?_ ratioTends
  filter_upwards [eventually_ge_atTop 4] with n lower
  simpa only [Real.norm_eq_abs] using UpperErrorMertensPowers.prime_power_remainder n lower

/-- Mertens' prime-reciprocal constant, identified with the prime-power
series in the audited lower sieve, along real half-integer cutoffs. -/
theorem centralHarmonicPrefix_tendsto :
    Tendsto (fun n : ℕ => centralHarmonicPrefix ((n : ℝ) + 1 / 2) -
      log (log ((n : ℝ) + 1 / 2))) atTop (𝓝 meisselMertensConstant) := by
  have lossSum := loss_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have lossIdentity : meisselMertensConstant = eulerMascheroniConstant - ∑' prime, primeLoss prime := by
    have summand : (fun prime : ℕ => if prime.Prime then log (1 - 1 / (prime : ℝ)) +
        1 / (prime : ℝ) else 0) = fun prime => -primeLoss prime := by
      funext prime
      by_cases hp : prime.Prime <;> simp [primeLoss, hp] <;> ring
    rw [meisselMertensConstant, summand, tsum_neg, sub_eq_add_neg]
  have fromMangoldt := UpperErrorMertensLimit.mangoldt_limit
  have combined := (fromMangoldt.add centralMertens_remainder_tendsto).sub lossSum
  rw [add_zero, ← lossIdentity] at combined
  apply combined.congr
  intro n
  have intervals : integerInterval 1 ((n : ℝ) + 1 / 2) = Ioc 0 n := by
    ext m
    simp only [mem_integerInterval, mem_Ioc]
    by_cases inside : m ≤ n
    · have above : (m : ℝ) ≤ n := by exact_mod_cast inside
      constructor
      · rintro ⟨positive, _⟩
        exact ⟨by exact_mod_cast positive, inside⟩
      · rintro ⟨positive, _⟩
        exact ⟨by exact_mod_cast positive, by linarith only [above]⟩
    · have above : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
      constructor <;> rintro ⟨_, upper⟩ <;> first | omega | linarith only [above, upper]
  simp only [Function.comp_apply, weightedMangoldt, intervals, centralHarmonicPrefix_half_integer]
  ring

/-- The real harmonic discrepancy at a fixed endpoint, charged using the
actual sharp symmetric θ estimate above one billion. -/
theorem centralHarmonicPrefix_abs_defect [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 10^9 ≤ x) :
    |centralHarmonicPrefix x - log (log x) - meisselMertensConstant| ≤
      (3 * log x + 6) / (8 * π * sqrt x) := by
  have oneLt : 1 < x := (by norm_num : (1 : ℝ) < 10^9).trans_le lower
  have fromLimit := (tendsto_const_nhds (x := centralHarmonicPrefix x - log (log x))).sub
    centralHarmonicPrefix_tendsto
  have absoluteTends := fromLimit.abs
  apply le_of_tendsto absoluteTends
  obtain ⟨n₀, above⟩ := exists_nat_ge x
  filter_upwards [eventually_ge_atTop n₀] with n bound
  have realBelow : (n₀ : ℝ) ≤ n := by exact_mod_cast bound
  have order : x ≤ (n : ℝ) + 1 / 2 := by linarith only [above, realBelow]
  have compared := centralReciprocalPrimeMass_abs_of_schoenfeld oneLt order
    (fun t member => centralAbel_theta_schoenfeld (lower.trans member.1))
  rw [← abs_neg] at compared
  rw [centralHarmonicPrefix_add_mass order]
  convert compared using 1 <;> ring

theorem centralHarmonicPrefix_abs_defect_exp [GeneralizedRiemannHypothesis] {logCutoff : ℝ}
    (high : 10^9 ≤ exp logCutoff) (logLower : (189 / 8 : ℝ) ≤ logCutoff) :
    |centralHarmonicPrefix (exp logCutoff) - log logCutoff - meisselMertensConstant| ≤
      0.13 * logCutoff * exp (-logCutoff / 2) := by
  have compared := centralHarmonicPrefix_abs_defect high
  rw [log_exp, sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), log_exp] at compared
  have leading : (3 * logCutoff + 6) / (8 * π) ≤ 0.13 * logCutoff := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * π)).2
    have safeDenominator := mul_le_mul_of_nonneg_right
      (show (3.1415 : ℝ) ≤ π by linarith only [pi_gt_d4])
      (show 0 ≤ 8 * (0.13 * logCutoff) by linarith only [logLower])
    nlinarith only [safeDenominator, logLower]
  refine compared.trans (calc
    _ = ((3 * logCutoff + 6) / (8 * π)) * exp (-logCutoff / 2) := by
      rw [show logCutoff * (1 / 2 : ℝ) = logCutoff / 2 by ring,
        show -logCutoff / 2 = -(logCutoff / 2) by ring, exp_neg]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right leading (exp_pos _).le)

#print axioms centralHarmonicPrefix_tendsto
#print axioms centralHarmonicPrefix_abs_defect
#print axioms centralHarmonicPrefix_abs_defect_exp

end
end UnifiedSievePilot
