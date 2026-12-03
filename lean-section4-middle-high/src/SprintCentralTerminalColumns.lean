import SprintOrdinaryAPPrice
import SprintCentralVolumeCertified
import SprintLowOrdinaryTerminalVolume
import OrdinaryTerminalHead

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical

noncomputable section

open private terminalFourHead terminalFourHead_mem terminalHeadProgression_expansion
  terminalHeadPrincipal_expansion actualSquareProgression_le_head activeHead_eq_sieve
  from OrdinaryTerminalHead
open private terminalSurvival terminalSurvival_le_one terminalSurvival_pos from OrdinaryTerminalArithmetic

theorem sprintCentralTerminal_volume [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (headBelow : 11 ≤ exp ((3 / 32) * log (N : ℝ))) :
    (21 / 16) * ((N : ℝ) / log (N : ℝ)) ≤ sieveScale N ∧
      ((N : ℝ) / 6) * terminalSquareHeadVolume N ≤ (log (N : ℝ) / 28) * sieveScale N := by
  let length := log (N : ℝ)
  let cutoff := exp ((3 / 32) * length)
  let reference := centralVolumePrimesBefore cutoff
  have lengthPositive : 0 < length := by linarith only [lower]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num [length] at lengthPositive)
  have odd (p : ℕ) (member : p ∈ reference) : 2 < p := (mem_filter.mp member).2.1
  have contained : sievePrimes N ⊆ reference := by
    intro p member
    obtain ⟨below, prime, above, _⟩ := mem_filter.mp member
    have leCutoff : (p : ℝ) ≤ cutoff :=
      (Nat.le_floor_iff (exp_pos _).le).mp (Nat.le_of_lt_succ (mem_range.mp below))
    have strictlyBelow := lt_of_le_of_ne leCutoff (Ne.symm (ordinaryPrimeCutoff_ne_prime positive prime))
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.lt_ceil.mpr strictlyBelow).trans (Nat.lt_succ_self _)),
      above, prime, strictlyBelow⟩
  have head : reference.filter (· ≤ 11) = terminalFourHead := by
    ext p
    rw [terminalFourHead_mem]
    simp only [reference, centralVolumePrimesBefore, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨_, above, prime, _⟩, below⟩
      exact ⟨prime, above, below⟩
    · rintro ⟨prime, above, below⟩
      have leCutoff : (p : ℝ) ≤ cutoff := (show (p : ℝ) ≤ 11 by exact_mod_cast below).trans headBelow
      have strictlyBelow := lt_of_le_of_ne leCutoff (Ne.symm (ordinaryPrimeCutoff_ne_prime positive prime))
      exact ⟨⟨(Nat.lt_ceil.mpr strictlyBelow).trans (Nat.lt_succ_self _), above, prime, strictlyBelow⟩, below⟩
  have headProduct : (∏ p ∈ terminalFourHead, terminalSurvival p) = (9 / 32 : ℝ) := by
    norm_num [terminalFourHead, terminalSurvival, Finset.prod_insert]
  have lowerVolume : (63 / 8) / length ≤ ∏ p ∈ reference, terminalSurvival p := by
    have volume := (le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 16)).mp (sprintCentralVolume_cutoff lower)
    change (25.2 / length) * (5 / 16 : ℝ) ≤ ∏ p ∈ reference, terminalSurvival p at volume
    convert volume using 1
    ring
  have lowerTail : 28 / length ≤
      ∏ p ∈ reference.filter (fun p => ¬p ≤ 11), terminalSurvival p := by
    have split := prod_filter_mul_prod_filter_not reference (· ≤ 11) terminalSurvival
    rw [head, headProduct] at split
    rw [← split] at lowerVolume
    have divided := div_le_div_of_nonneg_right lowerVolume (by norm_num : (0 : ℝ) ≤ 9 / 32)
    convert divided using 1 <;> ring
  have bounds := ordinaryTerminalVolume_of_support reference odd contained
    (show 0 < 28 / length by positivity) lowerVolume lowerTail
  constructor
  · convert bounds.1 using 1
    change (21 / 16) * ((N : ℝ) / length) = ((N : ℝ) / 6) * ((63 / 8) / length)
    ring
  · convert bounds.2 using 1
    change (length / 28) * sieveScale N = (1 / (28 / length)) * sieveScale N
    field_simp [lengthPositive.ne'] <;> ring

private theorem centralTerminal_square_modulus_level {N q : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (qBound : (q : ℝ) ≤ exp (log (N : ℝ) / 4))
    (subset : Finset ℕ) (member : subset ∈ (terminalActiveHead N).powerset)
    (positive : 0 < q * q * ∏ p ∈ subset, p) :
    log ((q * q * ∏ p ∈ subset, p : ℕ) : ℝ) ≤ 3 / 5 * log (N : ℝ) := by
  let length := log (N : ℝ)
  have factor : (1155 : ℝ) ≤ exp (length / 10) := by
    have base : (2.7 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
    calc
      _ ≤ (2.7 : ℝ)^8 := by norm_num
      _ ≤ (exp 1)^8 := pow_le_pow_left₀ (by norm_num) base 8
      _ = exp 8 := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith only [lower])
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr positive)).mpr
  calc
    _ ≤ (q : ℝ) ^ 2 * 1155 := by
      have checked := terminalActiveHead_subset_modulus_le (q := q) subset member
      have casted : ((q * q * ∏ p ∈ subset, p : ℕ) : ℝ) ≤ ((q * q * 1155 : ℕ) : ℝ) :=
        Nat.cast_le.mpr checked
      simpa only [Nat.cast_mul, Nat.cast_ofNat, pow_two] using casted
    _ ≤ (exp (length / 4)) ^ 2 * exp (length / 10) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) qBound 2) factor (by norm_num) (by positivity)
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring

private theorem centralTerminal_square_residue_le [GeneralizedRiemannHypothesis] {N q : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (prime : q.Prime) (qLarge : 11 < q)
    (qBound : (q : ℝ) ≤ exp (log (N : ℝ) / 4)) (notDivides : ¬q ∣ N)
    (subset : Finset ℕ) (member : subset ∈ (terminalActiveHead N).powerset) :
    let modulus := q * q * ∏ p ∈ subset, p
    |terminalRawProgression N modulus - ((N : ℝ) / 6) / (modulus.totient : ℝ)| ≤
      (0.165 * log (N : ℝ)) * sqrt (N : ℝ) := by
  intro modulus
  have odd : Odd modulus := terminalActiveHead_subset_odd prime qLarge subset member
  have positive : 0 < modulus := by obtain ⟨index, equal⟩ := odd; omega
  letI : NeZero modulus := ⟨positive.ne'⟩
  have level : log (modulus : ℝ) ≤ 3 / 5 * log (N : ℝ) :=
    centralTerminal_square_modulus_level lower qBound subset member positive
  have coprime := (terminalActiveHead_subset_coprime prime notDivides subset member).symm
  have bound := ordinaryPrunedAPError_le_log_of_GRH (N := N) (modulus := modulus)
    ∅ (by simp) (by simp) lower level coprime
  have raw : ordinaryPrunedRawAP N modulus ∅ = terminalRawProgression N modulus := by
    simp [ordinaryPrunedRawAP, terminalRawProgression, filter_filter]
  rw [ordinaryPrunedAPError, ordinaryAPPrincipal, if_pos coprime, raw] at bound
  have totientOne : 1 ≤ (modulus.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr positive)
  have pole : (3 / 5 : ℝ) / (modulus.totient : ℝ) ≤ 3 / 5 :=
    div_le_self (by norm_num) totientOne
  have scalar : (50 / 193) * log (modulus : ℝ) + (3 / 5) / (modulus.totient : ℝ) ≤
      0.165 * log (N : ℝ) := by linarith only [lower, level, pole]
  exact bound.trans ((mul_le_mul_of_nonneg_left scalar (sqrt_nonneg _)).trans_eq (mul_comm _ _))

/-- Four-prime head inclusion-exclusion for the actual near square column,
with the reduced-residue errors paid at each of its possible moduli. -/
theorem sprintCentralTerminal_squareColumn_le [GeneralizedRiemannHypothesis] {N q : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (prime : q.Prime) (qLarge : 11 < q)
    (headBelow : (11 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (qBound : (q : ℝ) ≤ exp (log (N : ℝ) / 4)) :
    actualSquareProgression N q ≤
      ((N : ℝ) / 6) * terminalSquareHeadVolume N * (1 / ((q : ℝ) * ((q : ℝ) - 1))) +
        (2.64 * log (N : ℝ)) * sqrt (N : ℝ) := by
  have logarithm : 0 ≤ log (N : ℝ) := by linarith only [lower]
  have headNonnegative : 0 ≤ terminalSquareHeadVolume N := by
    unfold terminalSquareHeadVolume
    rw [activeHead_eq_sieve headBelow]
    apply prod_nonneg
    intro p member
    exact (terminalSurvival_pos ((terminalFourHead_mem p).mp (mem_filter.mp member).1).2.1).le
  by_cases divides : q ∣ N
  · rw [actualSquareProgression_zero_of_dvd prime divides]
    have qOne : 0 ≤ (q : ℝ) - 1 := by
      have bound : (1 : ℝ) ≤ q := by exact_mod_cast prime.one_le
      linarith only [bound]
    positivity
  · refine (actualSquareProgression_le_head headBelow).trans ?_
    have headCount : (terminalActiveHead N).powerset.card ≤ 16 := by
      rw [card_powerset]
      have count := card_le_card (filter_subset (fun p => ¬p ∣ N) terminalFourHead)
      have agreed : terminalFourHead.card = 4 := by decide +kernel
      rw [agreed] at count
      exact Nat.pow_le_pow_right (by decide : 0 < 2) count
    have fee :
        (∑ subset ∈ (terminalActiveHead N).powerset,
          (-1 : ℝ)^subset.card * (terminalRawProgression N (q*q * ∏ p ∈ subset, p) -
            ((N : ℝ) / 6) / ((q*q * ∏ p ∈ subset, p).totient : ℝ))) ≤
          (2.64 * log (N : ℝ)) * sqrt (N : ℝ) := by
      calc
        _ ≤ ∑ _subset ∈ (terminalActiveHead N).powerset, (0.165 * log (N : ℝ)) * sqrt (N : ℝ) := by
          apply sum_le_sum
          intro subset member
          have signed (value : ℝ) : (-1 : ℝ)^subset.card * value ≤ |value| :=
            (le_abs_self _).trans_eq (by rw [abs_mul, abs_pow]; norm_num)
          exact (signed _).trans (centralTerminal_square_residue_le lower prime qLarge qBound divides subset member)
        _ = ((terminalActiveHead N).powerset.card : ℝ) * ((0.165 * log (N : ℝ)) * sqrt (N : ℝ)) := by simp
        _ ≤ _ := (mul_le_mul_of_nonneg_right (show ((terminalActiveHead N).powerset.card : ℝ) ≤ 16 by
          exact_mod_cast headCount) (by positivity)).trans_eq (by ring)
    simp only [mul_sub, sum_sub_distrib] at fee
    rw [← terminalHeadProgression_expansion prime qLarge,
      terminalHeadPrincipal_expansion prime qLarge headBelow] at fee
    linarith only [fee]

#print axioms sprintCentralTerminal_volume
#print axioms sprintCentralTerminal_squareColumn_le

end

end UnifiedSievePilot
