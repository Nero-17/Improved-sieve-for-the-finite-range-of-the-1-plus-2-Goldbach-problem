import SprintCentralSwitchedRosser
import SprintCentralAbelWideSuffix
import SprintTailSwitchedVirtual
import OrdinaryDirectedExp
import ChenSections.MiddleRevisedCentralSelbergNormalizer
import ChenSections.UpperProduct

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.MiddleRevised ChenSections.LowerRowProof
  ChenSections.SectionFour.Directed

noncomputable section

private theorem allPrimes_eq_insert_odd {cutoff : ℝ} (lower : 2 ≤ cutoff) :
    Nat.primesLE ⌊cutoff⌋₊ = insert 2 (upperSwitchSelbergOddPrimes cutoff) := by
  ext p
  rw [Nat.mem_primesLE, Finset.mem_insert, mem_upperSwitchSelbergOddPrimes]
  constructor
  · rintro ⟨bound, prime⟩
    by_cases atTwo : p = 2
    · exact Or.inl atTwo
    · exact Or.inr ⟨prime, lt_of_le_of_ne prime.two_le (Ne.symm atTwo),
        (Nat.le_floor_iff' prime.ne_zero).mp bound⟩
  · rintro (rfl | ⟨prime, _, bound⟩)
    · exact ⟨Nat.le_floor (by exact_mod_cast lower), Nat.prime_two⟩
    · exact ⟨Nat.le_floor bound, prime⟩

/-- Split the closed physical sieve volume into the Mertens and twin factors. -/
private theorem centralSwitched_volume_at_one_factorization {cutoff : ℝ} (lower : 2 ≤ cutoff) :
    upperSwitchSelbergVolume 1 cutoff =
      2 * (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, UpperProduct.mertensFactor p) *
        (∏ p ∈ upperSwitchSelbergOddPrimes cutoff, UpperProduct.twinFactor p) := by
  have omitTwo : 2 ∉ upperSwitchSelbergOddPrimes cutoff := fun member =>
    (lt_irrefl 2) (mem_upperSwitchSelbergOddPrimes.mp member).2.1
  have evenFactor : (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, UpperProduct.mertensFactor p) =
      (1 / 2 : ℝ) * ∏ p ∈ upperSwitchSelbergOddPrimes cutoff, UpperProduct.mertensFactor p := by
    rw [allPrimes_eq_insert_odd lower, Finset.prod_insert omitTwo]
    norm_num [UpperProduct.mertensFactor]
  have noDivides : ((upperSwitchSelbergOddPrimes cutoff).filter (fun p => ¬ p ∣ (1 : ℕ))) =
      upperSwitchSelbergOddPrimes cutoff := by
    apply Finset.filter_eq_self.mpr
    intro p member divides
    exact (mem_upperSwitchSelbergOddPrimes.mp member).1.ne_one (Nat.dvd_one.mp divides)
  unfold upperSwitchSelbergVolume
  rw [noDivides]
  change (∏ p ∈ upperSwitchSelbergOddPrimes cutoff, UpperProduct.sieveFactor p) = _
  calc
    _ = ∏ p ∈ upperSwitchSelbergOddPrimes cutoff,
        UpperProduct.mertensFactor p * UpperProduct.twinFactor p := by
      exact Finset.prod_congr rfl (fun p member =>
        UpperProduct.sieveFactor_eq (mem_upperSwitchSelbergOddPrimes.mp member).2.1)
    _ = _ := by rw [Finset.prod_mul_distrib, evenFactor]; ring

private theorem infiniteTwinProduct_le_closed {cutoff : ℝ} (lower : 2 ≤ cutoff) :
    UpperProduct.infiniteTwinProduct ≤ ∏ p ∈ upperSwitchSelbergOddPrimes cutoff,
      UpperProduct.twinFactor p := by
  have setsEqual : upperSwitchSelbergOddPrimes cutoff =
      UpperProduct.oddPrimesBelow ((⌊cutoff⌋₊ + 1 : ℕ) : ℝ) := by
    ext p
    rw [mem_upperSwitchSelbergOddPrimes, UpperProduct.oddPrimesBelow, Finset.mem_filter,
      UpperProduct.mem_primesBelow]
    constructor
    · rintro ⟨prime, odd, below⟩
      exact ⟨⟨prime, by exact_mod_cast Nat.lt_succ_of_le (Nat.le_floor below)⟩, odd⟩
    · rintro ⟨⟨prime, below⟩, odd⟩
      have natural : p < ⌊cutoff⌋₊ + 1 := by exact_mod_cast below
      exact ⟨prime, odd, (Nat.le_floor_iff' prime.ne_zero).mp (Nat.lt_succ_iff.mp natural)⟩
  have floorLower : 2 ≤ ⌊cutoff⌋₊ := Nat.le_floor (by exact_mod_cast lower)
  have nextAbove : (2 : ℝ) < ((⌊cutoff⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_of_le floorLower
  rw [setsEqual]
  exact (one_le_div Manuscript.oddPrime_product_pos).mp (UpperProduct.twinProduct_ratio _ nextAbove).1

private theorem closedMertensProduct_eq_inv (cutoff : ℝ) :
    (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, UpperProduct.mertensFactor p) =
      (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, (p : ℝ) / ((p : ℝ) - 1))⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p member
  have positive : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE member).pos
  unfold UpperProduct.mertensFactor
  rw [inv_div, sub_div, div_self positive.ne']

private theorem centralSwitched_closedMertensReciprocal_pos (cutoff : ℝ) :
    0 < ∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, (p : ℝ) / ((p : ℝ) - 1) := by
  apply Finset.prod_pos
  intro p member
  have oneLt : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE member).one_lt
  exact div_pos (zero_lt_one.trans oneLt) (sub_pos.mpr oneLt)

/-- An upper reciprocal Mertens product gives a lower bound for the true physical volume. -/
private theorem centralSwitched_volume_log_lower_of_mertensProduct {cutoff fee : ℝ}
    (lower : 2 ≤ cutoff) (feeNonnegative : 0 ≤ fee)
    (productUpper :
      (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, (p : ℝ) / ((p : ℝ) - 1)) ≤
        exp eulerMascheroniConstant * log cutoff * (1 + fee)) :
    2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct * (1 - fee) ≤
      log cutoff * upperSwitchSelbergVolume 1 cutoff := by
  have logPositive : 0 < log cutoff := log_pos (by linarith)
  have positive := centralSwitched_closedMertensReciprocal_pos cutoff
  have twinPositive : 0 < UpperProduct.infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have onePlusPositive : 0 < 1 + fee := by linarith
  have inverseBound : (exp eulerMascheroniConstant * log cutoff * (1 + fee))⁻¹ ≤
      ∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, UpperProduct.mertensFactor p := by
    rw [closedMertensProduct_eq_inv]
    exact inv_anti₀ positive productUpper
  have productNonnegative : 0 ≤ ∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, UpperProduct.mertensFactor p := by
    rw [closedMertensProduct_eq_inv]
    exact (inv_pos.mpr positive).le
  have oneLessFee : 1 - fee ≤ (1 + fee)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ onePlusPositive).mpr (by nlinarith [sq_nonneg fee])
  calc
    _ ≤ 2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 + fee)⁻¹ := mul_le_mul_of_nonneg_left oneLessFee (by positivity)
    _ = log cutoff * (2 * (exp eulerMascheroniConstant * log cutoff * (1 + fee))⁻¹ *
        UpperProduct.infiniteTwinProduct) := by
      rw [exp_neg]
      field_simp [(exp_pos eulerMascheroniConstant).ne', logPositive.ne', onePlusPositive.ne']
    _ ≤ log cutoff * (2 * (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, UpperProduct.mertensFactor p) *
        (∏ p ∈ upperSwitchSelbergOddPrimes cutoff, UpperProduct.twinFactor p)) := by
      apply mul_le_mul_of_nonneg_left _ logPositive.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left inverseBound (by norm_num))
        (infiniteTwinProduct_le_closed lower) twinPositive.le (by positivity)
    _ = _ := by rw [centralSwitched_volume_at_one_factorization lower]

private theorem centralSwitched_volume_log_lower_of_rosserBound {cutoff : ℝ} (lower : 2 ≤ cutoff)
    (productUpper :
      (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, (p : ℝ) / ((p : ℝ) - 1)) ≤
        exp eulerMascheroniConstant * log cutoff + 2 * exp eulerMascheroniConstant / sqrt cutoff) :
    2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - max (2 / (sqrt cutoff * log cutoff)) 0.000222) ≤
      log cutoff * upperSwitchSelbergVolume 1 cutoff := by
  have logPositive : 0 < log cutoff := log_pos (by linarith)
  have rootPositive : 0 < sqrt cutoff := sqrt_pos.mpr (by linarith)
  apply centralSwitched_volume_log_lower_of_mertensProduct lower
    ((by norm_num : (0 : ℝ) ≤ 0.000222).trans (le_max_right _ _))
  calc
    _ ≤ _ := productUpper
    _ = exp eulerMascheroniConstant * log cutoff * (1 + 2 / (sqrt cutoff * log cutoff)) := by
      field_simp [rootPositive.ne', logPositive.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _))
      (mul_nonneg (exp_pos _).le logPositive.le)

private theorem primeLoss_interval_le {anchor top : ℕ} (positive : 0 < anchor) (ordered : anchor ≤ top) :
    (∑ p ∈ Ioc anchor top, primeLoss p) ≤ 2 / (anchor : ℝ) := by
  have compare : (∑ p ∈ Ioc anchor top, primeLoss p) ≤
      ∑ p ∈ Ioc anchor top, (2 / ((p : ℝ) - 1) - 2 / (p : ℝ)) := by
    apply Finset.sum_le_sum
    intro p member
    have lower : (2 : ℝ) ≤ p := by
      have after := (Finset.mem_Ioc.mp member).1
      exact_mod_cast (show 2 ≤ p by omega)
    have pPositive : (0 : ℝ) < p := by linarith
    have previousPositive : 0 < (p : ℝ) - 1 := by linarith
    calc
      _ ≤ 2 * (1 / (p : ℝ)^2) := (loss_bounds p).2
      _ = 2 / (p : ℝ)^2 := by ring
      _ ≤ 2 / (((p : ℝ) - 1) * p) := div_le_div_of_nonneg_left (by norm_num)
        (mul_pos previousPositive pPositive) (by nlinarith)
      _ = _ := by field_simp [pPositive.ne', previousPositive.ne']; ring
  have telescopes (count : ℕ) :
      (∑ p ∈ Ioc anchor (anchor + count), (2 / ((p : ℝ) - 1) - 2 / (p : ℝ))) =
        2 / (anchor : ℝ) - 2 / ((anchor + count : ℕ) : ℝ) := by
    induction count with
    | zero => simp
    | succ count ih =>
      rw [Nat.add_succ, Finset.sum_Ioc_succ_top (by omega), ih]
      push_cast
      rw [show (anchor : ℝ) + (count : ℝ) + 1 - 1 = (anchor : ℝ) + (count : ℝ) by ring]
      ring
  have telescope := telescopes (top - anchor)
  rw [Nat.add_sub_of_le ordered] at telescope
  exact compare.trans (telescope.trans_le (sub_le_self _ (by positivity)))

private theorem primeLoss_prefix_increment_le {anchor top : ℕ}
    (positive : 0 < anchor) (ordered : anchor ≤ top) :
    (∑ p ∈ Nat.primesLE top, primeLoss p) ≤
      (∑ p ∈ Nat.primesLE anchor, primeLoss p) + 2 / (anchor : ℝ) := by
  have subset : Nat.primesLE top \ Nat.primesLE anchor ⊆ Ioc anchor top := by
    intro p member
    obtain ⟨within, notBefore⟩ := Finset.mem_sdiff.mp member
    obtain ⟨upper, prime⟩ := Nat.mem_primesLE.mp within
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge fun before =>
      notBefore (Nat.mem_primesLE.mpr ⟨before, prime⟩), upper⟩
  have partition := Finset.sum_sdiff (f := primeLoss) (Nat.primesLE_mono ordered)
  have difference := (Finset.sum_le_sum_of_subset_of_nonneg subset (fun p _ _ => (loss_bounds p).1)).trans
    (primeLoss_interval_le positive ordered)
  linarith only [partition, difference]

private theorem centralSwitched_prefix_log_product (x : ℝ) :
    log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) / ((p : ℝ) - 1)) =
      centralHarmonicPrefix x + ∑ p ∈ Nat.primesLE ⌊x⌋₊, primeLoss p := by
  have primeSets : (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime = Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp [Nat.mem_primesLE]
  have oneLt (p : ℕ) (member : p ∈ Nat.primesLE ⌊x⌋₊) : (1 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE member).one_lt
  rw [Real.log_prod (fun p member =>
    (div_pos (zero_lt_one.trans (oneLt p member)) (sub_pos.mpr (oneLt p member))).ne')]
  unfold centralHarmonicPrefix
  rw [primeSets, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p member
  have positive : (0 : ℝ) < p := zero_lt_one.trans (oneLt p member)
  have prime := Nat.prime_of_mem_primesLE member
  have ratio : (p : ℝ) / ((p : ℝ) - 1) = (1 - 1 / (p : ℝ))⁻¹ := by
    calc
      _ = (((p : ℝ) - 1) / (p : ℝ))⁻¹ := (inv_div _ _).symm
      _ = _ := by rw [sub_div, div_self positive.ne']
  rw [ratio, Real.log_inv, primeLoss, ite_eq_left prime]
  ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem centralSwitched_rosserLogAnchor :
    (14.73636 : ℝ) ≤ log 2511434 := by
  have enclosure := (ordinaryRationalExp_sound (argument := (14.73636 : ℚ))
    (scale := 16) (terms := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at enclosure
  exact (le_log_iff_exp_le (by norm_num)).mpr (by linarith only [enclosure])

private theorem centralSwitched_mertensAnchor_log_le :
    log (∏ p ∈ Nat.primesLE ⌊(2511434 : ℝ)⌋₊, (p : ℝ) / ((p : ℝ) - 1)) ≤
      eulerMascheroniConstant + log (log 2511434) + 0.00004 := by
  let anchor := (2511434 : ℝ)
  let tick := (702803546075980634 : ℝ) / RosserLogCertificate.scale
  have exactReciprocal :
      RosserMomentBridge.reciprocalProduct 2511434 =
        (∏ p ∈ Nat.primesLE ⌊anchor⌋₊, (p : ℝ) / ((p : ℝ) - 1))⁻¹ := by
    unfold RosserMomentBridge.reciprocalProduct anchor
    rw [← prod_inv_distrib]
    norm_num only [Nat.floor_ofNat, inv_div]
  have anchorPositive : 0 < log anchor := by unfold anchor; positivity
  have tickPositive : 0 < tick := by norm_num [tick, RosserLogCertificate.scale]
  have reciprocal := inv_anti₀ tickPositive centralSwitched_rosserAnchor_tick
  rw [exactReciprocal, inv_inv] at reciprocal
  have directed : tick⁻¹ ≤ (1.78107 : ℝ) * 14.73636 * (1 + 0.00004) := by
    norm_num [tick, RosserLogCertificate.scale]
  have expGamma := EulerGamma.exp_gamma_bounds.1.le
  have exponential := add_one_le_exp (0.00004 : ℝ)
  have comparison := directed.trans
    (mul_le_mul (mul_le_mul expGamma centralSwitched_rosserLogAnchor (by norm_num) (exp_pos _).le)
      (by linarith only [exponential] : 1 + 0.00004 ≤ exp 0.00004) (by norm_num) (by positivity))
  have logarithm :=
    log_le_log (centralSwitched_closedMertensReciprocal_pos anchor) (reciprocal.trans comparison)
  rw [log_mul (mul_pos (exp_pos _) anchorPositive).ne' (exp_pos _).ne',
    log_mul (exp_pos _).ne' anchorPositive.ne', log_exp, log_exp] at logarithm
  exact logarithm

private theorem centralSwitched_mertens_long_product_le [GeneralizedRiemannHypothesis] {cutoff : ℝ}
    (lower : 2511434 ≤ cutoff) :
    (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, (p : ℝ) / ((p : ℝ) - 1)) ≤
      exp eulerMascheroniConstant * log cutoff * (1 + 0.000222) := by
  have floorLower : 2511434 ≤ ⌊cutoff⌋₊ := Nat.le_floor (by exact_mod_cast lower)
  have anchorFloor : ⌊(2511434 : ℝ)⌋₊ = (2511434 : ℕ) := by norm_num
  have losses :
      (∑ p ∈ Nat.primesLE ⌊cutoff⌋₊, primeLoss p) ≤
        (∑ p ∈ Nat.primesLE ⌊(2511434 : ℝ)⌋₊, primeLoss p) + 2 / (2511434 : ℝ) := by
    rw [anchorFloor]
    exact primeLoss_prefix_increment_le (by decide) floorLower
  have mass := centralAbel_harmonic_wide_le (by norm_num : (2500000 : ℝ) ≤ 2511434) lower
  have prefixSplit := centralHarmonicPrefix_add_mass lower
  have anchorLog := centralSwitched_mertensAnchor_log_le
  rw [centralSwitched_prefix_log_product] at anchorLog
  have productLog : log (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, (p : ℝ) / ((p : ℝ) - 1)) ≤
      eulerMascheroniConstant + log (log cutoff) + 0.0002 := by
    rw [centralSwitched_prefix_log_product]
    linarith only [anchorLog, prefixSplit, mass, losses]
  have logPositive : 0 < log cutoff := log_pos (by linarith only [lower])
  have enclosure := (ordinaryRationalExp_sound (argument := (0.0002 : ℚ)) (scale := 1) (terms := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at enclosure
  have exponential : exp (0.0002 : ℝ) ≤ 1.000222 := by linarith only [enclosure]
  calc
    _ = exp (log (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, (p : ℝ) / ((p : ℝ) - 1))) :=
      (exp_log (centralSwitched_closedMertensReciprocal_pos cutoff)).symm
    _ ≤ exp (eulerMascheroniConstant + log (log cutoff) + 0.0002) := exp_le_exp.mpr productLog
    _ = exp eulerMascheroniConstant * log cutoff * exp (0.0002 : ℝ) := by
      rw [exp_add, exp_add, exp_log logPositive]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exponential.trans_eq (by norm_num))
      (mul_nonneg (exp_pos _).le logPositive.le)

private theorem centralSwitched_volumeOnCutoff [GeneralizedRiemannHypothesis] {cutoff : ℝ}
    (lower : 4500 ≤ cutoff) :
    2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - max (2 / (sqrt cutoff * log cutoff)) 0.000222) ≤
      log cutoff * upperSwitchSelbergVolume 1 cutoff := by
  rcases le_or_gt cutoff 2511434 with finite | long
  · exact centralSwitched_volume_log_lower_of_rosserBound (by linarith only [lower])
      (centralSwitched_rosserProduct_upper lower finite)
  have bound := centralSwitched_volume_log_lower_of_mertensProduct (cutoff := cutoff) (fee := 0.000222)
    (by linarith only [lower]) (by norm_num) (centralSwitched_mertens_long_product_le long.le)
  have positive : 0 ≤ 2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct :=
    mul_nonneg (by positivity) Manuscript.oddPrime_product_pos.le
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right _ _) 1) positive).trans bound

private theorem centralSwitched_volume_eq_actual (N : ℕ) :
    upperSwitchSelbergVolume 1 (upperSwitchSelbergCutoff (log (N : ℝ))) =
      sprintTailSwitchedAllOddVolume N := by
  unfold upperSwitchSelbergVolume sprintTailSwitchedAllOddVolume
  apply prod_congr
  · ext p
    simp only [mem_filter, mem_upperSwitchSelbergOddPrimes, mem_range, Nat.lt_succ_iff,
      upperSwitchSelbergCutoff]
    constructor
    · rintro ⟨⟨prime, odd, below⟩, _⟩
      exact ⟨Nat.le_floor below, odd, prime⟩
    · rintro ⟨below, odd, prime⟩
      refine ⟨⟨prime, odd, (Nat.le_floor_iff' prime.ne_zero).mp below⟩, ?_⟩
      exact fun divides => prime.ne_one (Nat.dvd_one.mp divides)
  · intro p _
    rfl

/-- The exact four-factor physical switched volume through the prime cutoff. -/
theorem centralSwitched_allActiveVolume_lower [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) ≤ (5 / 16) * switchedAllActiveTailVolume N := by
  intro length
  let cutoff := upperSwitchSelbergCutoff length
  have lengthPositive : 0 < length := by dsimp only [length]; linarith only [lower]
  have logarithm : log cutoff = (3 / 32) * length := log_exp _
  have root : sqrt cutoff = exp (((3 / 32) * length) / 2) := by
    unfold cutoff upperSwitchSelbergCutoff
    exact (exp_half _).symm
  have endpoint := (ordinaryRationalExp_sound (argument := (135 / 16 : ℚ)) (scale := 9) (terms := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at endpoint
  have cutoffLower : (4500 : ℝ) ≤ cutoff := by
    unfold cutoff upperSwitchSelbergCutoff
    exact (show (4500 : ℝ) ≤ exp (135 / 16) by linarith only [endpoint]).trans
      (exp_le_exp.mpr (by dsimp only [length]; linarith only [lower]))
  have known := centralSwitched_volumeOnCutoff cutoffLower
  have fee : 2 / (sqrt cutoff * log cutoff) =
      2 * exp (-((3 / 32) * length) / 2) / ((3 / 32) * length) := by
    rw [root, logarithm, show -((3 / 32) * length) / 2 = -(((3 / 32) * length) / 2) by ring, exp_neg]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [fee, logarithm, centralSwitched_volume_eq_actual N,
    sprintTailSwitched_allOddVolume_eq (N := N) (cutoffLower.trans' (by norm_num))] at known
  unfold upperSwitchEulerError
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3 / 32) lengthPositive)).mpr
  exact known.trans_eq (mul_comm _ _)

#print axioms centralSwitched_allActiveVolume_lower

end

end UnifiedSievePilot


