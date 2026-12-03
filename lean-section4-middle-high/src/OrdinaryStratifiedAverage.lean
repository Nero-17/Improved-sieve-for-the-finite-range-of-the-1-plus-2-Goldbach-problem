import RosserAverage
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

def ordinaryStratum (part : Fin 16) : Set ℝ :=
  Ioc ((part.val : ℝ) / 16) (((part.val : ℝ) + 1) / 16)

private theorem ordinaryStratum_endpoint (part : Fin 16) : ((part.val : ℝ) + 1) / 16 ≤ 1 := by
  have upper : (part.val : ℝ) + 1 ≤ 16 := by exact_mod_cast Nat.succ_le_of_lt part.isLt
  linarith only [upper]

private theorem ordinaryStratum_subset (part : Fin 16) : ordinaryStratum part ⊆ Icc (0 : ℝ) 1 := by
  intro x member
  exact ⟨(div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans member.1.le,
    member.2.trans (ordinaryStratum_endpoint part)⟩

private theorem ordinaryEval_measurePreserving (coordinates : Finset ℕ) (axis : ↥coordinates) :
    MeasurePreserving (fun sample : ↥coordinates → ℝ => sample axis) (uniformLabelDraws coordinates)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  let marginal : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have marginalProbability : IsProbabilityMeasure marginal :=
    ⟨by rw [show marginal Set.univ = _ by rfl, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  exact @measurePreserving_eval _ _ _ _ (fun _ : ↥coordinates => marginal) (fun _ => marginalProbability) axis

/-- Every stratum of a chosen coordinate has mass exactly one sixteenth under
the actual product law used to average the Rosser weights. -/
theorem ordinaryStratum_measure (coordinates : Finset ℕ) (axis : ↥coordinates) (part : Fin 16) :
    (uniformLabelDraws coordinates).real ((fun x => x axis) ⁻¹' ordinaryStratum part) = 1 / 16 := by
  have measurable : MeasurableSet (ordinaryStratum part) := measurableSet_Ioc
  rw [(ordinaryEval_measurePreserving coordinates axis).measureReal_preimage measurable.nullMeasurableSet]
  rw [Measure.real_def, Measure.restrict_apply measurable, Set.inter_eq_left.mpr (ordinaryStratum_subset part)]
  unfold ordinaryStratum
  rw [Real.volume_Ioc]
  have difference : ((part.val : ℝ) + 1) / 16 - (part.val : ℝ) / 16 = 1 / 16 := by ring
  rw [difference, ENNReal.toReal_ofReal (by norm_num)]

theorem ordinaryDraws_unit_ae (coordinates : Finset ℕ) :
    ∀ᵐ points ∂uniformLabelDraws coordinates, ∀ p, 0 ≤ sieveSample coordinates points p ∧
      sieveSample coordinates points p ≤ 1 := by
  let marginal : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have within : ∀ᵐ x ∂marginal, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have point (axis : ↥coordinates) : ∀ᵐ sample ∂uniformLabelDraws coordinates,
      sample axis ∈ Icc (0 : ℝ) 1 :=
    (ordinaryEval_measurePreserving coordinates axis).quasiMeasurePreserving.ae within
  have simultaneous := Filter.eventually_all.mpr point
  exact simultaneous.mono (fun x bounded p => by
    by_cases member : p ∈ coordinates
    · simpa only [sieveSample, dite_eq_left member, mem_Icc] using bounded ⟨p, member⟩
    · simp [sieveSample, member])

theorem ordinaryPilot_coordinateLabel_mono {length : ℝ} (positive : 0 < length)
    {p : ℕ} (primeLower : 2 < p) {first second : ℕ → ℝ}
    (ordered : first p ≤ second p) (last : second p ≤ 1) :
    ordinaryPhysicalLabel length first p / length ≤ ordinaryPhysicalLabel length second p / length := by
  unfold ordinaryPhysicalLabel
  apply div_le_div_of_nonneg_right _ positive.le
  have primeLarge : (2 : ℝ) < p := by exact_mod_cast primeLower
  have denomPositive : 0 < (p : ℝ) - 1 := by linarith only [primeLarge]
  have denominatorOrder :
      1 - second p / ((p : ℝ) - 1) ≤ 1 - first p / ((p : ℝ) - 1) :=
    sub_le_sub_left (div_le_div_of_nonneg_right ordered denomPositive.le) _
  have localFactor : 0 < 1 - second p / ((p : ℝ) - 1) := by
    apply sub_pos.mpr ((div_lt_one denomPositive).mpr _)
    linarith only [primeLarge, last]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg (by norm_num) positive.le) (ordinaryPrimeVolumeBefore_pos _).le)
    (mul_pos (ordinaryPrimeVolumeBefore_pos _) localFactor)
    (mul_le_mul_of_nonneg_left denominatorOrder (ordinaryPrimeVolumeBefore_pos _).le)

private theorem ordinaryStratum_exists {x : ℝ} (positive : 0 < x) (upper : x ≤ 1) :
    ∃ part : Fin 16, x ∈ ordinaryStratum part := by
  let ceil := ⌈16 * x⌉₊
  have large : 0 < ceil := Nat.lt_ceil.mpr (by simpa using mul_pos (by norm_num : (0 : ℝ) < 16) positive)
  have small : ceil ≤ 16 := Nat.ceil_le.mpr (by norm_num; linarith only [upper])
  have less : ceil - 1 < ceil := by omega
  let part : Fin 16 := ⟨ceil - 1, less.trans_le small⟩
  refine ⟨part, ?_⟩
  have under : ((ceil - 1 : ℕ) : ℝ) < 16 * x := Nat.lt_ceil.mp less
  have over : 16 * x ≤ (ceil : ℝ) := Nat.le_ceil (16 * x)
  have cast : ((ceil - 1 : ℕ) : ℝ) + 1 = (ceil : ℝ) := by
    exact_mod_cast (show ceil - 1 + 1 = ceil by omega)
  change ((ceil - 1 : ℕ) : ℝ) / 16 < x ∧ x ≤ (((ceil - 1 : ℕ) : ℝ) + 1) / 16
  exact ⟨by linarith only [under], by linarith only [cast, over]⟩

private theorem ordinaryStratum_unique {x : ℝ} {first second : Fin 16}
    (firstMem : x ∈ ordinaryStratum first) (secondMem : x ∈ ordinaryStratum second) : first = second := by
  have impossible (lo hi : Fin 16) (order : lo < hi)
      (loMem : x ∈ ordinaryStratum lo) (hiMem : x ∈ ordinaryStratum hi) : False := by
    have natOrder : lo.val + 1 ≤ hi.val := Nat.succ_le_of_lt order
    have castOrder : (lo.val : ℝ) + 1 ≤ (hi.val : ℝ) := by exact_mod_cast natOrder
    have upper : x ≤ ((lo.val : ℝ) + 1) / 16 := loMem.2
    have lower : (hi.val : ℝ) / 16 < x := hiMem.1
    linarith only [castOrder, upper, lower]
  rcases lt_trichotomy first second with before | equal | after
  · exact (impossible first second before firstMem secondMem).elim
  · exact equal
  · exact (impossible second first after secondMem firstMem).elim

private theorem ordinaryDraws_positive_ae (coordinates : Finset ℕ) (axis : ↥coordinates) :
    ∀ᵐ sample ∂uniformLabelDraws coordinates, 0 < sample axis := by
  let marginal : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have within : ∀ᵐ x ∂marginal, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have zeroVolume : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simpa using (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
  have zeroNull : ∀ᵐ x ∂marginal, x ≠ 0 := ae_restrict_of_ae zeroVolume
  exact (ordinaryEval_measurePreserving coordinates axis).quasiMeasurePreserving.ae
    ((within.and zeroNull).mono (fun _ ⟨bounded, nonzero⟩ => lt_of_le_of_ne bounded.1 nonzero.symm))

private def ordinaryStratifiedIndicator (chosen : Finset (Fin 16)) (value : ℝ) : ℝ :=
  ∑ part ∈ chosen, (ordinaryStratum part).indicator (fun _ => 1) value

private theorem ordinaryStratifiedIndicator_eq (chosen : Finset (Fin 16)) {x : ℝ} {part : Fin 16}
    (inPart : x ∈ ordinaryStratum part) :
    ordinaryStratifiedIndicator chosen x = if part ∈ chosen then 1 else 0 := by
  classical
  unfold ordinaryStratifiedIndicator
  by_cases included : part ∈ chosen
  · rw [if_pos included, Finset.sum_eq_single_of_mem part included]
    · exact Set.indicator_of_mem inPart _
    · intro other _ different
      exact Set.indicator_of_notMem (fun same => different (ordinaryStratum_unique same inPart)) _
  · rw [if_neg included]
    apply Finset.sum_eq_zero
    intro other otherMem
    exact Set.indicator_of_notMem
      (fun same => included ((ordinaryStratum_unique same inPart) ▸ otherMem)) _

private theorem ordinaryStratifiedIndicator_integral (coordinates : Finset ℕ) (axis : ↥coordinates)
    (chosen : Finset (Fin 16)) :
    Integrable (fun sample => ordinaryStratifiedIndicator chosen (sample axis)) (uniformLabelDraws coordinates) ∧
      (∫ sample, ordinaryStratifiedIndicator chosen (sample axis) ∂uniformLabelDraws coordinates) =
        (chosen.card : ℝ) / 16 := by
  letI : IsProbabilityMeasure (uniformLabelDraws coordinates) := uniformLabelDraws_probability coordinates
  have measured (part : Fin 16) : MeasurableSet ((fun x : ↥coordinates → ℝ => x axis) ⁻¹' ordinaryStratum part) :=
    measurableSet_Ioc.preimage (measurable_pi_apply axis)
  have integrable (part : Fin 16) :
      Integrable (fun sample : ↥coordinates → ℝ => (ordinaryStratum part).indicator (fun _ => (1 : ℝ)) (sample axis))
        (uniformLabelDraws coordinates) := by
    have indicator := (integrable_const (μ := uniformLabelDraws coordinates) (1 : ℝ)).indicator (measured part)
    convert indicator using 1
    ext sample
    by_cases member : sample axis ∈ ordinaryStratum part <;> simp [Set.indicator_apply, member]
  have contribution (part : Fin 16) :
      (∫ sample : ↥coordinates → ℝ, (ordinaryStratum part).indicator (fun _ => (1 : ℝ)) (sample axis)
        ∂uniformLabelDraws coordinates) = (1 : ℝ) / 16 := by
    rw [← ordinaryStratum_measure coordinates axis part]
    convert integral_indicator_const (μ := uniformLabelDraws coordinates) (1 : ℝ) (measured part) using 1
    · congr 1
    · simp [smul_eq_mul]
  constructor
  · exact integrable_finsetSum chosen (fun part _ => integrable part)
  · unfold ordinaryStratifiedIndicator
    rw [integral_finsetSum chosen (fun part _ => integrable part)]
    simp only [contribution, Finset.sum_const, nsmul_eq_mul]
    ring

/-- Integrate a per-divisor acceptance test with the 16 axis slabs. The earlier
test coordinates may use their full endpoint bounds in both implications. -/
theorem ordinaryStratifiedAcceptance (coordinates : Finset ℕ) (axis : ↥coordinates)
    (accepted : Set (↥coordinates → ℝ)) (measurable : MeasurableSet accepted)
    (certain possible : Finset (Fin 16))
    (lower : ∀ sample : ↥coordinates → ℝ, (∀ p, 0 ≤ sieveSample coordinates sample p ∧
      sieveSample coordinates sample p ≤ 1) → ∀ part ∈ certain,
        sample axis ∈ ordinaryStratum part → sample ∈ accepted)
    (upper : ∀ sample : ↥coordinates → ℝ, (∀ p, 0 ≤ sieveSample coordinates sample p ∧
      sieveSample coordinates sample p ≤ 1) → ∀ part, sample axis ∈ ordinaryStratum part →
        sample ∈ accepted → part ∈ possible) :
    (certain.card : ℝ) / 16 ≤ (uniformLabelDraws coordinates).real accepted ∧
      (uniformLabelDraws coordinates).real accepted ≤ (possible.card : ℝ) / 16 := by
  classical
  let μ := uniformLabelDraws coordinates
  letI : IsProbabilityMeasure μ := uniformLabelDraws_probability coordinates
  have eventIntegrable := (integrable_const (μ := μ) (1 : ℝ)).indicator measurable
  have eventIntegral : (∫ sample, accepted.indicator (fun _ => (1 : ℝ)) sample ∂μ) = μ.real accepted := by
    rw [integral_indicator_const 1 measurable, smul_eq_mul, mul_one]
  have weightsLower := ordinaryStratifiedIndicator_integral coordinates axis certain
  have weightsUpper := ordinaryStratifiedIndicator_integral coordinates axis possible
  have jointly := (ordinaryDraws_unit_ae coordinates).and (ordinaryDraws_positive_ae coordinates axis)
  have pointwise (sample : ↥coordinates → ℝ)
      (unit : ∀ p, 0 ≤ sieveSample coordinates sample p ∧ sieveSample coordinates sample p ≤ 1)
      (positive : 0 < sample axis) :
      ordinaryStratifiedIndicator certain (sample axis) ≤ accepted.indicator (fun _ => (1 : ℝ)) sample ∧
        accepted.indicator (fun _ => (1 : ℝ)) sample ≤ ordinaryStratifiedIndicator possible (sample axis) := by
    have axisUpper : sample axis ≤ 1 := by
      simpa only [sieveSample, dif_pos axis.property, Subtype.coe_eta] using (unit axis.val).2
    obtain ⟨part, inPart⟩ := ordinaryStratum_exists positive axisUpper
    rw [ordinaryStratifiedIndicator_eq certain inPart, ordinaryStratifiedIndicator_eq possible inPart]
    by_cases inEvent : sample ∈ accepted
    · by_cases inCertain : part ∈ certain <;> simp [inEvent, inCertain, upper sample unit part inPart inEvent]
    · have notCertain : part ∉ certain := fun member => inEvent (lower sample unit part member inPart)
      by_cases inPossible : part ∈ possible <;> simp [inEvent, notCertain, inPossible]
  have first := integral_mono_ae weightsLower.1 eventIntegrable
    (jointly.mono (fun sample ⟨unit, positive⟩ => (pointwise sample unit positive).1))
  have last := integral_mono_ae eventIntegrable weightsUpper.1
    (jointly.mono (fun sample ⟨unit, positive⟩ => (pointwise sample unit positive).2))
  rw [weightsLower.2, eventIntegral] at first
  rw [weightsUpper.2, eventIntegral] at last
  exact ⟨first, last⟩

def ordinaryLowerSlabSample (axis : ℕ) (part : Fin 16) (p : ℕ) : ℝ :=
  if p = axis then (part.val : ℝ) / 16 else 0

def ordinaryUpperSlabSample (axis : ℕ) (part : Fin 16) (p : ℕ) : ℝ :=
  if p = axis then ((part.val : ℝ) + 1) / 16 else 1

private theorem ordinary_measurable_acceptance (coordinates : Finset ℕ)
    (parity : OrdinaryParity) (length level : ℝ) (word : List ℕ) :
    MeasurableSet {sample : ↥coordinates → ℝ | ordinaryRosserPasses parity
      (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level word} := by
  have measured (p : ℕ) : Measurable (fun sample : ↥coordinates → ℝ =>
      ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) := by
    have coord : Measurable (fun sample : ↥coordinates → ℝ => sieveSample coordinates sample p) := by
      by_cases member : p ∈ coordinates
      · simpa [sieveSample, member] using (measurable_pi_apply (⟨p, member⟩ : ↥coordinates) :
          Measurable (fun sample : ↥coordinates → ℝ => sample ⟨p, member⟩))
      · simp [sieveSample, member]
    unfold ordinaryPhysicalLabel
    fun_prop
  have measuredFrom (list : List ℕ) :
      ∀ (position : ℕ) (preceding : (↥coordinates → ℝ) → ℝ), Measurable preceding →
      MeasurableSet {sample | ordinaryRosserPassesFrom parity
        (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level
        position (preceding sample) list} := by
    induction list with
    | nil => intro position preceding _; simp [ordinaryRosserPassesFrom]
    | cons p tail ih =>
      intro position preceding priorMeasurable
      have remaining := ih (position + 1) (fun s => preceding s +
        ordinaryPhysicalLabel length (sieveSample coordinates s) p / length)
        (priorMeasurable.add (measured p))
      by_cases tested : parity.tested position
      · simpa only [ordinaryRosserPassesFrom, tested, true_implies, Set.ofPred_and, Pi.add_apply, Pi.mul_apply] using
          (measurableSet_lt (priorMeasurable.add (measurable_const.mul (measured p))) measurable_const).inter remaining
      · simpa only [ordinaryRosserPassesFrom, tested, false_implies, true_and] using remaining
  exact measuredFrom word 1 (fun _ => 0) measurable_const

/-- The real random Rosser acceptance of a fixed divisor is bounded by
counting exact upper and lower tests on the 16 chosen-coordinate slabs. -/
theorem ordinaryStratifiedRosserProbability (coordinates : Finset ℕ) (axis : ↥coordinates)
    (parity : OrdinaryParity) {length level leftLevel rightLevel : ℝ}
    (positive : 0 < length) (left : leftLevel ≤ level) (right : level ≤ rightLevel)
    (word : List ℕ) (oddPrimes : ∀ p ∈ word, 2 < p) :
    let high := fun part p => ordinaryPhysicalLabel length (ordinaryUpperSlabSample axis part) p / length
    let low := fun part p => ordinaryPhysicalLabel length (ordinaryLowerSlabSample axis part) p / length
    let certain := Finset.univ.filter (fun part => ordinaryRosserPasses parity (high part) leftLevel word)
    let possible := Finset.univ.filter (fun part => ordinaryRosserPasses parity (low part) rightLevel word)
    let accepted := {sample : ↥coordinates → ℝ | ordinaryRosserPasses parity
      (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level word}
    (certain.card : ℝ) / 16 ≤ (uniformLabelDraws coordinates).real accepted ∧
      (uniformLabelDraws coordinates).real accepted ≤ (possible.card : ℝ) / 16 := by
  classical
  dsimp only
  apply ordinaryStratifiedAcceptance coordinates axis _ (ordinary_measurable_acceptance coordinates parity length level word)
  · intro sample unit part inCertain inPart
    change ordinaryRosserPasses parity _ level word
    apply ordinaryRosserPasses_mono parity left _ (Finset.mem_filter.mp inCertain).2
    intro p member
    apply ordinaryPilot_coordinateLabel_mono positive (oddPrimes p member)
    · by_cases same : p = axis.val
      · subst p
        simpa only [ordinaryUpperSlabSample, ite_eq_left (rfl : axis.val = axis.val), if_true, sieveSample,
          dite_eq_left axis.property, Subtype.coe_eta]
          using inPart.2
      · simpa only [ordinaryUpperSlabSample, if_neg same] using (unit p).2
    · by_cases same : p = axis.val
      · simpa only [ordinaryUpperSlabSample, ite_eq_left same] using ordinaryStratum_endpoint part
      · simp only [ordinaryUpperSlabSample, if_neg same, le_rfl]
  · intro sample unit part inPart inEvent
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ordinaryRosserPasses_mono parity right
      (fun p member => ordinaryPilot_coordinateLabel_mono positive (oddPrimes p member)
        (show ordinaryLowerSlabSample axis part p ≤ sieveSample coordinates sample p from by
          by_cases same : p = axis.val
          · subst p
            simpa only [ordinaryLowerSlabSample, ite_eq_left (rfl : axis.val = axis.val), if_true, sieveSample,
              dite_eq_left axis.property, Subtype.coe_eta]
              using inPart.1.le
          · simpa only [ordinaryLowerSlabSample, if_neg same] using (unit p).1)
        (unit p).2) inEvent⟩

/-- Integrate the exact finite weighted Rosser sum term by term. Weights may
be signed, as in the principal summation, or nonnegative, as in the moments. -/
theorem ordinaryWeightedAcceptance_integral {divisor : Type*}
    (coordinates : Finset ℕ) (parity : OrdinaryParity) (length level : ℝ)
    (divisors : Finset divisor) (word : divisor → List ℕ) (weight : divisor → ℝ) :
    let accepted := fun d => {sample : ↥coordinates → ℝ | ordinaryRosserPasses parity
      (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level (word d)}
    let μ := uniformLabelDraws coordinates
    Integrable (fun x => ∑ d ∈ divisors, (accepted d).indicator (fun _ => weight d) x) μ ∧
      (∫ x, ∑ d ∈ divisors, (accepted d).indicator (fun _ => weight d) x ∂μ) =
        ∑ d ∈ divisors, (μ.real (accepted d)) * weight d := by
  dsimp only
  let μ := uniformLabelDraws coordinates
  letI : IsProbabilityMeasure μ := uniformLabelDraws_probability coordinates
  let accepted := fun d => {sample : ↥coordinates → ℝ | ordinaryRosserPasses parity
    (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level (word d)}
  have measurable (d : divisor) : MeasurableSet (accepted d) :=
    ordinary_measurable_acceptance coordinates parity length level (word d)
  have integrable (d : divisor) : Integrable ((accepted d).indicator (fun _ => weight d)) μ :=
    (integrable_const (weight d)).indicator (measurable d)
  constructor
  · exact integrable_finsetSum divisors (fun d _ => integrable d)
  · change (∫ x, ∑ d ∈ divisors, (accepted d).indicator (fun _ => weight d) x ∂μ) = _
    rw [integral_finsetSum divisors (fun d _ => integrable d)]
    apply Finset.sum_congr rfl
    intro d _
    rw [integral_indicator_const (weight d) (measurable d), smul_eq_mul]

#print axioms ordinaryStratifiedIndicator_integral
#print axioms ordinaryStratifiedAcceptance
#print axioms ordinaryStratifiedRosserProbability
#print axioms ordinaryWeightedAcceptance_integral

#print axioms ordinaryStratum_measure
#print axioms ordinaryDraws_unit_ae
#print axioms ordinaryPilot_coordinateLabel_mono

end

end UnifiedSievePilot
