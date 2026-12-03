import ChenSections.UpperMass

namespace ChenSections.MiddleRevised

open MeasureTheory Real Set intervalIntegral
open scoped BigOperators

noncomputable section

private theorem commonFrequency_invSquare_intervalIntegrable {lower upper : ℝ}
    (lowerPos : 0 < lower) (ordered : lower ≤ upper) :
    IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume lower upper := by
  have continuous : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Icc lower upper) :=
    (continuousOn_id.pow 2).inv₀ (fun _ member => pow_ne_zero _ (lowerPos.trans_le member.1).ne')
  exact continuous.intervalIntegrable_of_Icc ordered

private theorem commonFrequency_cut_invSquare_integral {lower upper q : ℝ}
    (lowerPos : 0 < lower) (lowerGate : lower < q) (upperGate : q ≤ upper) :
    (∫ t in lower..upper, if q < t then (t ^ 2)⁻¹ else 0) = q⁻¹ - upper⁻¹ := by
  have indicator_eq : (fun t : ℝ => if q < t then (t ^ 2)⁻¹ else 0) =
      (Ioi q).indicator (fun t : ℝ => (t ^ 2)⁻¹) := by
    funext t
    simp only [Set.indicator_apply, mem_Ioi]
  have intersection : Ioc lower upper ∩ Ioi q = Ioc q upper := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lowerGate.trans h.1, h.2⟩, h.1⟩⟩
  rw [indicator_eq, intervalIntegral.integral_of_le (lowerGate.le.trans upperGate),
    setIntegral_indicator measurableSet_Ioi, intersection, ← intervalIntegral.integral_of_le upperGate]
  exact UpperMass.inverseSquareIntegral (lowerPos.trans lowerGate) ((lowerPos.trans lowerGate).trans_le upperGate)

/-- Weight the primitive large-sieve prefix estimate by `1/q` on `(lower, upper]`. -/
theorem commonFrequency_reciprocal_prefix_le (denominators : Finset ℕ) (energy : ℕ → ℝ)
    {lower upper constant mass : ℝ} (lowerPos : 0 < lower) (ordered : lower ≤ upper)
    (support : ∀ q ∈ denominators, lower < (q : ℝ) ∧ (q : ℝ) ≤ upper)
    (energyNonneg : ∀ q ∈ denominators, 0 ≤ energy q)
    (prefixBound : ∀ t ∈ Icc lower upper,
      (∑ q ∈ denominators.filter (fun q : ℕ => (q : ℝ) ≤ t), energy q) ≤ (t ^ 2 + constant) * mass) :
    (∑ q ∈ denominators, energy q / (q : ℝ)) ≤ mass * (2 * upper - lower + constant / lower) := by
  classical
  have upperPos := lowerPos.trans_le ordered
  have inverseIntegrable := commonFrequency_invSquare_intervalIntegrable lowerPos ordered
  have termIntegrable (q : ℕ) : IntervalIntegrable
      (fun t => if (q : ℝ) < t then energy q * (t ^ 2)⁻¹ else 0) volume lower upper := by
    have indicatorEq : (fun t : ℝ => if (q : ℝ) < t then energy q * (t ^ 2)⁻¹ else 0) =
        (Ioi (q : ℝ)).indicator (fun t => energy q * (t ^ 2)⁻¹) := by
      funext t
      by_cases member : t ∈ Ioi (q : ℝ)
      · rw [Set.indicator_of_mem member, if_pos (Set.mem_Ioi.mp member)]
      · rw [Set.indicator_of_notMem member, if_neg (fun h => member (Set.mem_Ioi.mpr h))]
    rw [indicatorEq]
    exact intervalIntegrable_iff.mpr ((inverseIntegrable.const_mul (energy q)).def'.indicator measurableSet_Ioi)
  have sumIntegrable : IntervalIntegrable
      (fun t : ℝ => ∑ q ∈ denominators, if (q : ℝ) < t then energy q * (t ^ 2)⁻¹ else 0) volume lower upper := by
    convert (IntervalIntegrable.sum denominators (fun q _ => termIntegrable q)) using 1
    funext t
    simp only [Finset.sum_apply]
  have capIntegrable : IntervalIntegrable (fun t => mass * (1 + constant * (t ^ 2)⁻¹)) volume lower upper :=
    (intervalIntegrable_const.add (inverseIntegrable.const_mul constant)).const_mul mass
  have fullPrefix : (∑ q ∈ denominators, energy q) ≤ (upper ^ 2 + constant) * mass := by
    have filter_eq : denominators.filter (fun q : ℕ => (q : ℝ) ≤ upper) = denominators :=
      Finset.filter_eq_self.mpr (fun q member => (support q member).2)
    simpa only [filter_eq] using prefixBound upper ⟨ordered, le_rfl⟩
  have pointwise (t : ℝ) (member : t ∈ Icc lower upper) :
      (∑ q ∈ denominators, if (q : ℝ) < t then energy q * (t ^ 2)⁻¹ else 0) ≤
        mass * (1 + constant * (t ^ 2)⁻¹) := by
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have prefixLe : (∑ q ∈ denominators.filter (fun q : ℕ => (q : ℝ) < t), energy q) ≤
        ∑ q ∈ denominators.filter (fun q : ℕ => (q : ℝ) ≤ t), energy q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q present
        obtain ⟨inside, below⟩ := Finset.mem_filter.mp present
        exact Finset.mem_filter.mpr ⟨inside, below.le⟩
      · intro q present _
        exact energyNonneg q (Finset.mem_filter.mp present).1
    have tsqPos : 0 < t ^ 2 := sq_pos_of_pos (lowerPos.trans_le member.1)
    calc
      _ ≤ ((t ^ 2 + constant) * mass) * (t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (prefixLe.trans (prefixBound t member)) (inv_nonneg.mpr tsqPos.le)
      _ = mass * (t ^ 2 * (t ^ 2)⁻¹ + constant * (t ^ 2)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ tsqPos.ne']
  have integralBound := intervalIntegral.integral_mono_on ordered sumIntegrable capIntegrable pointwise
  have capIntegral : (∫ t in lower..upper, mass * (1 + constant * (t ^ 2)⁻¹)) =
      mass * (upper - lower + constant * (lower⁻¹ - upper⁻¹)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (inverseIntegrable.const_mul constant),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      UpperMass.inverseSquareIntegral lowerPos upperPos]
    simp only [smul_eq_mul, mul_one]
  calc
    _ = (∑ q ∈ denominators, energy q) / upper +
        (∫ t in lower..upper, ∑ q ∈ denominators, if (q : ℝ) < t then energy q * (t ^ 2)⁻¹ else 0) := by
      rw [intervalIntegral.integral_finsetSum (fun q _ => termIntegrable q), Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q member
      have factor : (fun t : ℝ => if (q : ℝ) < t then energy q * (t ^ 2)⁻¹ else 0) =
          fun t => energy q * (if (q : ℝ) < t then (t ^ 2)⁻¹ else 0) := by
        funext t
        simp only [mul_ite, mul_zero]
      rw [factor, intervalIntegral.integral_const_mul,
        commonFrequency_cut_invSquare_integral lowerPos (support q member).1 (support q member).2]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ ((upper ^ 2 + constant) * mass) / upper +
        mass * (upper - lower + constant * (lower⁻¹ - upper⁻¹)) :=
      add_le_add (div_le_div_of_nonneg_right fullPrefix upperPos.le) (integralBound.trans_eq capIntegral)
    _ = _ := by
      field_simp [upperPos.ne', lowerPos.ne']
      ring

/-- Above `F/√m`, the Selberg coefficient bound `K/φ(q)` yields the
exact long-column charge `2KU` per unit mass. -/
theorem commonFrequency_high_weighted_prefix_le (denominators : Finset ℕ) {F m U K mass : ℝ}
    (FPos : 0 < F) (mPos : 0 < m) (ordered : F / sqrt m ≤ U) (K_nonneg : 0 ≤ K)
    (support : ∀ q ∈ denominators, F / sqrt m < (q : ℝ) ∧ (q : ℝ) ≤ U)
    (energy coefficient : ℕ → ℝ) (energyNonneg : ∀ q ∈ denominators, 0 ≤ energy q)
    (coefficientBound : ∀ q ∈ denominators, coefficient q ≤ K / (q.totient : ℝ))
    (prefixBound : ∀ t ∈ Icc (F / sqrt m) U,
      (∑ q ∈ denominators.filter (fun q : ℕ => (q : ℝ) ≤ t), ((q : ℝ) / q.totient) * energy q) ≤
        (t ^ 2 + F ^ 2 / m) * mass) :
    (∑ q ∈ denominators, coefficient q * energy q) ≤ 2 * K * U * mass := by
  have gatePos : 0 < F / sqrt m := div_pos FPos (Real.sqrt_pos.2 mPos)
  have gateIdentity : F ^ 2 / m / (F / sqrt m) = F / sqrt m := by
    calc
      _ = (F / sqrt m) ^ 2 / (F / sqrt m) := by rw [div_pow, Real.sq_sqrt mPos.le]
      _ = _ := by field_simp [FPos.ne', (Real.sqrt_pos.2 mPos).ne']
  have bound := commonFrequency_reciprocal_prefix_le denominators (fun q => ((q : ℝ) / q.totient) * energy q)
    gatePos ordered support (fun q member => mul_nonneg (by positivity) (energyNonneg q member)) prefixBound
  rw [gateIdentity, sub_add_cancel] at bound
  calc
    _ ≤ ∑ q ∈ denominators, (K / (q.totient : ℝ)) * energy q :=
      Finset.sum_le_sum (fun q member => mul_le_mul_of_nonneg_right (coefficientBound q member) (energyNonneg q member))
    _ = K * (∑ q ∈ denominators, (((q : ℝ) / q.totient) * energy q) / (q : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q member
      have qPos : (0 : ℝ) < q := gatePos.trans (support q member).1
      have totientPos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.cast_pos.mp qPos))
      field_simp [qPos.ne', totientPos.ne']
    _ ≤ K * (mass * (2 * U)) := mul_le_mul_of_nonneg_left bound K_nonneg
    _ = _ := by ring

#print axioms commonFrequency_reciprocal_prefix_le
#print axioms commonFrequency_high_weighted_prefix_le

/-- The reciprocal weight on a half-open interval converts its affine counting bound to the R009 length charge. -/
theorem commonFrequency_reciprocal_affine_prefix_le (points : Finset ℕ) (weight : ℕ → ℝ)
    {lower upper density error : ℝ} (lowerPos : 0 < lower) (ordered : lower ≤ upper)
    (support : ∀ n ∈ points, lower < (n : ℝ) ∧ (n : ℝ) ≤ upper)
    (nonneg : ∀ n ∈ points, 0 ≤ weight n)
    (prefixBound : ∀ x ∈ Icc lower upper,
      (∑ n ∈ points.filter (fun n : ℕ => (n : ℝ) ≤ x), weight n) ≤ density * (x - lower) + error) :
    (∑ n ∈ points, weight n / (n : ℝ)) ≤ density * log (upper / lower) + error / lower := by
  classical
  have upperPos := lowerPos.trans_le ordered
  have inverseSquare := commonFrequency_invSquare_intervalIntegrable lowerPos ordered
  have inverse : IntervalIntegrable (fun x : ℝ => x⁻¹) volume lower upper :=
    ((continuousOn_id : ContinuousOn (fun x : ℝ => x) (Icc lower upper)).inv₀
      (fun x member => (lowerPos.trans_le (Set.mem_Icc.mp member).1).ne')).intervalIntegrable_of_Icc ordered
  have each (n : ℕ) : IntervalIntegrable
      (fun x : ℝ => if (n : ℝ) < x then weight n * (x ^ 2)⁻¹ else 0) volume lower upper := by
    have indicatorEq : (fun x : ℝ => if (n : ℝ) < x then weight n * (x ^ 2)⁻¹ else 0) =
        (Ioi (n : ℝ)).indicator (fun x => weight n * (x ^ 2)⁻¹) := by
      funext x
      by_cases member : x ∈ Ioi (n : ℝ)
      · rw [Set.indicator_of_mem member, if_pos (Set.mem_Ioi.mp member)]
      · rw [Set.indicator_of_notMem member, if_neg (fun h => member (Set.mem_Ioi.mpr h))]
    rw [indicatorEq]
    exact intervalIntegrable_iff.mpr ((inverseSquare.const_mul (weight n)).def'.indicator measurableSet_Ioi)
  have integrated : IntervalIntegrable
      (fun x : ℝ => ∑ n ∈ points, if (n : ℝ) < x then weight n * (x ^ 2)⁻¹ else 0) volume lower upper := by
    convert (IntervalIntegrable.sum points (fun n _ => each n)) using 1
    funext x
    simp only [Finset.sum_apply]
  let cap (x : ℝ) := density * x⁻¹ + (error - density * lower) * (x ^ 2)⁻¹
  have capIntegrable : IntervalIntegrable cap volume lower upper :=
    (inverse.const_mul density).add (inverseSquare.const_mul (error - density * lower))
  have pointwise (x : ℝ) (member : x ∈ Icc lower upper) :
      (∑ n ∈ points, if (n : ℝ) < x then weight n * (x ^ 2)⁻¹ else 0) ≤ cap x := by
    have xPos := lowerPos.trans_le member.1
    have inclusion : points.filter (fun n : ℕ => (n : ℝ) < x) ⊆ points.filter (fun n : ℕ => (n : ℝ) ≤ x) := by
      intro n indexed
      obtain ⟨inPoints, before⟩ := Finset.mem_filter.mp indexed
      exact Finset.mem_filter.mpr ⟨inPoints, before.le⟩
    have mass := (Finset.sum_le_sum_of_subset_of_nonneg (f := weight) inclusion
      (fun n indexed _ => nonneg n (Finset.mem_filter.mp indexed).1)).trans (prefixBound x member)
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    calc
      _ ≤ (density * (x - lower) + error) * (x ^ 2)⁻¹ := mul_le_mul_of_nonneg_right mass (by positivity)
      _ = _ := by dsimp only [cap]; field_simp [xPos.ne']; ring
  have integralBound := intervalIntegral.integral_mono_on ordered integrated capIntegrable pointwise
  have avoidsZero : (0 : ℝ) ∉ uIcc lower upper := by rw [uIcc_of_le ordered]; exact fun h => lowerPos.not_ge h.1
  have capIntegral : (∫ x in lower..upper, cap x) =
      density * log (upper / lower) + (error - density * lower) * (lower⁻¹ - upper⁻¹) := by
    dsimp only [cap]
    rw [intervalIntegral.integral_add (inverse.const_mul density) (inverseSquare.const_mul (error - density * lower)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_inv avoidsZero,
      UpperMass.inverseSquareIntegral lowerPos upperPos]
  have fullSum : (∑ n ∈ points, weight n) ≤ density * (upper - lower) + error := by
    have filter_eq : points.filter (fun n : ℕ => (n : ℝ) ≤ upper) = points :=
      Finset.filter_eq_self.mpr (fun n member => (support n member).2)
    simpa only [filter_eq] using prefixBound upper ⟨ordered, le_rfl⟩
  calc
    _ = (∑ n ∈ points, weight n) / upper +
        (∫ x in lower..upper, ∑ n ∈ points, if (n : ℝ) < x then weight n * (x ^ 2)⁻¹ else 0) := by
      rw [intervalIntegral.integral_finsetSum (fun n _ => each n), Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n member
      have factor : (fun x : ℝ => if (n : ℝ) < x then weight n * (x ^ 2)⁻¹ else 0) =
          fun x => weight n * (if (n : ℝ) < x then (x ^ 2)⁻¹ else 0) := by
        funext x
        simp only [mul_ite, mul_zero]
      rw [factor, intervalIntegral.integral_const_mul,
        commonFrequency_cut_invSquare_integral lowerPos (support n member).1 (support n member).2]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ (density * (upper - lower) + error) / upper +
        (density * log (upper / lower) + (error - density * lower) * (lower⁻¹ - upper⁻¹)) :=
      add_le_add (div_le_div_of_nonneg_right fullSum upperPos.le) (integralBound.trans_eq capIntegral)
    _ = _ := by field_simp [lowerPos.ne', upperPos.ne']; ring

#print axioms commonFrequency_reciprocal_affine_prefix_le

end

end ChenSections.MiddleRevised
