import ChenSections.UpperSupportProofTuples
import ChenSections.UpperMassProofAverage

namespace ChenSections.UpperMassProof

noncomputable section

open MeasureTheory Set UpperSupportProof

theorem measurable_sampleLabel (x : ℝ) (p : ℕ) :
    Measurable (fun sample => sampleLabel x sample p) := by
  by_cases h : p ∈ primeInterval 23 x
  · simpa only [sampleLabel, dite_eq_left h] using measurable_pi_apply (primeIndex x p h)
  · simpa only [sampleLabel, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Fin (sortedPrimes x).length → ℝ => (0:ℝ)))

theorem measurableSet_labelPasses (x s : ℝ) (selected : List ℕ) (p : ℕ) :
    MeasurableSet {sample | labelPasses (sampleLabel x sample) s selected p = true} := by
  have hsum (w : List ℕ) : Measurable (fun sample => (w.map (sampleLabel x sample)).sum) := by
    induction w with
    | nil => exact measurable_const
    | cons q qs ih => exact (measurable_sampleLabel x q).add ih
  simpa only [labelPasses,decide_eq_true_eq,Pi.add_apply,Pi.mul_apply] using
    measurableSet_lt ((hsum selected).add (measurable_const.mul (measurable_sampleLabel x p)))
      (measurable_const (a:=s))

/-- Multiplication by log x returns the physical labels of the manuscript. -/
theorem sampleLabel_window_ae (x : ℝ) (hx : 1 < x) :
    ∀ᵐ sample ∂allLabelLaw (sortedPrimes x).length (indexedDensity x),
      ∀ p ∈ primeInterval 23 x,
        sampleLabel x sample p * Real.log x ∈ Ioc (primeLabelLeft x p) (primeLabelRight x p) := by
  filter_upwards [allLabelLaw_windows (sortedPrimes x).length (indexedDensity x)
    (fun i => (indexed_density_range x i).1) (fun i => (indexed_density_range x i).2)] with σ h p hp
  let i := primeIndex x p hp
  have hw := (indexed_window_iff x i.val i.isLt hx (σ i)).mp (h i)
  simpa only [sampleLabel,dite_eq_left hp,i,primeAt_index] using hw

/-- Scaling every label and the pruning level by the same positive factor
leaves every Rosser branch unchanged. -/
theorem labelPasses_scale (label : ℕ → ℝ) (level c : ℝ) (hc : 0 < c) :
    labelPasses (fun p => label p * c) (level*c) = labelPasses label level := by
  funext w p
  have hsum (v : List ℕ) : (v.map (fun q => label q*c)).sum = (v.map label).sum*c := by
    induction v with
    | nil => simp
    | cons q qs ih => simp [ih,add_mul]
  unfold labelPasses
  rw [hsum, ← mul_assoc, ← add_mul]
  simp [mul_lt_mul_iff_left₀ hc]

theorem primeList_sieveProduct_pos (x : ℝ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x) : 0 < UpperMass.sieveProduct primeDensity ps := by
  induction ps with
  | nil => exact zero_lt_one
  | cons p ps ih =>
    apply mul_pos _ (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
    have h := (mem_primeInterval.mp (hp p List.mem_cons_self)).2.1
    unfold primeDensity
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

end
end ChenSections.UpperMassProof
