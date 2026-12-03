import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ChenSections.UpperMass

/-! Section 3, the first even Rosser rejection. The index runs over primes
in decreasing order. Labels and the sifting level are divided by log x. -/

namespace ChenSections.UpperLabels

noncomputable section

open MeasureTheory
open scoped ENNReal

/-- The upper endpoint at prime index `i`. The next endpoint is its lower
endpoint. Thus this recursion is the successive prime product in `Jₓ/log x`. -/
def endpoint (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => endpoint g i * (1 - g i)

def window (g : ℕ → ℝ) (i : ℕ) : Set ℝ :=
  Set.Ioc (endpoint g (i + 1)) (endpoint g i)

theorem endpoint_pos (g : ℕ → ℝ) (hg : ∀ i, g i < 1) (i : ℕ) : 0 < endpoint g i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => exact mul_pos ih (sub_pos.mpr (hg i))

theorem endpoint_antitone (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1) :
    Antitone (endpoint g) := by
  apply antitone_nat_of_succ_le
  intro i
  change endpoint g i * (1 - g i) ≤ endpoint g i
  nlinarith [mul_pos (endpoint_pos g hg' i) (hg i)]

theorem uniqueWindow (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    {i j : ℕ} {t : ℝ} (hi : t ∈ window g i) (hj : t ∈ window g j) : i = j := by
  have hanti := endpoint_antitone g hg hg'
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt.mpr (hj.2.trans (hanti h))) hi.1)
  · exact h
  · exact False.elim ((not_lt.mpr (hi.2.trans (hanti h))) hj.1)

def density (g : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((endpoint g (i + 1) / g i) / t ^ 2)

def labelMeasure (g : ℕ → ℝ) (i : ℕ) : Measure ℝ :=
  (volume.restrict (window g i)).withDensity (density g i)

/-- Each of the two factors in the independent product is a probability
measure with exactly the manuscript's reciprocal-square density. -/
theorem labelMeasure_univ (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    (i : ℕ) : labelMeasure g i Set.univ = 1 := by
  have hp := endpoint_pos g hg' (i + 1)
  have hgi := hg i
  have hstep := endpoint_antitone g hg hg' (Nat.le_succ i)
  have hquot : endpoint g (i + 1) / (1 - g i) = endpoint g i := by
    change endpoint g i * (1 - g i) / (1 - g i) = endpoint g i
    field_simp [(sub_pos.mpr (hg' i)).ne']
  have hmass := UpperMass.primeLabelDensityIntegral hp hgi (hg' i)
  rw [hquot, intervalIntegral.integral_of_le hstep] at hmass
  have hc : ContinuousOn (fun t : ℝ => (endpoint g (i + 1) / g i) / t ^ 2)
      (Set.Icc (endpoint g (i + 1)) (endpoint g i)) := by
    apply continuousOn_const.div (continuousOn_id.pow 2)
    intro t ht
    exact pow_ne_zero 2 (hp.trans_le ht.1).ne'
  have hi : IntegrableOn (fun t : ℝ => (endpoint g (i + 1) / g i) / t ^ 2)
      (window g i) volume := hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (window g i)]
      (fun t : ℝ => (endpoint g (i + 1) / g i) / t ^ 2) := by
    apply ae_of_all
    intro t
    exact div_nonneg (div_nonneg hp.le hgi.le) (sq_nonneg t)
  unfold labelMeasure density
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  suffices h : ∫ t in window g i, endpoint g (i + 1) / g i / t ^ 2 = 1 by simp [h]
  simpa only [window, div_eq_mul_inv] using hmass

def rejected (s : ℝ) : Set (ℝ × ℝ) := {z | s ≤ z.1 + 3 * z.2}

def rejectedBox (g : ℕ → ℝ) (s : ℝ) (ij : ℕ × ℕ) : Set (ℝ × ℝ) :=
  rejected s ∩ (window g ij.1 ×ˢ window g ij.2)

def rejectionSimplex (s : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.2 ∧ z.2 < z.1 ∧ z.1 ≤ 1 ∧ s ≤ z.1 + 3 * z.2}

def simplexKernel (z : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (z.1 * z.2 ^ 2))

theorem measurable_rejected (s : ℝ) : MeasurableSet (rejected s) := by
  apply measurableSet_le measurable_const
  fun_prop

theorem measurable_rejectedBox (g : ℕ → ℝ) (s : ℝ) (ij : ℕ × ℕ) :
    MeasurableSet (rejectedBox g s ij) :=
  (measurable_rejected s).inter (measurableSet_Ioc.prod measurableSet_Ioc)

/-- The two labels have independent laws. Rewrite the probability of the
first even rejection as an integral over its precise half-open rectangle. -/
theorem probabilityOfRejection (g : ℕ → ℝ) (s : ℝ) (i j : ℕ) :
    ((labelMeasure g i).prod (labelMeasure g j)) (rejected s) =
      ∫⁻ z in rejectedBox g s (i, j), density g i z.1 * density g j z.2
        ∂((volume : Measure ℝ).prod volume) := by
  have hm (k : ℕ) : Measurable (density g k) := by unfold density; fun_prop
  unfold labelMeasure
  rw [prod_withDensity (hm i) (hm j), withDensity_apply _ (measurable_rejected s),
    Measure.prod_restrict, Measure.restrict_restrict (measurable_rejected s)]
  rfl

theorem weightedPairDensity (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    (i j : ℕ) {z : ℝ × ℝ} (hi : z.1 ∈ window g i) (hj : z.2 ∈ window g j) :
    ENNReal.ofReal (g i * g j / endpoint g (j + 1)) *
      (density g i z.1 * density g j z.2) ≤ simplexKernel z := by
  have hfirst := endpoint_pos g hg' (i + 1)
  have hlast := endpoint_pos g hg' (j + 1)
  have hx := hfirst.trans hi.1
  have hy := hlast.trans hj.1
  have hi' := hg i
  have hj' := hg j
  unfold density simplexKernel
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcancel : g i * g j / endpoint g (j + 1) *
      ((endpoint g (i + 1) / g i / z.1 ^ 2) * (endpoint g (j + 1) / g j / z.2 ^ 2)) =
      endpoint g (i + 1) / (z.1 ^ 2 * z.2 ^ 2) := by
    field_simp [hi'.ne', hj'.ne', hlast.ne', hx.ne', hy.ne']
  rw [hcancel]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (mul_nonneg hx.le (sq_nonneg z.2)) (sub_nonneg.mpr hi.1.le)]

theorem weightedPairProbability_le (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    (s : ℝ) (i j : ℕ) :
    ENNReal.ofReal (g i * g j / endpoint g (j + 1)) *
      ((labelMeasure g i).prod (labelMeasure g j)) (rejected s) ≤
      ∫⁻ z in rejectedBox g s (i, j), simplexKernel z ∂((volume : Measure ℝ).prod volume) := by
  rw [probabilityOfRejection, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (measurable_rejectedBox g s (i, j))
  intro z hz
  exact weightedPairDensity g hg hg' i j hz.2.1 hz.2.2

/-- Summing the actual first-rejection product probabilities over any
finite family of ordered prime pairs costs at most one simplex integral.
Endpoint exclusion in the individual windows makes the boxes disjoint. -/
theorem finitePairRejections_le (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i < 1)
    (s : ℝ) (pairs : Finset (ℕ × ℕ)) (horder : ∀ ij ∈ pairs, ij.1 < ij.2) :
    (∑ ij ∈ pairs, ENNReal.ofReal (g ij.1 * g ij.2 / endpoint g (ij.2 + 1)) *
      ((labelMeasure g ij.1).prod (labelMeasure g ij.2)) (rejected s)) ≤
      ∫⁻ z in rejectionSimplex s, simplexKernel z ∂((volume : Measure ℝ).prod volume) := by
  have hdisj : Set.PairwiseDisjoint (↑pairs) (rejectedBox g s) := by
    intro ij _ kl _ hne
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    exact hne (Prod.ext (uniqueWindow g hg hg' h₁.2.1 h₂.2.1)
      (uniqueWindow g hg hg' h₁.2.2 h₂.2.2))
  calc
    _ ≤ ∑ ij ∈ pairs, ∫⁻ z in rejectedBox g s ij, simplexKernel z
            ∂((volume : Measure ℝ).prod volume) :=
      Finset.sum_le_sum fun ij _ => weightedPairProbability_le g hg hg' s ij.1 ij.2
    _ = ∫⁻ z in ⋃ ij ∈ pairs, rejectedBox g s ij, simplexKernel z
            ∂((volume : Measure ℝ).prod volume) :=
      (lintegral_biUnion_finset hdisj (fun ij _ => measurable_rejectedBox g s ij) _).symm
    _ ≤ _ := by
      apply lintegral_mono_set
      intro z hz
      obtain ⟨ij, hij, hbox⟩ := Set.mem_iUnion₂.mp hz
      have hanti := endpoint_antitone g hg hg'
      exact ⟨(endpoint_pos g hg' _).trans hbox.2.2.1,
        (hbox.2.2.2.trans (hanti (horder ij hij))).trans_lt hbox.2.1.1,
        hbox.2.1.2.trans (hanti (Nat.zero_le _)), hbox.1⟩

end

end ChenSections.UpperLabels
