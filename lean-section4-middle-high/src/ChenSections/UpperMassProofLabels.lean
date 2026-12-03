import ChenSections.UpperLabels
import Mathlib.MeasureTheory.Integral.Pi

/-! Arbitrary finite first-rejection tuples of normalized prime labels. -/

namespace ChenSections.UpperMassProof

noncomputable section

open MeasureTheory Set UpperLabels
open scoped ENNReal

private def realDensity (g : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  (endpoint g (k+1) / g k) / t^2

private theorem density_nonneg (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (k : ℕ) (t : ℝ) : 0 ≤ realDensity g k t :=
  div_nonneg (div_nonneg (endpoint_pos g hg' _).le (hg k).le) (sq_nonneg t)

private theorem density_integrable (g : ℕ → ℝ) (hg' : ∀ i, g i < 1) (k : ℕ) :
    Integrable (realDensity g k) (volume.restrict (window g k)) := by
  have hc : ContinuousOn (realDensity g k) (Icc (endpoint g (k+1)) (endpoint g k)) := by
    apply continuousOn_const.div (continuousOn_id.pow 2)
    intro t ht
    exact pow_ne_zero _ ((endpoint_pos g hg' _).trans_le ht.1).ne'
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem ofReal_prod {ι : Type*} (I : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ I, f i) = ∏ i ∈ I, ENNReal.ofReal (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [Finset.prod_insert hi, ENNReal.ofReal_mul (hf i), ih]

private theorem realProdMono {ι : Type*} (I : Finset ι) {f h : ι → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hfh : ∀ k, f k ≤ h k) : (∏ k ∈ I, f k) ≤ ∏ k ∈ I, h k := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact mul_le_mul (hfh i) ih (Finset.prod_nonneg fun k _ => hf k) ((hf i).trans (hfh i))

/-- The genuine law of the independent coordinates has the product density
against Lebesgue measure restricted to the product of the prime windows. -/
theorem labelProductMeasure {d : ℕ} (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (a : Fin d → ℕ) :
    Measure.pi (fun k => labelMeasure g (a k)) =
      ((volume : Measure (Fin d → ℝ)).restrict (univ.pi (fun k => window g (a k)))).withDensity
        (fun x => ENNReal.ofReal (∏ k, realDensity g (a k) (x k))) := by
  classical
  let (k : Fin d) : IsProbabilityMeasure (labelMeasure g (a k)) :=
    ⟨labelMeasure_univ g hg hg' (a k)⟩
  change Measure.pi _ = ((Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict _).withDensity _
  rw [Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro B hB
  rw [withDensity_apply _ (MeasurableSet.univ_pi hB), Measure.restrict_pi_pi]
  have hint (k : Fin d) : Integrable (realDensity g (a k))
      ((volume.restrict (window g (a k))).restrict (B k)) := (density_integrable g hg' _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
    (ae_of_all _ (fun x => Finset.prod_nonneg fun k _ => density_nonneg g hg hg' _ _)),
    integral_fintype_prod_eq_prod, ofReal_prod _ _
      (fun k => integral_nonneg (density_nonneg g hg hg' (a k)))]
  apply Finset.prod_congr rfl
  intro k _
  rw [ofReal_integral_eq_lintegral_ofReal (hint k) (ae_of_all _ (density_nonneg g hg hg' _))]
  exact (withDensity_apply _ (hB k)).symm

def prefixTest {n : ℕ} (x : Fin (n+1) → ℝ) (j : Fin (n+1)) : ℝ :=
  (∑ k ∈ Finset.Iic j, x k) + 2*x j

/-- The last selected coordinate is the first failed test of its parity. -/
def firstRejection (n : ℕ) (s : ℝ) : Set (Fin (n+1) → ℝ) :=
  {x | s ≤ prefixTest x (Fin.last n)} ∩
    ⋂ j : Fin (n+1), if j < Fin.last n ∧ j.val % 2 = n % 2 then
      {x | prefixTest x j < s} else univ

theorem measurable_firstRejection (n : ℕ) (s : ℝ) : MeasurableSet (firstRejection n s) := by
  have hm (j : Fin (n+1)) : Measurable (fun x : Fin (n+1) → ℝ => prefixTest x j) := by
    unfold prefixTest
    fun_prop
  refine (measurableSet_le measurable_const (hm _)).inter (MeasurableSet.iInter fun j => ?_)
  split
  · exact measurableSet_lt (hm j) measurable_const
  · exact MeasurableSet.univ

def prefixBox {n : ℕ} (g : ℕ → ℝ) (a : Fin (n+1) → ℕ) : Set (Fin (n+1) → ℝ) :=
  univ.pi (fun k => window g (a k))

def prefixSimplex (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {x | StrictAnti x ∧ (∀ k, 0 < x k) ∧ (∀ k, x k ≤ 1)}

def prefixKernel {n : ℕ} (x : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ k : Fin n, (x k.castSucc)⁻¹) * (x (Fin.last n)^2)⁻¹)

def prefixCoefficient {n : ℕ} (g : ℕ → ℝ) (a : Fin (n+1) → ℕ) : ℝ :=
  (∏ k : Fin n, g (a k.castSucc)) * (g (a (Fin.last n)) / endpoint g (a (Fin.last n)+1))

theorem prefixDensity_le {n : ℕ} (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (a : Fin (n+1) → ℕ) (x : Fin (n+1) → ℝ) (hx : x ∈ prefixBox g a) :
    ENNReal.ofReal (prefixCoefficient g a) * ENNReal.ofReal (∏ k, realDensity g (a k) (x k))
      ≤ prefixKernel x := by
  have hw (k : Fin (n+1)) := hx k (Set.mem_univ k)
  have hp (k : Fin (n+1)) := (endpoint_pos g hg' _).trans (hw k).1
  have hc : 0 ≤ prefixCoefficient g a := mul_nonneg
    (Finset.prod_nonneg fun k _ => (hg _).le) (div_nonneg (hg _).le (endpoint_pos g hg' _).le)
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  have hlast : g (a (Fin.last n)) / endpoint g (a (Fin.last n)+1) *
      realDensity g (a (Fin.last n)) (x (Fin.last n)) = (x (Fin.last n)^2)⁻¹ := by
    unfold realDensity
    field_simp [(endpoint_pos g hg' _).ne', (hg _).ne', (hp _).ne']
  have hi (k : Fin n) :
      g (a k.castSucc) * realDensity g (a k.castSucc) (x k.castSucc) ≤ (x k.castSucc)⁻¹ := by
    simpa only [realDensity, div_eq_mul_inv] using
      UpperMass.primeLabelDensityBound (hg _) (hp k.castSucc) (hw k.castSucc).1.le
  calc
    _ = (∏ k : Fin n, g (a k.castSucc) * realDensity g (a k.castSucc) (x k.castSucc)) *
          (g (a (Fin.last n)) / endpoint g (a (Fin.last n)+1) *
            realDensity g (a (Fin.last n)) (x (Fin.last n))) := by
      rw [Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
      unfold prefixCoefficient
      ring
    _ ≤ _ := by
      rw [hlast]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (sq_nonneg _))
      exact realProdMono Finset.univ (fun k => mul_nonneg (hg _).le (density_nonneg g hg hg' _ _)) hi

/-- The full-dimensional discrete-to-continuous step: every finite family
of ordered prime tuples may be merged into one first-rejection simplex
integral, with multiplicity one even at a shared window boundary. -/
theorem finitePrefixRejections_le {n : ℕ} (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (tuples : Finset (Fin (n+1) → ℕ))
    (hord : ∀ a ∈ tuples, StrictMono a) :
    (∑ a ∈ tuples, ENNReal.ofReal (prefixCoefficient g a) *
      (Measure.pi (fun k => labelMeasure g (a k))) (firstRejection n s)) ≤
      ∫⁻ x in firstRejection n s ∩ prefixSimplex n, prefixKernel x := by
  classical
  let boxes := fun a : Fin (n+1) → ℕ => firstRejection n s ∩ prefixBox g a
  have hm (a : Fin (n+1) → ℕ) : MeasurableSet (boxes a) :=
    (measurable_firstRejection n s).inter (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))
  have hbox (a : Fin (n+1) → ℕ) :
      ENNReal.ofReal (prefixCoefficient g a) * (Measure.pi (fun k => labelMeasure g (a k)))
        (firstRejection n s) ≤ ∫⁻ x in boxes a, prefixKernel x := by
    rw [labelProductMeasure g hg hg', withDensity_apply _ (measurable_firstRejection n s),
      Measure.restrict_restrict (measurable_firstRejection n s),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' (hm a) (fun x hx => prefixDensity_le g hg hg' a x hx.2)
  have hd : Set.PairwiseDisjoint (↑tuples) boxes := by
    intro a _ b _ hne
    apply Set.disjoint_left.mpr
    intro x ha hb
    exact hne (funext fun k => uniqueWindow g hg hg' (ha.2 k (mem_univ k)) (hb.2 k (mem_univ k)))
  calc
    _ ≤ ∑ a ∈ tuples, ∫⁻ x in boxes a, prefixKernel x := Finset.sum_le_sum (fun a _ => hbox a)
    _ = ∫⁻ x in ⋃ a ∈ tuples, boxes a, prefixKernel x :=
      (lintegral_biUnion_finset hd (fun a _ => hm a) _).symm
    _ ≤ _ := by
      apply lintegral_mono_set
      intro x hx
      obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.mp hx
      have hw (k : Fin (n+1)) := hb.2 k (mem_univ k)
      have hanti := endpoint_antitone g hg hg'
      exact ⟨hb.1, fun i j hij => ((hw j).2.trans (hanti (hord a ha hij))).trans_lt (hw i).1,
        fun k => (endpoint_pos g hg' _).trans (hw k).1,
        fun k => (hw k).2.trans (hanti (Nat.zero_le _))⟩

end

end ChenSections.UpperMassProof
