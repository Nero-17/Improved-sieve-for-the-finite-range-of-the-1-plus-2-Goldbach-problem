import ChenSections.UpperMassProofCylinders
import ChenSections.UpperMassProofComparison

/-! The complete finite family of first-rejection cylinders under the
single joint law on all prime labels. -/

namespace ChenSections.UpperMassProof

noncomputable section

open MeasureTheory Set
open scoped ENNReal

open scoped Classical in
def increasingTuples (d m : ℕ) : Finset (Fin m → Fin d) := Finset.univ.filter StrictMono

def natTuple {m d : ℕ} (a : Fin m → Fin d) : Fin m → ℕ := fun i => (a i).val

private theorem natTuple_injective {m d : ℕ} : Function.Injective (@natTuple m d) := by
  intro a b h
  funext i
  exact Fin.ext (congrFun h i)

def prefixEnvelope (d n : ℕ) (g : ℕ → ℝ) (s : ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∑ a ∈ increasingTuples d (n+1), ENNReal.ofReal (prefixCoefficient g (natTuple a)) *
    (firstRejection n s).indicator 1 (fun k => x (a k))

def upperPrefixEnvelope (d K : ℕ) (g : ℕ → ℝ) (s : ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range K, prefixEnvelope d (2*k) g s x

def lowerPrefixEnvelope (d K : ℕ) (g : ℕ → ℝ) (s : ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range K, prefixEnvelope d (2*k+1) g s x

def allLabelLaw (d : ℕ) (g : ℕ → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun i : Fin d => UpperLabels.labelMeasure g i.val)

theorem measurable_prefixEnvelope (d n : ℕ) (g : ℕ → ℝ) (s : ℝ) :
    Measurable (prefixEnvelope d n g s) := by
  unfold prefixEnvelope
  apply Finset.measurable_fun_sum
  intro a _
  exact measurable_const.mul (((show Measurable (1 : (Fin (n+1) → ℝ) → ℝ≥0∞)
    from measurable_const).indicator (measurable_firstRejection n s)).comp
    (show Measurable (fun x : Fin d → ℝ => fun k => x (a k)) by fun_prop))

theorem prefixEnvelope_integral (d n : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) :
    (∫⁻ x, prefixEnvelope d n g s x ∂(allLabelLaw d g)) =
      rejectedContribution g s ((increasingTuples d (n+1)).image natTuple) := by
  classical
  let (i : Fin d) : IsProbabilityMeasure (UpperLabels.labelMeasure g i.val) :=
    ⟨UpperLabels.labelMeasure_univ g hg hg' i.val⟩
  unfold rejectedContribution
  rw [Finset.sum_image (fun _ _ _ _ h => natTuple_injective h)]
  exact cylinderIntegral (fun i : Fin d => UpperLabels.labelMeasure g i.val)
    (increasingTuples d (n+1)) (fun _ => n+1) (fun a => a)
    (fun a ha => ((Finset.mem_filter.mp ha).2 : StrictMono a).injective)
    (fun a => ENNReal.ofReal (prefixCoefficient g (natTuple a))) (fun _ => firstRejection n s)
    (fun _ _ => measurable_firstRejection n s)

private theorem image_strict (d m : ℕ) (a : Fin m → ℕ)
    (ha : a ∈ (increasingTuples d m).image natTuple) : StrictMono a := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  exact (Finset.mem_filter.mp hb).2

theorem upperExpectedCharge_le (d K : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 1 ≤ s) :
    (∫⁻ x, upperPrefixEnvelope d K g s x ∂(allLabelLaw d g)) ≤ ENNReal.ofReal (upperFunction s - 1) := by
  unfold upperPrefixEnvelope
  rw [lintegral_finsetSum _ (f := fun k x => prefixEnvelope d (2*k) g s x)
    (fun k _ => measurable_prefixEnvelope _ _ _ _)]
  simp_rw [prefixEnvelope_integral d _ g hg hg' s]
  exact upperRejections_le g hg hg' s hs _ (fun k => image_strict d (2*k+1))

theorem lowerExpectedCharge_le (d K : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 2 ≤ s) :
    (∫⁻ x, lowerPrefixEnvelope d K g s x ∂(allLabelLaw d g)) ≤ ENNReal.ofReal (1 - lowerFunction s) := by
  unfold lowerPrefixEnvelope
  rw [lintegral_finsetSum _ (f := fun k x => prefixEnvelope d (2*k+1) g s x)
    (fun k _ => measurable_prefixEnvelope _ _ _ _)]
  simp_rw [prefixEnvelope_integral d _ g hg hg' s]
  exact evenRejections_le g hg hg' s hs _ (fun k => image_strict d (2*k+1+1))

end

end ChenSections.UpperMassProof
