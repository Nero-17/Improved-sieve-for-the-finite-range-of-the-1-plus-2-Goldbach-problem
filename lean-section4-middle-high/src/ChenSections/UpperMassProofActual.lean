import ChenSections.UpperMassProofSample
import ChenSections.UpperSupportProofEnvelope

/-! Actual upper and lower Rosser masses for a finite descending list of
sifting primes, averaged over the joint law on all prime labels below x. -/

namespace ChenSections.UpperMassProof

noncomputable section

open MeasureTheory UpperSupportProof

theorem actualUpperMass (x s : ℝ) (ps : List ℕ) (hps : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x) (hs : 1 ≤ s) :
    (∫ sample, (UpperMass.rosserMass primeDensity (labelPasses (sampleLabel x sample) s) ps []).1
      ∂allLabelLaw (sortedPrimes x).length (indexedDensity x)) ≤
      UpperMass.sieveProduct primeDensity ps * upperFunction s := by
  apply upperRealMass_le _ (ps.length+1) _ (fun i => (indexed_density_range x i).1)
    (fun i => (indexed_density_range x i).2) _ hs _ _ (primeList_sieveProduct_pos x ps hp)
    _ (measurableSet_labelPasses x s)
  exact ae_of_all _ (fun sample => normalizedGap_le_envelope x ps hps hp true s sample)

theorem actualLowerMass (x s : ℝ) (ps : List ℕ) (hps : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x) (hs : 2 ≤ s) :
    UpperMass.sieveProduct primeDensity ps * lowerFunction s ≤
      ∫ sample, (UpperMass.rosserMass primeDensity (labelPasses (sampleLabel x sample) s) ps []).2
      ∂allLabelLaw (sortedPrimes x).length (indexedDensity x) := by
  apply lowerRealMass_le _ (ps.length+1) _ (fun i => (indexed_density_range x i).1)
    (fun i => (indexed_density_range x i).2) _ hs _ _ (primeList_sieveProduct_pos x ps hp)
    _ (measurableSet_labelPasses x s)
  exact ae_of_all _ (fun sample => normalizedGap_le_envelope x ps hps hp false s sample)

end
end ChenSections.UpperMassProof
