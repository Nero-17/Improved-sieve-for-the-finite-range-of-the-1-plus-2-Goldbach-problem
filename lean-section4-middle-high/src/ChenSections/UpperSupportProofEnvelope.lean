import ChenSections.UpperSupportProofTuples
import ChenSections.UpperMassProofExpected

namespace ChenSections.UpperSupportProof

open UpperMassProof
open scoped ENNReal
noncomputable section

def normalizedGap (x : ℝ) (ps : List ℕ) (upper : Bool) (s : ℝ)
    (sample : Fin (sortedPrimes x).length → ℝ) : ℝ :=
  (if upper then (UpperMass.rejectedMass primeDensity (labelPasses (sampleLabel x sample) s) ps []).1
    else (UpperMass.rejectedMass primeDensity (labelPasses (sampleLabel x sample) s) ps []).2) /
    UpperMass.sieveProduct primeDensity ps

private def depth (upper : Bool) (k : ℕ) := if upper then 2*k else 2*k+1

private theorem ofReal_sum_le {α : Type*} (S : Finset α) (f : α → ℝ) :
    ENNReal.ofReal (∑ i ∈ S, f i) ≤ ∑ i ∈ S, ENNReal.ofReal (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

/-- Each actual first rejection contributes to one coordinate cylinder
at one parity depth. Summing the individual bounds is valid for
every sample under the common independent label law. -/
theorem normalizedGap_le_envelope (x : ℝ) (ps : List ℕ)
    (hps : ps.Pairwise (· > ·)) (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x)
    (upper : Bool) (s : ℝ) (sample : Fin (sortedPrimes x).length → ℝ) :
    ENNReal.ofReal (normalizedGap x ps upper s sample) ≤
      if upper then upperPrefixEnvelope (sortedPrimes x).length (ps.length+1) (indexedDensity x) s sample
      else lowerPrefixEnvelope (sortedPrimes x).length (ps.length+1) (indexedDensity x) s sample := by
  classical
  let passes := labelPasses (sampleLabel x sample) s
  let ws := firstRejectedWords passes upper ps []
  let R := ws.toFinset
  let K := Finset.range (ps.length+1)
  let T := K.sigma (fun k => increasingTuples (sortedPrimes x).length (depth upper k+1))
  let charge := fun u : List ℕ × List ℕ => firstRejectedMass primeDensity u / UpperMass.sieveProduct primeDensity ps
  let cost := fun q : (Σ k : ℕ, Fin (depth upper k+1) → Fin (sortedPrimes x).length) =>
    ENNReal.ofReal (prefixCoefficient (indexedDensity x) (natTuple q.2)) *
      (firstRejection (depth upper q.1) s).indicator 1 (fun k => sample (q.2 k))
  have hmap : (ws.map Prod.fst).Nodup := firstRejected_prefix_nodup passes upper ps [] (hps.imp (fun h => ne_of_gt h))
  have hnodup : ws.Nodup := List.Nodup.of_map _ hmap
  have hmem (u : R) : (u:List ℕ × List ℕ) ∈ ws := List.mem_toFinset.mp u.property
  have hsub (u : R) := firstRejected_sublist passes upper ps u.val.1 u.val.2 (hmem u)
  have hpw (u : R) (p : ℕ) (hp' : p ∈ u.val.1) := hp p ((hsub u).subset hp')
  let k := fun u : R => (u.val.1.length-1)/2
  have hk (u : R) : u.val.1.length = depth upper (k u)+1 := by
    obtain ⟨earlier,p,he,_,ht,_⟩ := firstRejected_test (sampleLabel x sample) s upper ps _ _ (hmem u)
    have hl : u.val.1.length = earlier.length+1 := by rw [he]; simp
    change u.val.1.length = depth upper ((u.val.1.length-1)/2)+1
    rw [hl]
    cases upper <;> simp [depth] at ht ⊢ <;> omega
  let enc := fun u : R => (⟨k u,wordTuple x _ u.val.1 (hk u) (hpw u)⟩ :
    Σ k : ℕ, Fin (depth upper k+1) → Fin (sortedPrimes x).length)
  have hgood (u : R) := actual_rejected_contribution x sample s upper ps hps hp (depth upper (k u))
    u.val.1 u.val.2 (hmem u) (hk u)
  have hin (u : R) : enc u ∈ T := by
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hgood u).1⟩⟩
    have := (hsub u).length_le
    change (u.val.1.length-1)/2 < ps.length+1
    omega
  have hinj : Function.Injective enc := by
    intro u v he
    have hu := wordTuple_decodes x _ u.val.1 (hk u) (hpw u)
    have hv := wordTuple_decodes x _ v.val.1 (hk v) (hpw v)
    have h := congrArg (fun q : Σ k : ℕ, Fin (depth upper k+1) → Fin (sortedPrimes x).length =>
      List.ofFn (fun j => primeAt x (q.2 j))) he
    change List.ofFn _ = List.ofFn _ at h
    exact Subtype.ext (List.inj_on_of_nodup_map hmap (hmem u) (hmem v) (hu.symm.trans (h.trans hv)))
  have hcost (u : R) : ENNReal.ofReal (charge u) ≤ cost (enc u) := by
    obtain ⟨_,_,he,hb⟩ := hgood u
    unfold cost enc
    rw [Set.indicator_of_mem he]
    simp only [Pi.one_apply,mul_one]
    exact ENNReal.ofReal_le_ofReal hb
  have hexpand : normalizedGap x ps upper s sample = ∑ u ∈ R, charge u := by
    unfold normalizedGap
    rw [← firstRejectedWords_mass primeDensity passes upper ps [], ← List.sum_toFinset _ hnodup]
    exact Finset.sum_div _ _ _
  rw [hexpand]
  calc
    _ ≤ ∑ u ∈ R, ENNReal.ofReal (charge u) := ofReal_sum_le R charge
    _ = ∑ u ∈ R.attach, ENNReal.ofReal (charge u) := (Finset.sum_attach R _).symm
    _ ≤ ∑ u ∈ R.attach, cost (enc u) := Finset.sum_le_sum (fun u _ => hcost u)
    _ = ∑ q ∈ R.attach.image enc, cost q := (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ q ∈ T, cost q := Finset.sum_le_sum_of_subset (by
      intro q hq
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hq
      exact hin u)
    _ = _ := by
      rw [Finset.sum_sigma]
      cases upper <;> rfl

end
end ChenSections.UpperSupportProof
