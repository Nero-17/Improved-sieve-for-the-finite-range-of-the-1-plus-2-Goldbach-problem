import ChenSections.UpperSupportProofAverage
import ChenSections.UpperSupportProofRejected

namespace ChenSections.UpperSupportProof

open MeasureTheory UpperBranchWeights
noncomputable section

theorem word_totient_density (w : List ℕ) (hw : w.Nodup) (hp : ∀ p ∈ w,p.Prime) :
    (w.map primeDensity).prod = 1/(w.prod.totient:ℝ) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨hn,hw⟩ := List.nodup_cons.mp hw
    have htail := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hpp := hp p (by simp)
    have hcop := hpp.coprime_iff_not_dvd.mpr (fun hd => hn (prime_dvd_list_product p hpp w htail hd))
    rw [List.map_cons,List.prod_cons,List.prod_cons,ih hw htail,Nat.totient_mul hcop,
      Nat.cast_mul,Nat.totient_prime hpp,Nat.cast_sub hpp.one_le,Nat.cast_one]
    simp [primeDensity,one_div,mul_comm]

theorem coefficient_totient_sum (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (hps : ps.Nodup) (hp : ∀ p ∈ ps,p.Prime) :
    (∑ d ∈ possibleModuli ps, retainedCoefficient passes upper ps d /(d.totient:ℝ)) =
      if upper then (UpperMass.rosserMass primeDensity passes ps []).1
      else (UpperMass.rosserMass primeDensity passes ps []).2 := by
  rw [← mass_from_actual_coefficients primeDensity passes upper ps hps hp]
  simp only [div_eq_mul_inv]
  rw [sum_on_possibleModuli passes upper ps hps hp]
  congr 1
  apply List.map_congr_left
  intro w hw
  have hsub := retained_sublist passes upper ps [] w hw
  rw [word_totient_density w (hps.sublist hsub) (fun p hh => hp p (hsub.subset hh)),one_div]

theorem meanDivisorRow_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (upper : Bool) (ps : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps,p.Prime) :
    (meanDivisorRow μ passes upper ps).mass =
      ∫ ω, if upper then (UpperMass.rosserMass primeDensity (passes ω) ps []).1
        else (UpperMass.rosserMass primeDensity (passes ω) ps []).2 ∂μ := by
  classical
  simp_rw [← coefficient_totient_sum _ upper ps hps hp]
  rw [integral_finsetSum]
  · unfold DivisorRow.mass meanDivisorRow
    simp only
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    simp only [div_eq_mul_inv,integral_mul_const]
    change (if meanCoefficient μ passes upper ps d ≠ 0 then _ else 0) =
      meanCoefficient μ passes upper ps d * (d.totient:ℝ)⁻¹
    split <;> simp_all
  · intro d _
    exact (integrable_coefficient μ passes hpass upper ps d).div_const _

end
end ChenSections.UpperSupportProof
