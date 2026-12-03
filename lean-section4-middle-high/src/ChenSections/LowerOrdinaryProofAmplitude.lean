import ChenSections.LowerOrdinaryProofLayers
import ChenSections.LowerOrdinaryProofDeletion
import ChenSections.LowerOrdinaryProofMixedBound

/-! The actual mixed Fourier norm is the sparse conductor amplitude
to which prime deletion applies. -/

namespace ChenSections.LowerOrdinaryProof
open scoped BigOperators Classical
noncomputable section

def realDensity (p : ℕ) : ℝ := 1/((p : ℝ)-1)

theorem density_to_complex (p : ℕ) : ((realDensity p : ℝ) : ℂ) = primeDensity p := by
  unfold realDensity primeDensity
  push_cast
  rfl

theorem quadratic_upper_to_real (T : Finset ℕ) :
    ((secondOrderCoefficient T ∅ realDensity : ℝ) : ℂ) = quadraticUpper T primeDensity := by
  simp only [secondOrderCoefficient,ite_true,quadraticUpper]
  push_cast
  simp only [density_to_complex]

theorem singleton_coefficient (T : Finset ℕ) (p : ℕ) (hp : p ∈ T) :
    ((secondOrderCoefficient T {p} realDensity : ℝ) : ℂ) =
      (∑ r ∈ T, primeDensity r)-primeDensity p-1 := by
  have hd := Finset.sum_erase_add T primeDensity hp
  simp only [secondOrderCoefficient,Finset.singleton_ne_empty,ite_false,Finset.card_singleton,
    ite_true,Finset.sdiff_singleton_eq_erase]
  push_cast
  simp only [density_to_complex]
  rw [← hd]
  ring

theorem sparse_conductor_sum (T : Finset ℕ) (F : Finset ℕ → ℝ)
    (h : ∀ E ⊆ T, 2 < E.card → F E=0) :
    (∑ E ∈ T.powerset, F E) = F ∅ + (∑ p ∈ T, F {p}) + (∑ p ∈ T, ∑ q ∈ T.erase p, F {p,q})/2 := by
  have hzero : (∑ E ∈ T.powerset, if E=∅ then F E else 0) = F ∅ := by simp
  rw [← singleton_layer T F, ← pair_layer T F, ← hzero, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro E hE
  by_cases he : E=∅
  · subst E
    simp
  · have hc : E.card ≠ 0 := fun hc => he (Finset.card_eq_zero.mp hc)
    by_cases h₁ : E.card=1
    · simp [he,h₁]
    · by_cases h₂ : E.card=2
      · simp [he,h₂]
      · simp [he,h₁,h₂,h E (Finset.mem_powerset.mp hE) (by omega)]

theorem upper_absolute_amplitude (T : Finset ℕ) (cost : Finset ℕ → ℝ) :
    upperAbsolute T (fun E => (∏ p ∈ E, (1-realDensity p))*cost E) =
      conductorAmplitude T realDensity (fun E => secondOrderCoefficient T E realDensity) cost := by
  let F (E : Finset ℕ) := |secondOrderCoefficient T E realDensity| * (∏ p ∈ E, (1-realDensity p)) * cost E
  have hf (E : Finset ℕ) (_ : E ⊆ T) (hc : 2 < E.card) : F E=0 := by
    have he : E ≠ ∅ := by rintro rfl; simp at hc
    simp [F,secondOrderCoefficient,he,show E.card≠1 by omega,show E.card≠2 by omega]
  change _ = ∑ E ∈ T.powerset, F E
  rw [sparse_conductor_sum T F hf]
  unfold upperAbsolute
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) (congrArg (·/2) ?_)
  · rw [← quadratic_upper_to_real,Complex.norm_real,Real.norm_eq_abs]
    simp [F]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [← singleton_coefficient T p hp,Complex.norm_real,Real.norm_eq_abs]
    simp only [F,mul_assoc]
  · apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have hne := (Finset.mem_erase.mp hq).1
    have hc : ({p,q} : Finset ℕ).card=2 := by simp [Finset.card_insert_of_notMem,Ne.symm hne]
    simp [F,secondOrderCoefficient,hc]

end
end ChenSections.LowerOrdinaryProof
