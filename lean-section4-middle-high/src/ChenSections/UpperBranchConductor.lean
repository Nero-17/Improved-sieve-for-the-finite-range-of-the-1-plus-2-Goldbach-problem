import ChenSections.UpperErrorRect
import ChenSections.SharedWindowsTailConductor
import ChenSections.SharedWindowsTailHarmonic
import ChenSections.UpperProduct

namespace ChenSections.UpperBranchConductor
open Real Finset UpperErrorRect UpperErrorProjection TailConductor UpperBranchRect
open scoped Classical

/-- The principal-character deletion and regrouping by the true primitive
conductor for the actual rectangular prime and semiprime columns. -/
theorem rect_to_primitive (N H : ℕ) (D : Finset ℕ) (Z Y y z L : ℝ)
    (hz : 0 < z) (hzZ : z ≤ Z) (hzy : z ≤ y) (hY : 0 ≤ Y) (hH : 10 ≤ log H) (hH' : log H ≤ L/2)
    (hD : ∀ d ∈ D, 0<d ∧ Squarefree d ∧ Odd d ∧ d≤H ∧ d.Coprime N) :
    (∑ d ∈ D, |((rectColumn N Z Y y d).card:ℝ)-(rectPairs N Z Y y).card/(d.totient:ℝ)|) ≤
       (∑ s ∈ cofactors H, ∑ r ∈ conductors H s, primitiveColumnCost
         (primeColumn N Z Y) (semiprimeColumn N Z y) (fun n => (n:ℤ)) (fun n => (n:ℤ))
          (fun _ => 1) (fun _ => 1) s r) + 2*((N:ℝ)/Z*Y)*L^2/z := by
  let X := (N:ℝ)/Z
  let Q := primeColumn N Z Y
  let M := semiprimeColumn N Z y
  let value := fun (d:ℕ) => (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      ‖characterColumn Q χ‖*‖characterColumn M χ‖)/(d.totient:ℝ)
  let W := X*Y
  have hX : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) (hz.le.trans hzZ)
  have hL0 : 0 ≤ L := by linarith
  have hW : 0 ≤ W := mul_nonneg hX hY
  have hH0 : 0 ≤ log H := by linarith
  have hh := TailHarmonic.odd_reciprocal_totient hH D
    (fun d hd => ⟨(hD d hd).2.1,(hD d hd).2.2.1,(hD d hd).2.2.2.1⟩)
  have hp := nonprincipal_to_primitive Q M (fun n => (n:ℤ)) (fun n => (n:ℤ))
    (fun _ => 1) (fun _ => 1) H D (fun d hd =>
      ⟨(hD d hd).2.1,(hD d hd).2.2.1,(hD d hd).2.2.2.1⟩)
  have heq (d : ℕ) (χ : DirichletCharacter ℂ d) (T : Finset ℕ) :
      column T (fun n:ℕ => (n:ℤ)) (fun _ => (1:ℂ)) χ = characterColumn T χ := by
    simp [column,characterColumn]
  simp_rw [heq] at hp
  have hfloor : (⌊Y⌋₊:ℝ)*(⌊X⌋₊:ℝ) ≤ W := by
    unfold W; rw [mul_comm X Y]
    exact mul_le_mul (Nat.floor_le hY) (Nat.floor_le hX) (Nat.cast_nonneg _) hY
  have hc (d : ℕ) (hd : d ∈ D) :
      |((rectColumn N Z Y y d).card:ℝ)-(rectPairs N Z Y y).card/(d.totient:ℝ)| ≤
        value d + (2*W*L/z)*(1/(d.totient:ℝ)) := by
    obtain ⟨hpos,_,_,hDH,hcop⟩ := hD d hd
    let _ : NeZero d := ⟨hpos.ne'⟩
    have h := rectColumn_error N d hcop.symm Z Y y z hz hzZ hzy
    have hlog := log_le_log (by exact_mod_cast hpos : 0<(d:ℝ)) (by exact_mod_cast hDH : (d:ℝ)≤H)
    have hw := (UpperProduct.primeFactors_card_le d hpos.ne').trans (show 2*log d ≤ L by linarith)
    have hp0 : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
    apply h.trans
    apply add_le_add
    · unfold value; rw [one_div_mul_eq_div]
    · calc
        _ = 2*((⌊Y⌋₊:ℝ)*(⌊X⌋₊:ℝ))*d.primeFactors.card/(z*d.totient) := by ring
        _ ≤ 2*W*L/(z*d.totient) := by
          apply div_le_div_of_nonneg_right _ (mul_pos hz hp0).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hfloor (by norm_num)) hw (Nat.cast_nonneg _)
            (by positivity)
        _ = _ := by field_simp
  have hsum := sum_le_sum hc
  rw [sum_add_distrib,←mul_sum] at hsum
  apply hsum.trans (add_le_add hp ?_)
  have hsum' := mul_le_mul_of_nonneg_left hh (show 0≤2*W*L/z by positivity)
  apply hsum'.trans
  change (2*W*L/z)*(1.1*log H) ≤ 2*W*L^2/z
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hz.le
  have hw := mul_le_mul_of_nonneg_left (show 1.1*log H ≤ L by linarith) (show 0 ≤ 2*W*L by positivity)
  nlinarith only [hw]

end ChenSections.UpperBranchConductor
