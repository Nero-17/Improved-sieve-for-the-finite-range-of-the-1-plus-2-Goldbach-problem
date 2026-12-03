import ChenSections.LowerOrdinaryProofRowChoice
import ChenSections.LowerRowProofColumns

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof
open scoped Classical
noncomputable section

theorem first_row_metadata {r : Row} (hr : r ∈ firstRows) : r.j=1 ∧ r.sampled=false := by
  have h : firstRows.all (fun r => decide (r.j=1 ∧ r.sampled=false))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem square_row_metadata {r : Row} (hr : r ∈ squareRows) :
    r.j=2 ∧ (r.sampled=true ∨ r.w≤243/16) := by
  have h : squareRows.all (fun r => decide (r.j=2 ∧ (r.sampled=true ∨ r.w≤243/16)))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem table_weight_nonnegative {r : Row} (hr : r ∈ firstRows++squareRows) {t : ℝ} (ht : 0<t) :
    0 ≤ weight r.j r.coeff t := by
  have hlist : (withPrevious firstRows++withPrevious squareRows).map Prod.snd = firstRows++squareRows := by
    decide +kernel
  rw [← hlist] at hr
  obtain ⟨⟨prev,r'⟩,hm,he⟩ := List.mem_map.mp hr
  change r'=r at he
  subst r'
  obtain ⟨_,_,hA,hC,hD,_⟩ := certificate_sound prev r (List.all_eq_true.mp all_rows_certified (prev,r) hm)
  unfold weight
  have hExp : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  split <;> positivity

theorem large_of_prime_above_cutoff {p : ℕ} (hp : p.Prime) (h : LowerArithmetic.ordinaryCutoff < (p : ℝ)) :
    59 ≤ p := by
  have hb := LowerOrdinary.first_cell_cutoff.1
  have h' : 53 < p := by exact_mod_cast hb.trans h
  by_contra hsmall
  have hsmall' : p ≤ 58 := by omega
  interval_cases p <;> norm_num at hp

end
end ChenSections.LowerOrdinaryProof
