import ChenSections.LowerOrdinaryProofAggregation

/-! Select the unique row of each printed column at the true outer
prime, respecting the open left and closed right endpoints. -/

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof LowerArithmetic
open scoped Classical
noncomputable section

def rowCover (u w : ℚ) : List Row → Bool
  | [] => decide (u=w)
  | r :: rs => decide (u=r.u ∧ r.u<r.w) && rowCover r.w w rs

private theorem charge_below_start (rows : List Row) {u w : ℚ} (hc : rowCover u w rows = true)
    (p : ℕ) (ht : Real.log p ≤ (u : ℝ)) : rowChargeAt rows p=0 := by
  induction rows generalizing u with
  | nil => simp [rowChargeAt]
  | cons r rs ih =>
    obtain ⟨⟨hu,hw⟩,hr⟩ := (show (u=r.u ∧ r.u<r.w) ∧ rowCover r.w w rs=true by
      simpa [rowCover] using hc)
    subst u
    change (if (r.u : ℝ)<Real.log p ∧ Real.log p ≤ r.w then _ else 0) + rowChargeAt rs p = 0
    rw [ite_eq_right (fun h => (not_lt_of_ge ht) h.1),zero_add]
    exact ih hr (ht.trans (by exact_mod_cast hw.le))

theorem select_column_row (rows : List Row) {u w : ℚ} (hc : rowCover u w rows=true)
    (p : ℕ) (hu : (u : ℝ)<Real.log p) (hw : Real.log p ≤ (w : ℝ)) :
    ∃ r ∈ rows, (r.u : ℝ)<Real.log p ∧ Real.log p ≤ (r.w : ℝ) ∧
      rowChargeAt rows p=weight r.j r.coeff (Real.log p)/p := by
  induction rows generalizing u with
  | nil =>
    have heq : u=w := by simpa [rowCover] using hc
    subst u
    exact False.elim ((not_lt_of_ge hw) hu)
  | cons r rs ih =>
    obtain ⟨⟨hstart,hin⟩,hrest⟩ := (show (u=r.u ∧ r.u<r.w) ∧ rowCover r.w w rs=true by
      simpa [rowCover] using hc)
    subst u
    by_cases hle : Real.log p ≤ r.w
    · refine ⟨r,by simp,hu,hle,?_⟩
      change (if (r.u : ℝ)<Real.log p ∧ Real.log p ≤ r.w then _ else 0) + rowChargeAt rs p = _
      rw [ite_eq_left ⟨hu,hle⟩,charge_below_start rs hrest p hle,add_zero]
    · obtain ⟨s,hs,hsu,hsw,hval⟩ := ih hrest (lt_of_not_ge hle)
      refine ⟨s,List.mem_cons_of_mem _ hs,hsu,hsw,?_⟩
      change (if (r.u : ℝ)<Real.log p ∧ Real.log p ≤ r.w then _ else 0) + rowChargeAt rs p = _
      rw [ite_eq_right (fun h => hle h.2),zero_add,hval]

theorem first_index_row {N p : ℕ} (hp : p ∈ firstIndices N) :
    ∃ r ∈ firstRows, (r.u : ℝ)<Real.log p ∧ Real.log p ≤ (r.w : ℝ) ∧
      rowChargeAt firstRows p=weight r.j r.coeff (Real.log p)/p := by
  have h := mem_firstIndices hp
  have h₀ : 0 < (p : ℝ) := by exact_mod_cast h.1.pos
  apply select_column_row firstRows (u := 65/16) (w := 243/16) (by decide +kernel)
  · exact (Real.lt_log_iff_exp_lt h₀).2 (by simpa [ordinaryCutoff] using h.2.1)
  · exact (Real.log_le_iff_le_exp h₀).2 (by simpa [mediumCutoff] using h.2.2)

theorem square_index_row {N p : ℕ} (hhi : Real.log (N : ℝ) ≤ 43) (hp : p ∈ squareIndices N) :
    ∃ r ∈ squareRows, (r.u : ℝ)<Real.log p ∧ Real.log p ≤ (r.w : ℝ) ∧
      rowChargeAt squareRows p=weight r.j r.coeff (Real.log p)/p := by
  obtain ⟨hall,hsquare⟩ := Finset.mem_filter.mp hp
  have hprime := mem_allIndices hall
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  have hs : (p : ℝ)^2 ≤ N := by rw [pow_two]; exact_mod_cast hsquare
  have hlog := Real.log_le_log (by positivity : 0 < (p : ℝ)^2) hs
  rw [Real.log_pow] at hlog
  simp only [allIndices,LowerCounting.sievePrimes,Finset.mem_filter] at hall
  apply select_column_row squareRows (u := 65/16) (w := 43/2) (by decide +kernel)
  · exact (Real.lt_log_iff_exp_lt hpR).2 (by simpa [ordinaryCutoff] using hall.2.2.1)
  · norm_num at hlog ⊢
    linarith

def rowSieveData (r : Row) : Bool :=
  decide (r.k≤r.m ∧ r.m≤15 ∧ blockDensity (tailBlock r.k r.m)<1)

theorem all_row_sieve_data : (firstRows++squareRows).all rowSieveData = true := by decide +kernel

theorem row_sieve_data {r : Row} (hr : r ∈ firstRows++squareRows) :
    r.k≤r.m ∧ r.m≤15 ∧ blockDensity (tailBlock r.k r.m)<1 := by
  simpa only [rowSieveData,decide_eq_true_eq] using List.all_eq_true.mp all_row_sieve_data r hr

end
end ChenSections.LowerOrdinaryProof
