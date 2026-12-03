import ChenSections.UpperSupportProofRejected
import ChenSections.UpperMassProofLabels

namespace ChenSections.UpperSupportProof

noncomputable section

private theorem tested_prefix (upper : Bool) (level : ℝ) (xs : List ℝ)
    (hpass : UpperSupport.passesPrefixTests upper level xs) (j : ℕ)
    (hj : j < xs.length) (ht : (j+1)%2 = (if upper then 1 else 0)) :
    (xs.reverse.take (j+1)).sum + 2*xs.reverse[j]'(by simpa) < level := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
    · have hjr : j < xs.reverse.length := by simpa using hj'
      simpa only [List.reverse_cons,List.take_append_of_le_length (Nat.succ_le_iff.mpr hjr),
        List.getElem_append_left hjr] using ih hpass.1 j hj' ht
    · subst j
      have h := hpass.2 ht
      simpa [List.reverse_cons,List.getElem_append_right,add_comm] using h

private theorem prefixTest_eq (n : ℕ) (v : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    UpperMassProof.prefixTest v j = ((List.ofFn v).take (j.val+1)).sum + 2*v j := by
  rw [UpperMassProof.prefixTest,List.sum_take_ofFn]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_Iic,Finset.mem_filter,Finset.mem_univ,true_and,Nat.lt_succ_iff]
  rfl

/-- The actual deterministic first rejection, read on the tuple of
prime labels, lies in the same measurable event as the product
probability in the arbitrary-dimensional mass estimate. -/
theorem actual_firstRejection (n : ℕ) (primes : Fin (n+1) → ℕ)
    (label : ℕ → ℝ) (level : ℝ) (upper : Bool) (ps t : List ℕ)
    (hw : (List.ofFn primes,t) ∈ firstRejectedWords (labelPasses label level) upper ps []) :
    (fun j => label (primes j)) ∈ UpperMassProof.firstRejection n level ∧
      (n+1)%2 = (if upper then 1 else 0) := by
  obtain ⟨earlier,p,he,hpass,hpar,hfail⟩ := firstRejected_test label level upper ps _ t hw
  have hlen : earlier.length = n := by
    have h := congrArg List.length he
    simp at h
    omega
  have hvals : List.ofFn (fun j => label (primes j)) = earlier.map label ++ [label p] := by
    simpa [← Function.comp_def] using congrArg (List.map label) he
  have hlast : label (primes (Fin.last n)) = label p := by
    calc
      _ = (List.ofFn (fun j => label (primes j)))[n]'(by simp only [List.length_ofFn]; omega) :=
        by simp only [List.getElem_ofFn]; rfl
      _ = (earlier.map label ++ [label p])[n]'(by simp [hlen]) := by simp only [hvals]
      _ = _ := by simp [List.getElem_append_right,hlen]
  refine ⟨⟨?_,?_⟩,by simpa [hlen] using hpar⟩
  · change level ≤ UpperMassProof.prefixTest _ _
    rw [prefixTest_eq,hlast,hvals]
    rw [List.take_of_length_le (by simp [hlen])]
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    linarith
  · simp only [Set.mem_iInter]
    intro j
    split
    next h =>
      change UpperMassProof.prefixTest _ _ < level
      rw [prefixTest_eq,hvals]
      have hj : j.val < earlier.length := by simpa [hlen,Fin.lt_def] using h.1
      have hlen' : j.val < (earlier.map label).length := by simpa using hj
      have htest : (j.val+1)%2 = (if upper then 1 else 0) := by
        rw [← hpar,hlen]
        omega
      have ht := tested_prefix upper level (earlier.reverse.map label) hpass j
        (by simpa) htest
      simp only [List.map_reverse,List.reverse_reverse] at ht
      rw [List.take_append_of_le_length (Nat.succ_le_iff.mpr hlen')]
      have hv : label (primes j) = (earlier.map label)[j.val] := by
        calc
          _ = (List.ofFn (fun k => label (primes k)))[j.val]'(by simpa only [List.length_ofFn] using j.isLt) :=
            by simp only [List.getElem_ofFn]
          _ = (earlier.map label ++ [label p])[j.val]'(by simp only [List.length_append,List.length_map,List.length_singleton,hlen]; exact j.isLt) := by simp only [hvals]
          _ = _ := List.getElem_append_left hlen'
      rwa [hv]
    next => exact Set.mem_univ _

end
end ChenSections.UpperSupportProof
