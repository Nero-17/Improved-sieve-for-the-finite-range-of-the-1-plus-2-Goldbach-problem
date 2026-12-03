import ChenSections.UpperSupportProofEnumeration
import ChenSections.UpperSupportProofWeights

namespace ChenSections.UpperSupportProof

noncomputable section

/-- The recorded tail begins immediately after the last prime of the
first rejected prefix. Skipped primes before it remain in the full
normalizing product. -/
theorem firstRejected_prefix (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps selected w t : List ℕ) (hw : (w,t) ∈ firstRejectedWords passes upper ps selected) :
    ∃ front earlier p, ps = front ++ p::t ∧ w = earlier ++ [p] ∧ earlier.Sublist front := by
  induction ps generalizing upper selected w with
  | nil => simp [firstRejectedWords] at hw
  | cons q ps ih =>
    unfold firstRejectedWords at hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨front,earlier,p,hps,hw,hs⟩ := ih upper selected w h
      exact ⟨q::front,earlier,p,by simp [hps],hw,hs.cons q⟩
    · split at h
      · obtain ⟨⟨w',t'⟩,hh,he⟩ := List.mem_map.mp h
        cases he
        obtain ⟨front,earlier,p,hps,hw,hs⟩ := ih (!upper) (q::selected) w' hh
        exact ⟨q::front,q::earlier,p,by simp [hps],by simp [hw],hs.cons_cons q⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨[],[],q,rfl,rfl,List.Sublist.refl []⟩

def primeDensity (p : ℕ) : ℝ := 1/((p:ℝ)-1)

private theorem firstRejected_test_aux (label : ℕ → ℝ) (level : ℝ)
    (initial current : Bool) (ps selected w t : List ℕ)
    (hstate : UpperSupport.passesPrefixTests initial level (selected.map label))
    (hnext : current = true ↔ (selected.length+1)%2 = (if initial then 1 else 0))
    (hw : (w,t) ∈ firstRejectedWords (labelPasses label level) current ps selected) :
    ∃ earlier p, w = earlier++[p] ∧
      UpperSupport.passesPrefixTests initial level ((earlier.reverse++selected).map label) ∧
      ((earlier.reverse++selected).length+1)%2 = (if initial then 1 else 0) ∧
      level ≤ ((earlier.reverse++selected).map label).sum + 3*label p := by
  induction ps generalizing current selected w with
  | nil => simp [firstRejectedWords] at hw
  | cons q ps ih =>
    unfold firstRejectedWords at hw
    rcases List.mem_append.mp hw with h | h
    · exact ih current selected w hstate hnext h
    · split at h
      next hallow =>
        obtain ⟨⟨w',t'⟩,hh,he⟩ := List.mem_map.mp h
        cases he
        have hstate' : UpperSupport.passesPrefixTests initial level ((q::selected).map label) := by
          refine ⟨hstate,?_⟩
          intro hparity
          have hcurr := hnext.mpr (by simpa only [List.length_map] using hparity)
          have ht : (selected.map label).sum + 3*label q < level := by
            simpa [hcurr,labelPasses] using hallow
          simp only [List.sum_cons]
          linarith
        have hnext' : (!current) = true ↔ ((q::selected).length+1)%2 =
            (if initial then 1 else 0) := by
          cases initial <;> cases current <;> simp at hnext ⊢ <;> omega
        obtain ⟨earlier,p,he,ht,hp,hf⟩ := ih (!current) (q::selected) w' hstate' hnext' hh
        exact ⟨q::earlier,p,by simp [he],by simpa [List.append_assoc] using ht,
          by simpa [List.append_assoc] using hp,by simpa [List.append_assoc] using hf⟩
      next hfail =>
        simp only [List.mem_singleton,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have hc : current = true := by cases current <;> simp_all
        have hf : level ≤ (selected.map label).sum + 3*label q := by
          simpa [hc,labelPasses] using hfail
        exact ⟨[],q,rfl,by simpa using hstate,by simpa using hnext.mp hc,by simpa using hf⟩

/-- Precisely the previously tested prefixes pass; the final prefix
has the tested parity and fails its strict Rosser test. -/
theorem firstRejected_test (label : ℕ → ℝ) (level : ℝ) (upper : Bool)
    (ps w t : List ℕ) (hw : (w,t) ∈ firstRejectedWords (labelPasses label level) upper ps []) :
    ∃ earlier p, w = earlier++[p] ∧
      UpperSupport.passesPrefixTests upper level (earlier.reverse.map label) ∧
      (earlier.length+1)%2 = (if upper then 1 else 0) ∧
      level ≤ (earlier.map label).sum + 3*label p := by
  simpa [List.map_reverse] using firstRejected_test_aux label level upper upper ps [] w t
    (by trivial) (by cases upper <;> decide) hw

theorem firstRejected_prefix_nodup (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps selected : List ℕ) (hps : ps.Nodup) :
    ((firstRejectedWords passes upper ps selected).map Prod.fst).Nodup := by
  induction ps generalizing upper selected with
  | nil => simp [firstRejectedWords]
  | cons q ps ih =>
    obtain ⟨hq,htail⟩ := List.nodup_cons.mp hps
    have hskip := ih upper selected htail
    have htake := ih (!upper) (q::selected) htail
    have hfree : ∀ w ∈ (firstRejectedWords passes upper ps selected).map Prod.fst, q ∉ w := by
      intro w hw
      obtain ⟨⟨w',t⟩,hh,rfl⟩ := List.mem_map.mp hw
      obtain ⟨front,earlier,p,hps,hw,hs⟩ := firstRejected_prefix passes upper ps selected w' t hh
      simp only
      rw [hw]
      intro h
      apply hq
      rw [hps]
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (hs.subset h)
      · have he : q = p := by simpa using h
        simp [he]
    unfold firstRejectedWords
    rw [List.map_append,List.nodup_append]
    refine ⟨hskip,?_,?_⟩
    · split
      · have he (ws : List (List ℕ × List ℕ)) :
            (ws.map (fun w => (q::w.1,w.2))).map Prod.fst =
              (ws.map Prod.fst).map (List.cons q) := by simp [List.map_map,Function.comp_def]
        rw [he]
        exact htake.map (fun _ _ h => List.cons.inj h |>.2)
      · simp
    · intro a ha b hb he
      subst b
      apply hfree a ha
      split at hb
      · obtain ⟨⟨_,_⟩,hm,rfl⟩ := List.mem_map.mp hb
        obtain ⟨⟨_,_⟩,_,hi⟩ := List.mem_map.mp hm
        cases hi
        simp
      · have he : a = [q] := by simpa using hb
        simp [he]

private theorem sieveProduct_as_prod (ps : List ℕ) :
    UpperMass.sieveProduct primeDensity ps = (ps.map UpperProduct.sieveFactor).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [UpperMass.sieveProduct,ih,UpperProduct.sieveFactor,primeDensity]

private theorem sieveProduct_pos (ps : List ℕ) (hp : ∀ p ∈ ps, (2:ℝ) < p) :
    0 < UpperMass.sieveProduct primeDensity ps := by
  induction ps with
  | nil => exact zero_lt_one
  | cons p ps ih =>
    exact mul_pos (strict_factor_pos p (hp p (by simp)))
      (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

/-- Division by the full sieve product cancels the entire tail, leaving
only the inverse factors on the prefix ending at the rejection. -/
theorem firstRejectedWeight_div_product (front t w : List ℕ)
    (hp : ∀ p ∈ t, (2:ℝ) < p) :
    firstRejectedMass primeDensity (w,t) / UpperMass.sieveProduct primeDensity (front++t) =
      (w.map primeDensity).prod / (front.map UpperProduct.sieveFactor).prod := by
  unfold firstRejectedMass
  simp only [sieveProduct_as_prod,List.map_append,List.prod_append]
  have ht : (t.map UpperProduct.sieveFactor).prod ≠ 0 := by
    rw [← sieveProduct_as_prod]
    exact (sieveProduct_pos t hp).ne'
  exact mul_div_mul_right _ _ ht

/-- Every normalized first rejection is dominated by the actual
reciprocal product down to its last prime. The input list may omit
arbitrary primes, in particular every prime dividing N. -/
theorem firstRejectedWeight_le (x : ℝ) (passes : List ℕ → ℕ → Bool)
    (upper : Bool) (ps w t : List ℕ) (hps : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x)
    (hw : (w,t) ∈ firstRejectedWords passes upper ps []) :
    ∃ earlier p i, w = earlier ++ [p] ∧ i < (sortedPrimes x).length ∧ primeAt x i = p ∧
      firstRejectedMass primeDensity (w,t) / UpperMass.sieveProduct primeDensity ps ≤
        (w.map primeDensity).prod / UpperLabels.endpoint (indexedDensity x) (i+1) := by
  obtain ⟨front,earlier,p,rfl,hw',hsub⟩ := firstRejected_prefix passes upper ps [] w t hw
  have hpin := hp p (by simp)
  obtain ⟨i,hi,hip⟩ := primeAt_all x p hpin
  refine ⟨earlier,p,i,hw',hi,hip,?_⟩
  have hfront : (front++[p]).Sublist (front++p::t) := by
    exact ((List.nil_sublist t).cons_cons p).append_left front
  have htail (q : ℕ) (hq : q ∈ t) : (2:ℝ) < q := by
    have := (mem_primeInterval.mp (hp q (by simp [hq]))).2.1
    linarith
  have hword (q : ℕ) (hq : q ∈ w) : 0 ≤ primeDensity q := by
    have hs : w.Sublist (front++[p]) := hw' ▸ hsub.append (List.Sublist.refl [p])
    have := (mem_primeInterval.mp (hp q (hfront.subset (hs.subset hq)))).2.1
    exact one_div_nonneg.mpr (by linarith)
  have hposw : 0 ≤ (w.map primeDensity).prod := List.prod_nonneg (by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact hword q hq)
  rw [show front++p::t = (front++[p])++t by simp,
    firstRejectedWeight_div_product _ _ _ htail,indexed_endpoint_eq_product x i hi,hip]
  have hnd : (front++[p]).Nodup := (hps.imp (fun hm => ne_of_gt hm)).sublist hfront
  rw [← List.prod_toFinset _ hnd,div_eq_mul_inv,div_eq_mul_inv,
    ← Finset.prod_inv_distrib,← Finset.prod_inv_distrib]
  apply mul_le_mul_of_nonneg_left _ hposw
  have hsubprod : (front++[p]).toFinset ⊆ primeInterval p x := by
    intro q hq
    have hq' := List.mem_toFinset.mp hq
    have hpr := mem_primeInterval.mp (hp q (hfront.subset hq'))
    refine mem_primeInterval.mpr ⟨hpr.1,?_,hpr.2.2⟩
    rcases List.mem_append.mp hq' with h | h
    · have hqp : q > p := (List.pairwise_append.mp hps).2.2 q h p (by simp)
      exact_mod_cast hqp.le
    · have he : q = p := by simpa using h
      simp [he]
  have hpos (q : ℕ) (hq : q ∈ primeInterval p x) : 0 < UpperProduct.sieveFactor q :=
    strict_factor_pos q (by linarith [(mem_primeInterval.mp hpin).2.1,
      (mem_primeInterval.mp hq).2.1])
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hsubprod
  · intro q hq
    exact (inv_pos.mpr (hpos q (hsubprod hq))).le
  · intro q hq _
    rw [← one_div]
    apply (le_div_iff₀ (hpos q hq)).2
    unfold UpperProduct.sieveFactor
    have : 0 ≤ 1/((q:ℝ)-1) := one_div_nonneg.mpr (by
      linarith [(mem_primeInterval.mp hpin).2.1,(mem_primeInterval.mp hq).2.1])
    linarith

end
end ChenSections.UpperSupportProof
