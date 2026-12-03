import ChenSections.LowerOrdinaryProofTail
import ChenSections.LowerRowProofAbel

/-! Sum the actual prime progressions over their exact first-power and
square supports, including the half-square above the medium cutoff. -/

namespace ChenSections.LowerOrdinaryProof

open LowerArithmetic LowerCounting LowerRowProof Manuscript
open scoped BigOperators Classical
noncomputable section

def rowChargeAt (rows : List Row) (p : ℕ) : ℝ :=
  (rows.map (fun r => if (r.u : ℝ) < Real.log p ∧ Real.log p ≤ r.w
    then weight r.j r.coeff (Real.log p)/p else 0)).sum

theorem charge_sum_over_rows (S : Finset ℕ) (rows : List Row) :
    (∑ p ∈ S, rowChargeAt rows p) = (rows.map (primeRowSum S)).sum := by
  induction rows with
  | nil => simp [rowChargeAt]
  | cons r rows ih =>
    simp only [rowChargeAt,List.map_cons,List.sum_cons,Finset.sum_add_distrib,primeRowSum] at ih ⊢
    rw [ih]

def firstIndices (N : ℕ) := sievePrimes N ordinaryCutoff (fun q => (q : ℝ) ≤ mediumCutoff)
def highIndices (N : ℕ) := sievePrimes N ordinaryCutoff (fun q => ¬(q : ℝ) ≤ mediumCutoff)
def allIndices (N : ℕ) := sievePrimes N ordinaryCutoff (fun _ => True)
def squareIndices (N : ℕ) := (allIndices N).filter (fun q => q*q ≤ N)

theorem mem_firstIndices {q N : ℕ} (h : q ∈ firstIndices N) :
    q.Prime ∧ ordinaryCutoff < (q : ℝ) ∧ (q : ℝ) ≤ mediumCutoff := by
  simp only [firstIndices,sievePrimes,Finset.mem_filter] at h
  exact h.2

theorem mem_allIndices {q N : ℕ} (h : q ∈ allIndices N) : q.Prime := by
  simp only [allIndices,sievePrimes,Finset.mem_filter] at h
  exact h.2.1

theorem progression_score_partition (N : ℕ) (he : Even N) :
    mangoldtScore N = siftedProgression N 1 - (∑ q ∈ firstIndices N, siftedProgression N q)/2 -
      (∑ q ∈ squareIndices N, siftedProgression N (q*q))/2 -
      (∑ q ∈ highIndices N, siftedProgression N (q*q))/2 := by
  have hl : (allIndices N).filter (fun q : ℕ => (q : ℝ) ≤ mediumCutoff) = firstIndices N := by
    ext q
    simp [allIndices,firstIndices,sievePrimes,and_assoc]
  have hh : (allIndices N).filter (fun q : ℕ => ¬(q : ℝ) ≤ mediumCutoff) = highIndices N := by
    ext q
    simp [allIndices,highIndices,sievePrimes,and_assoc]
  have hp := Finset.sum_filter_add_sum_filter_not (allIndices N) (fun q => (q : ℝ) ≤ mediumCutoff)
    (fun q => siftedProgression N (q*q))
  rw [hl,hh,square_progression_support N (allIndices N)] at hp
  change _ + _ = ∑ q ∈ squareIndices N, siftedProgression N (q*q) at hp
  rw [mangoldtScore_eq_progressions N he]
  change siftedProgression N 1 -
    (∑ q ∈ firstIndices N, (siftedProgression N q + siftedProgression N (q*q)))/2 -
    (∑ q ∈ highIndices N, siftedProgression N (q*q)) = _
  rw [Finset.sum_add_distrib]
  linarith

theorem natural_set_below (S : Finset ℕ) {y : ℝ} (hy : 0 ≤ y) (hS : ∀ p ∈ S, 0 < p ∧ (p : ℝ) ≤ y) :
    (S.card : ℝ) ≤ y := by
  have hs : S ⊆ Finset.Icc 1 ⌊y⌋₊ := by
    intro p h
    exact Finset.mem_Icc.mpr ⟨(hS p h).1,Nat.le_floor (hS p h).2⟩
  have hc := Finset.card_le_card hs
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact le_trans (by exact_mod_cast hc) (Nat.floor_le hy)

theorem actual_high_square_sum {N : ℕ} (hN : 0 < N) (he : Even N) :
    (∑ q ∈ highIndices N, siftedProgression N (q*q)) ≤
      Real.log N*((N : ℝ)/(12*(mediumCutoff-1))+Real.sqrt N/4) := by
  have hy : 1 < mediumCutoff := Real.one_lt_exp_iff.mpr (by norm_num)
  apply sampled_square_tail hN he (highIndices N) hy
  intro q hq
  simp only [highIndices,sievePrimes,Finset.mem_filter] at hq
  obtain ⟨hprime,hcut,hhigh⟩ := hq.2
  have hneq : q ≠ 2 := by
    intro heq
    subst q
    have h := LowerOrdinary.first_cell_cutoff.1
    unfold ordinaryCutoff at hcut
    norm_num at hcut
    linarith
  exact ⟨hprime.odd_of_ne_two hneq,lt_of_not_ge hhigh⟩

/-- The exact normalized high-square allowance, with the sampling
endpoints kept out of its 0.000016 budget. -/
theorem extra_high_main_bound {N : ℕ} (hN : 0 < N) (hhi : Real.log (N : ℝ) ≤ 43) :
    Real.log N*((N : ℝ)/(12*(mediumCutoff-1)))/2 <
      0.000016*(((N : ℝ)/6)*lowerProduct N) := by
  have hv := lowerProduct_pos N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : 1 < mediumCutoff := Real.one_lt_exp_iff.mpr (by norm_num)
  have ha := square_tail_sampling_charge N
  have hh := mul_lt_mul_of_pos_right ha (mul_pos (by positivity : 0 < (N : ℝ)/6) hv)
  apply lt_of_le_of_lt _ hh
  calc
    _ ≤ 43*((N : ℝ)/(12*(mediumCutoff-1)))/2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhi (by positivity)) (by norm_num)
    _ = _ := by field_simp; ring

theorem sum_row_charges (S : Finset ℕ) (rows : List Row) (value : ℕ → ℝ)
    (scale base extra : ℝ) (he : 0 ≤ extra) (hpos : ∀ p ∈ S, 0 < p)
    (h : ∀ p ∈ S, value p ≤ scale*rowChargeAt rows p + base +
      if (p : ℝ) ≤ mediumCutoff then extra else 0) :
    (∑ p ∈ S, value p) ≤ scale*(rows.map (primeRowSum S)).sum +
      (S.card : ℝ)*base + mediumCutoff*extra := by
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,charge_sum_over_rows,
    ← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hc := natural_set_below (S.filter fun p : ℕ => (p : ℝ) ≤ mediumCutoff) (Real.exp_pos _).le
    (fun p hp => ⟨hpos p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc he)

/-- From the first-cell character estimates at each individual outer
prime to the concrete prime score, with summation, endpoint and high-square
allowances all paid on the actual supports. -/
theorem ordinary_score_of_individual_rows {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hlower : 0.99944*(((N : ℝ)/6)*lowerProduct N) < siftedProgression N 1)
    (hfirst : ∀ p ∈ firstIndices N, siftedProgression N p ≤
      (((N : ℝ)/6)*lowerProduct N)*rowChargeAt firstRows p + 15*(Real.log N/4))
    (hsq : ∀ p ∈ squareIndices N, siftedProgression N (p*p) ≤
      (((N : ℝ)/6)*lowerProduct N)*rowChargeAt squareRows p + Real.log N/4 +
      if (p : ℝ) ≤ mediumCutoff then 15*(Real.log N/4) else 0)
    (hcolumns : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (firstRows.map (primeRowSum P)).sum/2 < 0.80630 ∧ (squareRows.map (primeRowSum P)).sum < 0.00586) :
    0.19019*(((N : ℝ)/6)*lowerProduct N) < ordinaryPrimeScore N := by
  let scale := ((N : ℝ)/6)*lowerProduct N
  have hscale : 0 < scale := mul_pos (by positivity : 0 < (N : ℝ)/6) (lowerProduct_pos N)
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have hp₁ (p : ℕ) (h : p ∈ firstIndices N) : p.Prime := (mem_firstIndices h).1
  have hp₂ (p : ℕ) (h : p ∈ allIndices N) : p.Prime := mem_allIndices h
  have hpₛ (p : ℕ) (h : p ∈ squareIndices N) : p.Prime := hp₂ p (Finset.mem_filter.mp h).1
  have hf := sum_row_charges (firstIndices N) firstRows (siftedProgression N) scale 0
    (15*(Real.log N/4)) (by positivity) (fun p h => (hp₁ p h).pos) (fun p h => by
      simpa only [add_zero,ite_eq_left (mem_firstIndices h).2.2] using hfirst p h)
  have hs := sum_row_charges (squareIndices N) squareRows (fun p => siftedProgression N (p*p)) scale
    (Real.log N/4) (15*(Real.log N/4)) (by positivity) (fun p h => (hpₛ p h).pos) hsq
  have hsc : ((squareIndices N).card : ℝ) ≤ Real.sqrt N :=
    square_indices_card_le N (allIndices N) (fun p h => (hp₂ p h).pos)
  have hsqc := mul_le_mul_of_nonneg_right hsc (show 0 ≤ Real.log N / 4 by positivity)
  have hfnum := mul_lt_mul_of_pos_left (hcolumns (firstIndices N) hp₁).1 hscale
  have hsnum := mul_lt_mul_of_pos_left (hcolumns (squareIndices N) hpₛ).2 hscale
  have hextra := actual_high_square_sum hN he
  have hmain := extra_high_main_bound hN hhi
  have hcost := (div_lt_iff₀ hscale).mp (aggregate_small_costs hN hlo hhi)
  have hpow := mangoldtScore_le_primeScore_add_costs hN he
  have hdelta := mul_le_mul_of_nonneg_right (sqrt_cast_bound N) (show 0 ≤ Real.log N/4 by positivity)
  have hmargin := mul_pos (show (0 : ℝ) < 0.99944 - 0.80630 - 0.00586/2 - 0.000016 - 0.0000004 - 0.19019
    by norm_num) hscale
  have hnon := mul_nonneg hlog (Real.exp_pos (243/16)).le
  change 0 ≤ Real.log (N : ℝ)*mediumCutoff at hnon
  change _ < 0.000016*scale at hmain
  change 0.99944*scale < _ at hlower
  rw [progression_score_partition N he] at hpow
  change 0.19019*scale < _
  linarith only [hf,hs,hsqc,hfnum,hsnum,hextra,hmain,hcost,hpow,hdelta,hmargin,hlower,hnon]

end
end ChenSections.LowerOrdinaryProof
