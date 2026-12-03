import ChenSections.LowerOrdinaryProofNonprincipal
import ChenSections.LowerRowProofEulerLower
import ChenSections.LowerRowProofEulerPrincipal

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof LowerArithmetic Manuscript PrimitiveCharacters SquarefreeCharacters UpperSupportProof
open scoped Classical
noncomputable section

theorem small_level_log {S : Finset ℕ} {N : ℕ} (hs : S ⊆ LowerOrdinary.firstCellSievePrimes N) :
    Real.log (headLevel S) ≤ 240 := by
  have hp (p : ℕ) (h : p ∈ S) := LowerOrdinary.mem_firstCellSievePrimes.mp (hs h)
  have hsize : S.card ≤ 59 := by
    have hsub : S ⊆ Finset.range 59 := hs.trans ((Finset.filter_subset ..).trans (Finset.filter_subset ..))
    simpa using Finset.card_le_card hsub
  have hlog (p : ℕ) (h : p∈S) : Real.log (p:ℝ) ≤ 65/16 :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (hp p h).1.pos)).2 (hp p h).2.2.1
  unfold headLevel
  rw [Nat.cast_prod,Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).1.ne_zero)]
  have h := Finset.sum_le_sum hlog
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  have hcard : (S.card : ℝ) ≤ 59 := by exact_mod_cast hsize
  linarith

theorem nonprincipalLower_of_hadamard (N : ℕ)
    (hcolumn : ∀ (f : ℕ) [NeZero f], 1<f → Real.log (f:ℝ) ≤ 1000 →
      ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → primitiveHadamardColumnBound N f χ) :
    nonprincipalLowerEstimate N := by
  intro S hS hne χ hχ
  have hs := Finset.mem_powerset.mp hS
  have hp (p : ℕ) (h : p∈S) := (LowerOrdinary.mem_firstCellSievePrimes.mp (hs h)).1
  let : NeZero (headLevel S) := ⟨(squarefree_prime_product S hp).ne_zero⟩
  obtain ⟨p,hs'⟩ := hne
  have hf := (hp p hs').one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (headLevel S)))
    (Finset.dvd_prod_of_mem id hs' : p ∣ headLevel S))
  have h := ordinary_lower_column_of_individual χ (hcolumn _ hf ((small_level_log hs).trans (by norm_num))
    χ (by simpa [primitiveFamily] using hχ))
  simpa [hf.ne'] using h

theorem outerPrimitive_of_hadamard (N : ℕ)
    (principal : ‖fullColumn N 1 1 - (N:ℂ)/6‖ ≤ 0.3*Real.sqrt N+1)
    (hcolumn : ∀ (f : ℕ) [NeZero f], 1<f → Real.log (f:ℝ) ≤ 1000 →
      ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → primitiveHadamardColumnBound N f χ) :
    outerPrimitiveEstimates N := by
  intro r hr _ q hq _ hlo hhi
  let H := headBlock r ∩ LowerOrdinary.firstCellSievePrimes N
  let T := tailSet r ∩ LowerOrdinary.firstCellSievePrimes N
  have hs : H ∪ T ⊆ LowerOrdinary.firstCellSievePrimes N := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hp (p : ℕ) (h : p∈H ∪ T) := (LowerOrdinary.mem_firstCellSievePrimes.mp (hs h)).1
  have hall : (firstRows++squareRows).all (fun r => decide ((65/16:ℚ) ≤ r.u ∧ r.w ≤ 22 ∧ 0<r.j ∧ r.j≤2))=true := by decide +kernel
  obtain ⟨hu,hw,hj,hj2⟩ := of_decide_eq_true (List.all_eq_true.mp hall r hr)
  have hqpos : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.pos
  have hu' : ((65/16:ℚ):ℝ) ≤ (r.u:ℝ) := Rat.cast_le.mpr hu
  have hcut : ordinaryCutoff < (q:ℝ) := (Real.lt_log_iff_exp_lt hqpos).1
    ((by norm_num at hu' ⊢; exact hu' : (65/16:ℝ) ≤ r.u).trans_lt hlo)
  have hlarge := large_of_prime_above_cutoff hq hcut
  let : NeZero q := ⟨hq.ne_zero⟩
  apply fullOuterCharacterEstimate_of_nonprincipal hq hlarge hj H T hp (coprime_actual_row hq hlarge hj N hr) principal
  intro f inst hf hd χ hprim
  have hsp : 0 < headLevel (H∪T) := Nat.pos_of_ne_zero (squarefree_prime_product (H∪T) hp).ne_zero
  have hfpos := Nat.pos_of_ne_zero (NeZero.ne f)
  have hle : f ≤ q^r.j*headLevel (H∪T) := Nat.le_of_dvd (Nat.mul_pos (pow_pos hq.pos _) hsp) hd
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hfpos)
    (show (f:ℝ)≤((q^r.j*headLevel (H∪T):ℕ):ℝ) by exact_mod_cast hle)
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (pow_ne_zero _ hqpos.ne') (Nat.cast_ne_zero.mpr hsp.ne'),Real.log_pow] at hlog
  have hq22 : Real.log (q:ℝ) ≤ 22 := hhi.trans (by exact_mod_cast hw)
  have hmul := mul_le_mul (show (r.j:ℝ)≤2 by exact_mod_cast hj2) hq22
    (Real.log_nonneg (by exact_mod_cast hq.one_le)) (by norm_num : 0≤(2:ℝ))
  exact hcolumn f (by omega) (by linarith only [hlog,hmul,small_level_log hs]) χ hprim

end
end ChenSections.LowerOrdinaryProof
