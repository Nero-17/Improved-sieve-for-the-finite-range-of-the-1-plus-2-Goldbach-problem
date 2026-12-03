import ChenSections.UpperBranchRect
import ChenSections.UpperProduct
import ChenSections.UpperSupportProofInputs

namespace ChenSections.UpperBranchPairs
open Real Finset UpperBranchRect UpperSupportProof

noncomputable def smallerPrimes (N q : ℕ) (y : ℝ) : Finset ℕ :=
  (range (N+1)).filter fun r => r.Prime ∧ y ≤ (r:ℝ) ∧ (q:ℝ)*r^2 ≤ 1.0001*N

private noncomputable def factors (y : ℝ) (n : ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ t : ℕ×ℕ, t.1.Prime ∧ t.2.Prime ∧ y ≤ (t.1:ℝ) ∧ t.1 ≤ t.2 ∧ n=t.1*t.2
    then h.choose else (0,0)

private theorem factors_spec {y : ℝ} {n : ℕ}
    (h : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ y ≤ (r:ℝ) ∧ r ≤ s ∧ n=r*s) :
    (factors y n).1.Prime ∧ (factors y n).2.Prime ∧ y ≤ ((factors y n).1:ℝ) ∧
      (factors y n).1 ≤ (factors y n).2 ∧ n=(factors y n).1*(factors y n).2 := by
  obtain ⟨r,s,hr,hs,hy,hle,hn⟩ := h
  have h' : ∃ t : ℕ×ℕ, t.1.Prime ∧ t.2.Prime ∧ y ≤ (t.1:ℝ) ∧ t.1 ≤ t.2 ∧ n=t.1*t.2 :=
    ⟨(r,s),hr,hs,hy,hle,hn⟩
  simp only [factors,dite_eq_left h']
  exact h'.choose_spec

private theorem block_separated {z y : ℝ} (hz : 0 < z) {i j : ℕ} (hij : i < j) :
    blockEnd z y i ≤ blockStart z j := by
  have hlog : 0 < log 1.0001 := log_pos (by norm_num)
  have hcast : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  refine (min_le_left _ _).trans ?_
  unfold blockStart
  have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcast hlog.le)
  rw [add_mul,one_mul,exp_add,exp_log (by norm_num)] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hz.le]

/-- Count all points of all occupied enlarged rectangles by genuine primes
q,r and the prime-counting function of the allowed remaining factor. -/
theorem count_by_prime_pairs (N : ℕ) {z y : ℝ} (hz : 0 < z) :
    (∑ i ∈ occupied N z y, (rectPairs N (blockStart z i) (blockEnd z y i) y).card) ≤
      ∑ q ∈ primeInterval z y, ∑ r ∈ smallerPrimes N q y,
        (UpperProduct.primesAtMost (1.0001*(N:ℝ)/((q:ℝ)*(r:ℝ)))).card := by
  classical
  let A := (occupied N z y).sigma (fun i => rectPairs N (blockStart z i) (blockEnd z y i) y)
  let B := (primeInterval z y).sigma fun q => (smallerPrimes N q y).sigma fun r =>
    UpperProduct.primesAtMost (1.0001*(N:ℝ)/((q:ℝ)*(r:ℝ)))
  let encode : ((i:ℕ) × (ℕ×ℕ)) → ((q:ℕ) × ((r:ℕ) × ℕ)) :=
    fun v => ⟨v.2.1,⟨(factors y v.2.2).1,(factors y v.2.2).2⟩⟩
  have hbound {i q n : ℕ} (h : (⟨i,(q,n)⟩ : (i:ℕ)×(ℕ×ℕ)) ∈ A) :
      blockStart z i ≤ (q:ℝ) ∧ (q:ℝ) < blockEnd z y i :=
    ⟨(mem_filter.mp (mem_sigma.mp h).2).2.2.1,(mem_filter.mp (mem_sigma.mp h).2).2.2.2.1⟩
  have hfac {i q n : ℕ} (h : (⟨i,(q,n)⟩ : (i:ℕ)×(ℕ×ℕ)) ∈ A) :
      n=(factors y n).1*(factors y n).2 :=
    (factors_spec (mem_filter.mp (mem_sigma.mp h).2).2.2.2.2.2).2.2.2.2
  have hcard : A.card ≤ B.card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨i,q,n⟩ h
      obtain ⟨hmem,hq,hstart,hend,hn,hw⟩ := mem_filter.mp (mem_sigma.mp h).2
      obtain ⟨hr,hs,hy,hrs,hprod⟩ := factors_spec hw
      have hZ : 0 < blockStart z i := mul_pos hz (exp_pos _)
      have hzi : z ≤ blockStart z i :=
        le_mul_of_one_le_right hz.le (one_le_exp (by positivity))
      have hnN := mem_range.mp (mem_product.mp hmem).2
      have hrN : (factors y n).1 ≤ n :=
        (Nat.le_mul_of_pos_right _ hs.pos).trans hprod.ge
      have hqn : (q:ℝ)*n ≤ 1.0001*N := by
        have hqZ := hend.le.trans (min_le_left _ _)
        have hm := (le_div_iff₀ hZ).mp hn
        nlinarith only [mul_le_mul_of_nonneg_right hqZ (Nat.cast_nonneg n),hm]
      have hr₀ : (0:ℝ) < (factors y n).1 := by exact_mod_cast hr.pos
      have hq₀ : (0:ℝ) < q := by exact_mod_cast hq.pos
      have hRS : ((factors y n).1:ℝ) ≤ (factors y n).2 := by exact_mod_cast hrs
      have hn' := congrArg (fun m : ℕ => (m:ℝ)) hprod
      push_cast at hn'
      rw [hn'] at hqn
      apply mem_sigma.mpr
      refine ⟨mem_primeInterval.mpr ⟨hq,hzi.trans hstart,hend.trans_le (min_le_right _ _)⟩,
        mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((hrN.trans_lt hnN).trans (Nat.lt_succ_self _)),hr,hy,?_⟩,?_⟩⟩
      · nlinarith only [hqn,mul_le_mul_of_nonneg_left hRS (mul_nonneg hq₀.le hr₀.le)]
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),hs⟩
        exact (le_div_iff₀ (mul_pos hq₀ hr₀)).mpr (by nlinarith only [hqn])
    · rintro ⟨i,q,n⟩ hi ⟨j,q',n'⟩ hj he
      have hq := congrArg Sigma.fst he
      change q=q' at hq
      subst q'
      have hr := congrArg (fun t : (q:ℕ) × ((r:ℕ) × ℕ) => t.2.1) he
      have hs := congrArg (fun t : (q:ℕ) × ((r:ℕ) × ℕ) => t.2.2) he
      have hn : n=n' := by rw [hfac hi,hfac hj]; exact congrArg₂ (·*·) hr hs
      obtain ⟨hiz,hiy⟩ := hbound hi
      obtain ⟨hjz,hjy⟩ := hbound hj
      have hij : i=j := by
        rcases lt_trichotomy i j with h|h|h
        · exact False.elim (not_lt_of_ge (block_separated hz h) (hjz.trans_lt hiy))
        · exact h
        · exact False.elim (not_lt_of_ge (block_separated hz h) (hiz.trans_lt hjy))
      subst i; subst n
      rfl
  simpa [A,B,card_sigma] using hcard

end ChenSections.UpperBranchPairs
