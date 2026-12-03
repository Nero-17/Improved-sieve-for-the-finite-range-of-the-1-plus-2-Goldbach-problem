import ChenSections.SectionFourProgressionPruning

namespace ChenSections.SectionFourProgression
open LowerOrdinaryProof
open scoped Classical ArithmeticFunction.vonMangoldt BigOperators
noncomputable section

def prunedColumn (N M : ℕ) (P : Finset ℕ) (χ : DirichletCharacter ℂ M) (w : ℕ → ℝ) : ℂ :=
  ∑ n ∈ (Finset.range N).filter (fun n => n.Coprime N ∧ ∀ p ∈ P, ¬p∣n),
    (w n : ℂ) * χ (n : ZMod M)

def prunedLinearColumn (N M : ℕ) (P : Finset ℕ) (χ : DirichletCharacter ℂ M) : ℂ :=
  prunedColumn N M P χ (fun n => (1-(n:ℝ)/N)*Λ n)

def prunedQuadraticColumn (N M : ℕ) (P : Finset ℕ) (χ : DirichletCharacter ℂ M) : ℂ :=
  prunedColumn N M P χ (mangoldtWeight N)

private theorem coprime_iff_avoids {n d : ℕ} (hd : d ≠ 0) :
    n.Coprime d ↔ ∀ p ∈ d.primeFactors, ¬p∣n := by
  constructor
  · intro hn p hp hpn
    have h := Nat.dvd_gcd hpn (Nat.mem_primeFactors.mp hp).2.1
    rw [hn.gcd_eq_one] at h
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h
  · intro h
    by_contra hn
    have hg : n.gcd d ≠ 1 := hn
    have hp := Nat.minFac_prime hg
    have hdvd := Nat.minFac_dvd (n.gcd d)
    exact h _ (Nat.mem_primeFactors.mpr ⟨hp,hdvd.trans (Nat.gcd_dvd_right ..),hd⟩)
      (hdvd.trans (Nat.gcd_dvd_left ..))

theorem pruned_column_comparison {N M : ℕ} [NeZero M] (hN : 0<N)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (χ : DirichletCharacter ℂ M)
    (w : ℕ → ℝ) (hw : ∀ n<N, |w n| ≤ Λ n) :
    ‖prunedColumn N M P χ w -
      ∑ n ∈ Finset.range N, (w n : ℂ)*χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤
      (((N.primeFactors∪M.primeFactors)∪P).card : ℝ)*Real.log N := by
  let F (n : ℕ) := (w n : ℂ)*χ.primitiveCharacter (n : ZMod χ.conductor)
  let S := (Finset.range N).filter (fun n => n.Coprime N ∧ ∀ p∈P, ¬p∣n)
  let R := (N.primeFactors ∪ M.primeFactors) ∪ P
  have hS : S.filter (fun n => n.Coprime M) =
      (Finset.range N).filter (fun n => ∀ p∈R, ¬p∣n) := by
    ext n
    simp only [S,R,Finset.mem_filter, Finset.mem_union, coprime_iff_avoids hN.ne',
      coprime_iff_avoids (NeZero.ne M)]
    aesop
  have hstay : prunedColumn N M P χ w = ∑ n ∈ S.filter (fun n => n.Coprime M), F n := by
    unfold prunedColumn
    change (∑ n ∈ S, (w n : ℂ)*χ (n : ZMod M)) = _
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : n.Coprime M
    · simp only [ite_eq_left h,F,primitive_value_on_coprime χ h]
    · have hz : χ (n : ZMod M) = 0 := by
        simpa only [Int.cast_natCast] using (χ.apply_eq_zero_iff (n:ℤ)).2
          (fun hc => h (Nat.isCoprime_iff_coprime.mp hc))
      simp [h,hz]
  rw [hstay,hS,norm_sub_rev]
  apply pruning_loss hN (Finset.range N) R F (fun n hn => (Finset.mem_range.mp hn).le)
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · rcases Finset.mem_union.mp h with h|h <;> exact Nat.prime_of_mem_primeFactors h
    · exact hP p h
  · intro n hn
    dsimp [F]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (χ.primitiveCharacter.norm_le_one _)).trans
      (hw n (Finset.mem_range.mp hn))

end
end ChenSections.SectionFourProgression
