import ChenSections.SectionFourProgression
import ChenSections.SectionFourProgressionColumns

namespace ChenSections.SectionFourProgression
open LowerOrdinaryProof
open scoped Classical BigOperators ArithmeticFunction.vonMangoldt
noncomputable section

theorem pruned_quadratic_loss {N M : ℕ} [NeZero M] (hN : 0<N)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime) (χ : DirichletCharacter ℂ M) :
    ‖prunedQuadraticColumn N M P χ-fullColumn N χ.conductor χ.primitiveCharacter‖ ≤
      (((N.primeFactors∪M.primeFactors)∪P).card:ℝ)*Real.log N/4 := by
  have h := pruned_column_comparison hN P hP χ (fun n => 4*mangoldtWeight N n) (by
    intro n hn
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (mangoldtWeight_nonneg hn))]
    linarith only [mangoldtWeight_le_quarter n N])
  have hf (f : ℕ) (ψ : DirichletCharacter ℂ f) (S : Finset ℕ) :
      (∑ n ∈ S, ((4*mangoldtWeight N n:ℝ):ℂ)*ψ (n:ZMod f)) =
      4*∑ n ∈ S, ((mangoldtWeight N n:ℝ):ℂ)*ψ (n:ZMod f) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  unfold prunedColumn at h
  rw [hf,hf,← mul_sub,norm_mul] at h
  change _ ≤ _ at h
  unfold prunedQuadraticColumn prunedColumn fullColumn
  norm_num at h
  rw [Finset.union_assoc]
  linarith only [h]

local instance {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

/-- Individual quadratic estimate used in (30), including all requested roots. -/
theorem pruned_quadratic_individual [GeneralizedRiemannHypothesis] {N M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (P : Finset ℕ) (hP : ∀ p∈P, p.Prime) (hp16 : P.card≤16)
    (hlo : 42.83≤Real.log (N:ℝ)) (hlev : Real.log (M:ℝ) ≤ 3/5*Real.log N) :
    ‖prunedQuadraticColumn N M P χ-(if χ=1 then (N:ℂ)/6 else 0)‖ ≤
      Real.sqrt N*((50/193)*Real.log χ.conductor-1/16+(if χ=1 then 3/5 else 0))+
      (3*(Real.log N)^2+30*Real.log N+50) := by
  have hN := Nat.pos_of_ne_zero (show N≠0 by rintro rfl; norm_num at hlo)
  have h1 := pruned_quadratic_loss hN P hP χ
  have h2 := pruning_roots_cost hN.ne' (NeZero.ne M) P hp16 hlev
  have hc := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
    (show (χ.conductor:ℝ) ≤ M by exact_mod_cast Nat.le_of_dvd (NeZero.pos M) χ.conductor_dvd_level)
  have hi := quadratic_primitive χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hlo (hc.trans hlev)
  simp only [←χ.eq_one_iff_conductor_eq_one] at hi
  have ht := norm_sub_le_norm_sub_add_norm_sub (prunedQuadraticColumn N M P χ)
    (fullColumn N χ.conductor χ.primitiveCharacter) (if χ=1 then (N:ℂ)/6 else 0)
  nlinarith only [h1,h2,hi,ht,hlo,sq_nonneg (Real.log N)]

end
end ChenSections.SectionFourProgression
