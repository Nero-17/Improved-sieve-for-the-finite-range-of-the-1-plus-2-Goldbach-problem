import ChenSections.LowerOrdinaryProofExplicit
import ChenSections.LowerOrdinaryProofUpperMoment

/-! Replacing imprimitive columns from the mixed family by the original
unpruned quadratic sum of their inducing primitive character. -/

namespace ChenSections.LowerOrdinaryProof

open DirichletCharacter
open scoped BigOperators Classical
noncomputable section

theorem primitive_value_on_coprime {M n : ℕ} (χ : DirichletCharacter ℂ M) (hn : n.Coprime M) :
    χ (n : ZMod M) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
  calc
    _ = (changeLevel χ.conductor_dvd_level χ.primitiveCharacter) (n : ZMod M) := by rw [changeLevel_primitiveCharacter]
    _ = _ := by simpa using changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level hn.isCoprime

theorem additional_outer_pruning {N q j f : ℕ} [NeZero f] (hN : 0 < N) (hq : q.Prime) (hj : 0 < j)
    (χ : DirichletCharacter ℂ f) :
    ‖(∑ n ∈ prunedInputs N, (mangoldtWeight N n : ℂ)*χ (n : ZMod f)) -
      ∑ n ∈ outerInputs N (q^j), (mangoldtWeight N n : ℂ)*χ (n : ZMod f)‖ ≤ Real.log N/4 := by
  let column (n : ℕ) := (mangoldtWeight N n : ℂ)*χ (n : ZMod f)
  have heq : outerInputs N (q^j) = (prunedInputs N).filter (fun n => ¬q ∣ n) := by
    ext n
    rw [outerInputs,Finset.mem_filter,Finset.mem_filter,Nat.coprime_pow_right_iff hj,
      show n.Coprime q ↔ q.Coprime n from Nat.coprime_comm,hq.coprime_iff_not_dvd]
  have hpart := Finset.sum_filter_add_sum_filter_not (prunedInputs N) (fun n => q ∣ n) column
  rw [← heq] at hpart
  change ‖(∑ n ∈ prunedInputs N, column n) - ∑ n ∈ outerInputs N (q^j), column n‖ ≤ _
  rw [← hpart,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  have hlt (n : ℕ) (hn : n ∈ prunedInputs N) := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  refine le_trans (Finset.sum_le_sum (fun n hn => ?_))
    (divisible_inputs_cost (prunedInputs N) hq hN (fun n hn => (hlt n hn).le))
  dsimp [column]
  have hwt := mangoldtWeight_nonneg (hlt n (Finset.mem_filter.mp hn).1)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt]
  exact mul_le_of_le_one_right hwt (χ.norm_le_one _)

/-- Each true mixed-level column differs from the complete primitive
quadratic sum by less than 1097, uniformly throughout the first cell. -/
theorem primitive_mixed_column_comparison {N M q j : ℕ} [NeZero M] (hN : 0 < N)
    (hhi : Real.log (N : ℝ) ≤ 43) (hq : q.Prime) (hj : 0 < j)
    (hinputs : ∀ n ∈ outerInputs N (q^j), n.Coprime M) (χ : DirichletCharacter ℂ M) :
    ‖(∑ n ∈ outerInputs N (q^j), (mangoldtWeight N n : ℂ)*χ (n : ZMod M)) -
      fullColumn N χ.conductor χ.primitiveCharacter‖ ≤ 1097 := by
  let : NeZero χ.conductor := ⟨fun h => by
    have hd := χ.conductor_dvd_level
    rw [h,zero_dvd_iff] at hd
    exact NeZero.ne M hd⟩
  have heq := Finset.sum_congr (s₁ := outerInputs N (q^j)) rfl (fun n hn =>
    congrArg (fun z : ℂ => (mangoldtWeight N n : ℂ)*z) (primitive_value_on_coprime χ (hinputs n hn)))
  rw [heq]
  let middle := ∑ n ∈ prunedInputs N, (mangoldtWeight N n : ℂ)*χ.primitiveCharacter (n : ZMod χ.conductor)
  have h1 := additional_outer_pruning hN hq hj χ.primitiveCharacter
  have h2 := character_pruning_cost hN hhi χ.primitiveCharacter
  rw [norm_sub_rev] at h1 h2
  have h := dist_triangle (∑ n ∈ outerInputs N (q^j), (mangoldtWeight N n : ℂ)*χ.primitiveCharacter
    (n : ZMod χ.conductor)) middle (fullColumn N χ.conductor χ.primitiveCharacter)
  simp only [dist_eq_norm] at h
  exact h.trans ((add_le_add h1 h2).trans (by linarith))

theorem centered_mixed_column {N M q j : ℕ} [NeZero M] (hN : 0 < N)
    (hhi : Real.log (N : ℝ) ≤ 43) (hq : q.Prime) (hj : 0 < j) (hNM : N.Coprime M)
    (hinputs : ∀ n ∈ outerInputs N (q^j), n.Coprime M) (χ : DirichletCharacter ℂ M) :
    ‖weightedOuterColumn N (q^j) M χ - (if χ = 1 then (N : ℂ)/6 else 0)‖ ≤
      ‖fullColumn N χ.conductor χ.primitiveCharacter - (if χ = 1 then (N : ℂ)/6 else 0)‖ + 1097 := by
  let main : ℂ := if χ=1 then (N : ℂ)/6 else 0
  let terms := ∑ n ∈ outerInputs N (q^j), (mangoldtWeight N n : ℂ)*χ (n : ZMod M)
  have hphase : star (χ ((N : ℤ) : ZMod M)) * main = main := by
    by_cases hone : χ=1
    · subst χ
      rw [← ZMod.coe_unitOfIsCoprime (N : ℤ) hNM.isCoprime, MulChar.one_apply_coe,star_one,one_mul]
    · simp [main,hone]
  change ‖star (χ ((N : ℤ) : ZMod M))*terms-main‖ ≤ _
  rw [← hphase,← mul_sub,norm_mul,norm_star]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  have h := dist_triangle terms (fullColumn N χ.conductor χ.primitiveCharacter) main
  simp only [dist_eq_norm] at h
  apply h.trans
  rw [add_comm]
  exact add_le_add (le_refl _) (primitive_mixed_column_comparison hN hhi hq hj hinputs χ)

/-- The averaged full primitive estimate needed by the mixed Fourier
moment. Its additive residue allowance of two and all actual prime-chain
losses together fit inside the manuscript's 10^-5 times sqrt(N). -/
theorem averaged_primitive_transfer {N M q j : ℕ} [NeZero M] (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hq : q.Prime) (hj : 0 < j) (hNM : N.Coprime M)
    (hinputs : ∀ n ∈ outerInputs N (q^j), n.Coprime M)
    (family : DirichletCharacter ℂ (q^j) → DirichletCharacter ℂ M) (B : ℝ)
    (hfull : (∑ ξ : DirichletCharacter ℂ (q^j),
      ‖fullColumn N (family ξ).conductor (family ξ).primitiveCharacter -
        (if family ξ = 1 then (N : ℂ)/6 else 0)‖) ≤ ((q^j).totient : ℝ)*(Real.sqrt N*B + 2)) :
    (∑ ξ : DirichletCharacter ℂ (q^j),
      ‖weightedOuterColumn N (q^j) M (family ξ) -
        (if family ξ = 1 then (N : ℂ)/6 else 0)‖) ≤
      ((q^j).totient : ℝ) * (Real.sqrt N*(B+0.00001)) := by
  let : NeZero (q^j) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (DirichletCharacter ℂ (q^j))))
    (fun ξ _ => centered_mixed_column hN hhi hq hj hNM hinputs (family ξ))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,nsmul_eq_mul] at hsum
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrec : 1/Real.sqrt (N : ℝ) < 0.000000000502 := by
    calc
      _ = Real.exp (-(Real.log N/2)) := by rw [Real.exp_neg,Real.exp_half,Real.exp_log hNr,one_div]
      _ ≤ Real.exp ((-42.83 : ℝ)/2) := Real.exp_le_exp.mpr (by linarith)
      _ < _ := LowerOrdinary.exp_negative_half_bound
  have hsmall := (div_lt_iff₀ (Real.sqrt_pos.mpr hNr)).mp hrec
  apply hsum.trans
  apply (add_le_add hfull le_rfl).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end
end ChenSections.LowerOrdinaryProof
