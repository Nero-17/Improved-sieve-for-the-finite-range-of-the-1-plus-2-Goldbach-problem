import ChenSections.UpperBranchCanonical
import ChenSections.UpperBranchSwitchAssembly

namespace ChenSections.UpperBranchCanonicalSwitch
open Real Finset UpperSupportProof UpperBranchCanonical UpperBranchSwitchAssembly UpperBranchProof
open UpperBranchWeights UpperBranchRect UpperMassProof
open scoped Classical

private theorem modEq_indicator (N : ℕ) (x s : ℝ) (hx : x ≤ N) (a b : ℕ) :
    (if rectKeep N (sievePrimes N x) (a,b) then (1:ℝ) else 0) ≤
      divisorWeight (canRow N x s true).divisors (canRow N x s true).coefficient
        (fun d => Nat.ModEq d (a*b) N) := by
  let m := if a*b ≤ N then N-a*b else a*b-N
  have heq (d : ℕ) : Nat.ModEq d (a*b) N ↔ d ∣ m := by
    by_cases h : a*b ≤ N
    · simpa only [m,ite_eq_left h] using (@Nat.modEq_iff_dvd' d (a*b) N h)
    · rw [show m=a*b-N by simp [m,h],←Nat.modEq_iff_dvd' (by omega : N≤a*b)]
      exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  have h := (canRow_pointwise N x s m).2
  simpa only [rectKeep,sieve_eq_eligible hx,heq,DivisorRow.value] using h

theorem switched_row (N : ℕ) (hN : N ≠ 0) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L) :
    SwitchedRow N L (canRow N (exp (L/3)) (0.474/(1/3)) true) := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hy : exp (L/3) ≤ N := by rw [←exp_log hN0,hlog]; exact exp_le_exp.mpr (by linarith)
  refine ⟨canRow_bounded N _ _ true,fun i hi v hv => modEq_indicator N _ _ hy v.1 v.2,?_⟩
  exact actualMeanRow_upper_mass N _ _ (by norm_num)

theorem switched_support (hpsi : IntegratedPsiBound) (N : ℕ) (he : Even N) {L : ℝ}
    (hlog : log N=L) (hL : 4600 ≤ L) (d : ℕ)
    (hd : d ∈ (canRow N (exp (L/3)) (0.474/(1/3)) true).divisors) :
    d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d ∧ d.Coprime N := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hpos,hcop,_⟩ := canRow_arithmetic N _ _ true d hd
  have hoc := canRow_support (tail_prod hpsi) N (exp (L/3)) (0.474/(1/3)) true he
    (by rw [log_exp]; linarith) (one_lt_exp_iff.mpr (by positivity)) (by norm_num) d hd
  rw [log_exp,show (0.474/(1/3))*(L/3)=0.474*L by ring] at hoc
  have hh := hoc.trans_lt (UpperSupport.support_halfline L hL).2
  have hbound := modulus_below_H N d 6 1.5 (hlog ▸ hL) (by norm_num) (hlog ▸ hh)
  rw [hlog,show L^(6:ℝ)=L^6 by norm_cast] at hbound
  have hodd : Odd d := by
    rw [←Nat.not_even_iff_odd]
    intro hh
    have h := Nat.dvd_gcd (even_iff_two_dvd.mp hh) (even_iff_two_dvd.mp he)
    change d.gcd N=1 at hcop
    rw [hcop] at h
    norm_num at h
  exact ⟨Finset.mem_Icc.mpr ⟨hpos,Nat.le_floor hbound.le⟩,canRow_squarefree N _ _ true d hd,hodd,hcop⟩

end ChenSections.UpperBranchCanonicalSwitch
