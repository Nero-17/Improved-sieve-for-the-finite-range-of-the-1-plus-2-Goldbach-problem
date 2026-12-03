import ChenSections.UpperBranchPrimeSums
import ChenSections.UpperBranchMass
import ChenSections.UpperBranchWeights

namespace ChenSections.UpperBranchOrdinary
open Real Finset Set UpperSupport UpperSupportProof UpperBranchWeights UpperMassProof
open UpperBranchMass UpperSieveIntegrals

noncomputable def ordinaryWeight (u : ℝ) : ℝ := upperFunction ((0.4786-u)/0.089)

private theorem parameter_range {u : ℝ} (hu : u ∈ Set.Icc 0.089 (1/3)) :
    (0.4786-u)/0.089 ∈ Set.Icc 1 (sieveParameter-1) := by
  unfold sieveParameter
  constructor
  · apply (le_div_iff₀ (by norm_num)).mpr; linarith [hu.2]
  · apply (div_le_iff₀ (by norm_num)).mpr; linarith [hu.1]

private theorem weight_nonneg {u : ℝ} (hu : u ∈ Set.Icc 0.089 (1/3)) : 0 ≤ ordinaryWeight u :=
  upperFunction_nonneg (parameter_range hu)

private theorem large_prime {L : ℝ} (hL : 4600 ≤ L) : (10:ℝ)^15 ≤ exp (0.089*L) := by
  calc
    _ ≤ (2:ℝ)^60 := by norm_num
    _ = exp ((60:ℕ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
    _ ≤ _ := by apply exp_le_exp.mpr; norm_num; linarith [log_two_lt_d9]

/-- The genuine outer prime sum with denominator φ(q) entering the first
subtraction in Chen's ordinary sieve. -/
theorem ordinary_prime_sum (hpsi : IntegratedPsiBound) {L : ℝ} (hL : 4600 ≤ L) (N : ℕ) :
    (∑ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
       upperFunction ((0.4786-log q/L)/0.089)/(q.totient:ℝ)) ≤
      ((∫ u in (0.089:ℝ)..(1/3:ℝ), upperFunction ((0.4786-u)/0.089)/u) +
         2*upperFunction ((0.4786-1/3)/0.089)/L^2)/(1-10^(-15:ℤ)) := by
  let S := outerPrimes N (exp (0.089*L)) (exp ((1/3)*L))
  let T := primeInterval (exp (0.089*L)) (exp ((1/3)*L))
  have hs : S ⊆ T := by
    intro p hp
    obtain ⟨_,hprime,ha,hb⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_primeInterval.mpr ⟨hprime,ha,hb⟩
  have hL0 : 0 < L := by linarith
  have hloc {p : ℕ} (hp : p ∈ T) : log p/L ∈ Set.Icc 0.089 (1/3) := by
    obtain ⟨hprime,ha,hb⟩ := mem_primeInterval.mp hp
    have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
    exact ⟨(le_div_iff₀ hL0).mpr (exp_le_exp.mp (by simpa only [exp_log hp0] using ha)),
      (div_le_iff₀ hL0).mpr (exp_lt_exp.mp (by simpa only [exp_log hp0] using hb)).le⟩
  have hweight : ContinuousOn ordinaryWeight (Set.Icc 0.089 (1/3)) :=
    upperFunction_cont.comp (by fun_prop) (fun _ hx => parameter_range hx)
  have hinc : MonotoneOn ordinaryWeight (Set.Icc 0.089 (1/3)) :=
    fun _ hx _ hy hxy => upperFunction_anti (parameter_range hy) (parameter_range hx)
      (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have hsum := UpperBranchPrimeSums.monotone_prime_sum hpsi hL (a:=0.089) (b:=1/3)
    le_rfl (by norm_num) ordinaryWeight hweight hinc (weight_nonneg ⟨le_rfl,by norm_num⟩)
  have hfrac : 0 < 1-(10:ℝ)^(-15:ℤ) := by norm_num
  change (∑ q ∈ S, ordinaryWeight (log q/L)/(q.totient:ℝ)) ≤
    ((∫ u in (0.089:ℝ)..(1/3:ℝ), ordinaryWeight u/u)+2*ordinaryWeight (1/3)/L^2)/
      (1-10^(-15:ℤ))
  apply (le_div_iff₀ hfrac).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ S, ordinaryWeight (log p/L)/(p:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hprime,hlo,_⟩ := mem_primeInterval.mp (hs hp)
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
      have hp1 : 1 < (p:ℝ) := by exact_mod_cast hprime.one_lt
      have hphi : (p.totient:ℝ) = p-1 := by
        rw [Nat.totient_prime hprime,Nat.cast_sub hprime.one_lt.le,Nat.cast_one]
      rw [hphi,div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) hp0]
      have hbig := (large_prime hL).trans hlo
      have hbig' : (1000000000000000:ℝ) ≤ p := by convert hbig using 1; norm_num
      have hp' : (1-10^(-15:ℤ))*(p:ℝ) ≤ p-1 := by norm_num; linarith only [hbig']
      nlinarith only [mul_le_mul_of_nonneg_left hp' (weight_nonneg (hloc (hs hp)))]
    _ ≤ ∑ p ∈ T, ordinaryWeight (log p/L)/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => div_nonneg (weight_nonneg (hloc hp))
        (Nat.cast_nonneg p))
    _ ≤ _ := by
      apply hsum.trans
      have hw := div_nonneg (weight_nonneg (u:=1/3) ⟨by norm_num,le_rfl⟩) (sq_nonneg L)
      rw [show 2*ordinaryWeight (1/3)/L^2 = 2*(ordinaryWeight (1/3)/L^2) by ring]
      linarith only [hw]

end ChenSections.UpperBranchOrdinary
