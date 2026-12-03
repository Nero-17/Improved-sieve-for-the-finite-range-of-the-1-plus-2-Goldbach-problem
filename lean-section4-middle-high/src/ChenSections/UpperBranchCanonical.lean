import ChenSections.UpperBranchAssembly
import ChenSections.UpperSupportProofRows
import ChenSections.UpperMassProofRow
import ChenSections.UpperSupportProofModuli

namespace ChenSections.UpperBranchCanonical
open Real Finset UpperSupportProof UpperBranchAssembly UpperBranchProof UpperBranchWeights UpperMassProof
open scoped Classical

theorem sieve_eq_eligible {N : ℕ} {x : ℝ} (hx : x ≤ N) : sievePrimes N x=eligiblePrimes N x := by
  ext p
  rw [mem_eligible]
  simp only [sievePrimes,mem_filter,mem_range]
  exact ⟨fun ⟨_,hp,hx,hd⟩ => ⟨⟨hp,hx⟩,hd⟩,
    fun ⟨⟨hp,hpx⟩,hd⟩ => ⟨by exact_mod_cast hpx.trans_le hx,hp,hpx,hd⟩⟩

private theorem level_denominator {L : ℝ} (hL : 0 < L) : L^(7/2:ℝ)=L^3*√L := by
  rw [sqrt_eq_rpow,show (7/2:ℝ)=(3:ℕ)+(1/2:ℝ) by norm_num,rpow_add hL,rpow_natCast]

theorem ordinary_rows_tight (hpsi : IntegratedPsiBound) (N : ℕ) (hN : N ≠ 0) (he : Even N)
    {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L) :
    OrdinaryRows N ⌊0.305*(√N/(L^3*√L))⌋₊ L (canRow N (exp (0.089*L)) (0.4786/0.089) false)
      (fun q => canRow N (exp (0.089*L)) ((0.4786-log q/L)/0.089) true) := by
  let z := exp (0.089*L)
  let y := exp ((1/3)*L)
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hL0 : 0 < L := by linarith
  have hz : 1 < z := one_lt_exp_iff.mpr (by positivity)
  have hlogz : log z=0.089*L := log_exp _
  have h409 : 409.4 ≤ log z := by rw [hlogz]; linarith
  have hzN : z ≤ N := by
    rw [←exp_log hN0,hlog]; exact exp_le_exp.mpr (by linarith)
  have hsup {d : ℕ} (hd : log d ≤ (0.4786*L+25)/0.9879+15.4) :
      d ≤ ⌊0.305*(√N/(L^3*√L))⌋₊ := by
    have ht := hd.trans_lt (UpperSupport.support_halfline L hL).1
    by_cases hd0 : d=0
    · simp [hd0]
    have hdpos : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have h305 : -(1.2:ℝ) ≤ log 0.305 := by
      have hlog' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200/183)
      have h := log_mul (by norm_num : (3:ℝ)≠0) (by norm_num : (200/183:ℝ)≠0)
      rw [show (3:ℝ)*(200/183)=(0.305:ℝ)⁻¹ by norm_num,log_inv] at h
      linarith [log_three_lt_d9]
    apply Nat.le_floor
    apply (log_le_log_iff hdpos (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity : (√(N:ℝ)/(L^3*√L)) ≠ 0),
      ←level_denominator hL0,log_div (sqrt_pos.mpr hN0).ne' (rpow_pos_of_pos hL0 _).ne',
      log_sqrt hN0.le,log_rpow hL0,hlog]
    linarith
  have hQ {q : ℕ} (hq : q ∈ outerPrimes N z y) :
      q.Prime ∧ ¬q∣N ∧ z ≤ q ∧ 1 ≤ (0.4786-log q/L)/0.089 := by
    obtain ⟨hq,hnd⟩ := mem_filter.mp hq
    obtain ⟨_,hpr,hz',hy⟩ := mem_filter.mp hq
    have hp0 : (0:ℝ) < q := by exact_mod_cast hpr.pos
    have hu := log_lt_log hp0 hy
    change log (q:ℝ) < log (exp ((1/3)*L)) at hu
    rw [log_exp] at hu
    have h₁ := (div_lt_iff₀ hL0).mpr hu
    exact ⟨hpr,hnd,hz',(le_div_iff₀ (by norm_num)).mpr (by linarith)⟩
  have hsame := sieve_eq_eligible hzN
  have hind (n : ℕ) : (if survives (sievePrimes N z) n then (1:ℝ) else 0) =
      (if ∀ p ∈ eligiblePrimes N z, ¬p∣n then (1:ℝ) else 0) := by
    by_cases h : survives (sievePrimes N z) n
    · have h' : ∀ p ∈ eligiblePrimes N z, ¬p∣n := by simpa only [survives,←hsame] using h
      rw [ite_eq_left h,ite_eq_left h']
    · have h' : ¬∀ p ∈ eligiblePrimes N z, ¬p∣n := by simpa only [survives,←hsame] using h
      rw [ite_eq_right h,ite_eq_right h']
  refine ⟨canRow_bounded N z _ false,fun _ _ => canRow_bounded N z _ true,?_,?_,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hpos,hcop,_⟩ := canRow_arithmetic N z _ false d hd
    have hs := canRow_support (tail_prod hpsi) N z (0.4786/0.089) false he h409 hz (by norm_num) d hd
    rw [hlogz,show (0.4786/0.089)*(0.089*L)=0.4786*L by ring] at hs
    exact ⟨mem_Icc.mpr ⟨hpos,hsup hs⟩,hcop⟩
  · intro q hq d hd
    obtain ⟨hpr,hnd,hzq,hpar⟩ := hQ hq
    obtain ⟨hd0,hcop,hsmall⟩ := canRow_arithmetic N z _ true d hd
    have hqd : q.Coprime d := hpr.coprime_iff_not_dvd.mpr
      (fun h => (not_lt_of_ge hzq) (hsmall q hpr h))
    have hs := canRow_support (tail_prod hpsi) N z _ true he h409 hz hpar d hd
    rw [hlogz,show ((0.4786-log q/L)/0.089)*(0.089*L)=0.4786*L-log q by field_simp] at hs
    have hs' := UpperSupport.distinguished_prime_support _ _ _
      (log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ)≤q)) hs
    rw [←log_mul (by exact_mod_cast hpr.ne_zero) (by exact_mod_cast hd0.ne'),←Nat.cast_mul] at hs'
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hpr.pos hd0,hsup hs'⟩,
      Nat.Coprime.mul_left (hpr.coprime_iff_not_dvd.mpr hnd) hcop,hqd,hsmall⟩
  · intro p hp
    exact (canRow_pointwise N z (0.4786/0.089) (N-p)).1.trans_eq (hind _).symm
  · intro q hq p hp
    exact (hind _).trans_le (canRow_pointwise N z ((0.4786-log q/L)/0.089) (N-p)).2
  · exact actualMeanRow_lower_mass N z _ (by norm_num)
  · intro q hq
    exact actualMeanRow_upper_mass N z _ (hQ hq).2.2.2

theorem ordinary_rows (hpsi : IntegratedPsiBound) (N : ℕ) (hN : N ≠ 0) (he : Even N)
    {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L) :
    OrdinaryRows N ⌊√N/(L^3*√L)⌋₊ L (canRow N (exp (0.089*L)) (0.4786/0.089) false)
      (fun q => canRow N (exp (0.089*L)) ((0.4786-log q/L)/0.089) true) := by
  have h := ordinary_rows_tight hpsi N hN he hlog hL
  have hL0 : 0 < L := by linarith
  have hH := Nat.floor_mono (show 0.305*(√(N:ℝ)/(L^3*√L)) ≤ √N/(L^3*√L) from
    mul_le_of_le_one_left (by positivity) (by norm_num))
  exact ⟨h.bounded,h.outer_bounded,fun d hd =>
    ⟨Finset.Icc_subset_Icc le_rfl hH (h.support d hd).1,(h.support d hd).2⟩,
    fun q hq d hd => ⟨Finset.Icc_subset_Icc le_rfl hH (h.outer_support q hq d hd).1,
      (h.outer_support q hq d hd).2⟩,h.lower,h.upper,h.lower_mass,h.upper_mass⟩

/-- The actual ordinary charge, with no sieve-row hypotheses. -/
theorem ordinary_estimate (hpsi : IntegratedPsiBound)
    (N : ℕ) (hN : N ≠ 0) (he : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (hA : (N:ℝ)/L ≤ (UpperErrorProof.ordinaryPrimes N).card ∧
      ((UpperErrorProof.ordinaryPrimes N).card:ℝ) ≤ (1+2/L)*N/L)
    (hap : ∀ d ∈ Finset.Icc 1 ⌊√N/(L^3*√L)⌋₊, d.Coprime N →
      |((UpperErrorProof.progressionPrimes N d).card:ℝ)-
       ((UpperErrorProof.ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ 0.195*√N*L) :
    (11.2273-9.0704-0.00583)*(Manuscript.singularSeries N*N/L^2) <
      ((UpperSupport.ordinarySurvivors N (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ UpperSupport.mediumPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
        (((UpperSupport.ordinarySurvivors N (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hL0 : 0 < L := by linarith
  exact ordinary_from_rows hpsi N _ hN he hlog hL (Nat.floor_le (by positivity))
    hA hap _ _ (ordinary_rows hpsi N hN he hlog hL)

end ChenSections.UpperBranchCanonical
