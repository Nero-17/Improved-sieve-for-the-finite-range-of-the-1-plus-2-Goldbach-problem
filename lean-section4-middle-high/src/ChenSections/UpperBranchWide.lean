import ChenSections.UpperBranchFinal
import ChenSections.UpperBranchFlexible
import ChenSections.UpperBranchCharacterWindow
import ChenSections.UpperErrorCharacterAP

namespace ChenSections.UpperBranchWide
open Real Finset UpperSupport UpperSupportProof UpperBranchCanonicalSwitch UpperBranchSwitchAssembly
open UpperErrorProjection UpperProduct

/-- One explicit estimate for nonprincipal characters on closed prime
prefixes. The smaller constant applies at the ordinary branch endpoint. -/
def NonprincipalPrimeBounds : Prop :=
  ∀ (x:ℝ) (d:ℕ), 0<x → 409.4≤log x → 1<d → (d:ℝ)^2≤x →
    ∀ χ : DirichletCharacter ℂ d, χ≠1 →
      ‖characterColumn (primesAtMost x) χ‖ ≤ (if 4600≤log x then 4.2 else 5)*√x*log x

theorem modulus_sq_le {N d : ℕ} {L : ℝ} (hL : 4600≤L)
    (hd : d≤⌊0.305*(√N/(L^3*√L))⌋₊) : (d:ℝ)^2 ≤ N := by
  have hL0 : 0<L := by linarith
  have h1 : 1≤√L := one_le_sqrt.mpr (by linarith)
  have h2 : 1≤L^3 := one_le_pow₀ (by linarith : 1≤L)
  have hh := (Nat.cast_le.mpr hd).trans (Nat.floor_le (by positivity))
  have h0 := div_le_self (sqrt_nonneg (N:ℝ)) (one_le_mul_of_one_le_of_one_le h2 h1)
  have hd' : (d:ℝ)≤√N := hh.trans ((mul_le_of_le_one_left (by positivity) (by norm_num : (0.305:ℝ)≤1)).trans h0)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2).trans_eq (sq_sqrt (Nat.cast_nonneg _))

/-- Both original finite sieve counts under the single nonprincipal
prime-prefix hypothesis and the integrated zeta estimate. -/
theorem section_three_bounds (hpsi : IntegratedPsiBound) (hchar : NonprincipalPrimeBounds)
    (N : ℕ) (he : Even N) (hL : 4600≤log N) :
    let z := (N:ℝ)^(0.089:ℝ)
    let y := (N:ℝ)^(1/3:ℝ)
    let scale := Manuscript.singularSeries N*N/(log N)^2
    (11.2273-9.0704-0.0402)*scale < ((ordinarySurvivors N z).card:ℝ) -
        (∑ q ∈ mediumPrimes N z y, (((ordinarySurvivors N z).filter (fun m => q∣m)).card:ℝ))/2 ∧
      ((siftedSwitchedTriples N z y).card:ℝ)/2 ≤ (2.1090+0.000007)*scale := by
  have hN : N≠0 := by rintro rfl; norm_num at hL
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlog : 0<log (N:ℝ) := by linarith
  have hz : (N:ℝ)^(0.089:ℝ)=exp (0.089*log N) := by rw [rpow_def_of_pos hn,mul_comm]
  have hy : (N:ℝ)^(1/3:ℝ)=exp (log N/3) := by rw [rpow_def_of_pos hn]; congr 1; ring
  dsimp only
  rw [hz,hy]
  constructor
  · rw [show log (N:ℝ)/3=(1/3)*log N by ring]
    apply UpperBranchFlexible.ordinary_with_error hpsi N hN he rfl hL 4.4 0.0402
      (by norm_num) (by norm_num) (by norm_num)
    intro d hd hc
    obtain ⟨hd0,hdH⟩ := mem_Icc.mp hd
    by_cases h1 : d=1
    · subst d; simp; positivity
    have h2 : d≠2 := by rintro rfl; exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
    have hd2 : (d:ℝ)^2 ≤ N := modulus_sq_le hL hdH
    have hdN : d≤N := by
      exact_mod_cast (show (d:ℝ) ≤ N by nlinarith [(show (1:ℝ)≤d by exact_mod_cast hd0),sq_nonneg ((d:ℝ)-1)])
    have hphi : 2 ≤ d.totient := by
      have hp := Nat.totient_pos.mpr hd0
      have hh : d.totient≠1 := by intro h; rcases Nat.totient_eq_one_iff.mp h with h|h <;> contradiction
      omega
    let _ : NeZero d := ⟨by omega⟩
    apply UpperErrorCharacterAP.ordinary_AP_of_closed_nonprincipal N d hc.symm hphi hdN hL
    intro χ hχ
    simpa only [ite_eq_left hL] using hchar N d hn (by linarith) (by omega) hd2 χ hχ
  · rw [show (2.1090:ℝ)=2.109 by norm_num]
    apply switched_from_row hpsi N hN he rfl hL (fun _ hx => UpperErrorPrimeCount.prime_count_above_y hpsi hL hx)
      _ (switched_row N hN rfl hL)
    apply UpperBranchBlockBudget.block_error_of_windows N hn rfl hL _
      (fun d hd => UpperBranchCanonicalSwitch.switched_support hpsi N he rfl hL d hd)
    apply UpperBranchCharacterWindow.windows_of_prefix N hL
    intro x d hx hxN hd hd2 χ hχ
    have hx0 := (exp_pos _).trans_le hx
    have hl := log_le_log (exp_pos _) hx
    rw [log_exp] at hl
    have h409 : 409.4≤log x := by linarith
    have h := hchar x d hx0 h409 hd hd2 χ hχ
    split_ifs at h with hlarge
    · exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num : (4.2:ℝ)≤5) (sqrt_nonneg _)) (by linarith))
    · exact h

end ChenSections.UpperBranchWide
