import ChenSections.UpperBranchCharacterLift
import ChenSections.UpperBranchTop

namespace ChenSections.UpperBranchSmallConductor
open Real Finset Manuscript UpperSupport UpperSupportProof UpperErrorProjection UpperProduct
open UpperBranchCharacterLift UpperBranchCanonicalSwitch UpperBranchSwitchAssembly

/-- Only the ordinary endpoint needs all conductors up to the square root.
The short rectangle branch uses the exact exponent coming from its sixth-root split. -/
def PrimitivePrimeBounds : Prop :=
  (∀ (x : ℝ) (r : ℕ) [NeZero r], 0<x → 4600≤log x → 3≤r → (r:ℝ)^2≤x →
    ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → χ≠1 →
      ‖characterColumn (primesAtMost x) χ‖ ≤ 4.1*√x*log x) ∧
  (∀ (x : ℝ) (r : ℕ) [NeZero r], 0<x → 409.4≤log x → 3≤r → log r≤0.167*log x →
    ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → χ≠1 →
      ‖characterColumn (primesAtMost x) χ‖ ≤ 5*√x*log x)

theorem small_windows (h : PrimitivePrimeBounds) (N : ℕ) {L : ℝ} (hl : 4600≤L) :
    UpperBranchBlockBudget.SmallCharacterWindows N L := by
  intro Z Y hz hZY hYN s r hs hr _ hsmall χ hχ
  let _ : NeZero r := ⟨by omega⟩
  have hZ := (exp_pos _).trans_le hz
  have hY := hZ.trans_le hZY
  have hlogZ := log_le_log (exp_pos _) hz
  rw [log_exp] at hlogZ
  have hlogY := log_le_log hZ hZY
  have hz1 : 1≤Z := (one_le_exp (by linarith : 0≤0.089*L)).trans hz
  have hp : χ.IsPrimitive := by simpa [PrimitiveCharacters.primitiveFamily] using hχ
  have hn : χ≠1 := by
    intro he
    subst χ
    change (1:DirichletCharacter ℂ r).conductor=r at hp
    rw [DirichletCharacter.conductor_one] at hp
    omega
  have hr3 := three_le_of_nonprincipal hr χ hn
  have hh := UpperBranchCharacterWindow.rectangle_character_bound N r χ hz1 hZY hYN
    (h.2 Z r hZ (by linarith) hr3 hsmall χ hp hn)
    (h.2 Y r hY (by linarith) hr3 (by linarith) χ hp hn)
  have hdrop := UpperErrorLowCharacter.drop_nonunits hs.ne' (UpperErrorRect.primeColumn N Z Y)
    (fun n hn => (mem_filter.mp hn).2.1) χ
  apply hdrop.trans
  apply add_le_add _ le_rfl
  apply hh.trans
  exact le_mul_of_one_le_left (by have := log_nonneg (hz1.trans hZY); positivity)
    (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<r))

theorem upper_proposition (hpsi : IntegratedPsiBound) (hp : PrimitivePrimeBounds) :
    UpperProposition := by
  intro N he hL
  have hN : N≠0 := by rintro rfl; norm_num at hL
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hz : (N:ℝ)^(0.089:ℝ)=exp (0.089*log N) := by rw [rpow_def_of_pos hn,mul_comm]
  have hy : (N:ℝ)^(1/3:ℝ)=exp (log N/3) := by rw [rpow_def_of_pos hn]; congr 1; ring
  have ho : (11.2273-9.0704-0.0402)*upperScale N < upperOrdinaryDifference N := by
    unfold upperOrdinaryDifference upperScale
    rw [hz,hy,show log (N:ℝ)/3=(1/3)*log N by ring]
    apply UpperBranchFlexible.ordinary_with_error hpsi N hN he rfl hL 4.4 0.0402
      (by norm_num) (by norm_num) (by norm_num)
    intro d hd hc
    obtain ⟨hd0,hdH⟩ := mem_Icc.mp hd
    by_cases h1 : d=1
    · subst d; simp; positivity
    have h2 : d≠2 := by rintro rfl; exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
    have hd2 := UpperBranchWide.modulus_sq_le hL hdH
    have hdN : d≤N := by
      exact_mod_cast (show (d:ℝ) ≤ N by nlinarith [show (1:ℝ)≤d by exact_mod_cast hd0,sq_nonneg ((d:ℝ)-1)])
    have hphi : 2≤d.totient := by
      have hh := Nat.totient_pos.mpr hd0
      have hne : d.totient≠1 := by intro hh; rcases Nat.totient_eq_one_iff.mp hh with hh|hh <;> contradiction
      omega
    let _ : NeZero d := ⟨by omega⟩
    apply UpperErrorCharacterAP.ordinary_AP_of_closed_nonprincipal N d hc.symm hphi hdN hL
    intro χ hχ
    have hh := lifted_at (E:=4.1) hn (by linarith) (by omega) hd2 χ hχ (fun r _ => hp.1 N r hn hL)
    rwa [show (4.1:ℝ)+0.1=4.2 by norm_num] at hh
  have hw : upperSwitchedHalfCharge N ≤ (2.109+0.000007)*upperScale N := by
    unfold upperSwitchedHalfCharge upperScale
    rw [hz,hy]
    apply switched_from_row hpsi N hN he rfl hL (fun _ hx => UpperErrorPrimeCount.prime_count_above_y hpsi hL hx)
      _ (switched_row N hN rfl hL)
    exact UpperBranchBlockBudget.block_error_of_small_windows N hn rfl hL _
      (fun d hd => UpperBranchCanonicalSwitch.switched_support hpsi N he rfl hL d hd) (small_windows hp N hL)
  obtain ⟨hz',hy',hcube⟩ := tail_cutoffs N hL
  have hc := tail_chen N _ _ hz' hy' hcube.ge
  change upperOrdinaryDifference N - upperSwitchedHalfCharge N -
    2*N/(N:ℝ)^(0.089:ℝ) - (N:ℝ)^(1/3:ℝ) - 1 ≤ ((countedPrimes N).card:ℝ) at hc
  have hr := upperResidual_lt N hL
  unfold upperResidual at hr
  have hs : 0≤upperScale N := div_nonneg (mul_nonneg (singularSeries_pos N).le hn.le) (sq_nonneg _)
  have hnet : 0.0059*upperScale N < (countedPrimes N).card := by linarith only [ho,hw,hc,hr,hs]
  simpa only [upperScale,div_eq_mul_inv,mul_assoc] using hnet

end ChenSections.UpperBranchSmallConductor
