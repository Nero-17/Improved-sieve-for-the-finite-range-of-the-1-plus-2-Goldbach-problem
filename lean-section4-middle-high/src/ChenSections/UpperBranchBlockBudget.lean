import ChenSections.UpperBranchConductor
import ChenSections.UpperBranchLowConductor
import ChenSections.UpperBranchGeometry
import ChenSections.UpperBranchSwitchAssembly
import ChenSections.SharedWindowsTailNat
import ChenSections.UpperBranchCharacterWindow

namespace ChenSections.UpperBranchBlockBudget
open Real Finset TailConductor UpperBranchRect UpperBranchSwitchAssembly UpperErrorRect
open UpperBranchLowConductor

def SmallCharacterWindows (N : ℕ) (L : ℝ) : Prop :=
  ∀ Z Y : ℝ, exp (0.089*L) ≤ Z → Z ≤ Y → Y ≤ N →
    ∀ s r : ℕ, 0 < s → 1 < r → (r:ℝ)^2 ≤ Z → log r ≤ 0.167*log Z →
    ∀ χ ∈ PrimitiveCharacters.primitiveFamily r,
      ‖UpperErrorProjection.characterColumn
        ((primeColumn N Z Y).filter (fun q => q.Coprime s)) χ‖ ≤
        r.totient*(2+10*√Y*log Y) + s.primeFactors.card

/-- Summing the primitive and principal discrepancies of one occupied
rectangle against every actual odd squarefree modulus in the support. -/
theorem block_error_of_small_windows (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d ∧ d.Coprime N)
    (hwin : SmallCharacterWindows N L)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    blockError N L D i ≤ 72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6) := by
  let z := exp (0.089*L)
  let y := exp (L/3)
  let Z := blockStart z i
  let Y := blockEnd z y i
  let X := (N:ℝ)/Z
  let W := X*Y
  let H := ⌊√N/L^6⌋₊
  let R := exp (log Y/6)
  let value := fun s r => primitiveColumnCost (primeColumn N Z Y) (semiprimeColumn N Z y)
        (fun n => (n:ℤ)) (fun n => (n:ℤ)) (fun _ => 1) (fun _ => 1) s r
  have hL0 : 0 < L := by linarith
  have hz : 1 ≤ z := one_le_exp (by positivity)
  obtain ⟨hzZ,hZY,hYy,hYX,ht,ht',hRZ,hW⟩ := UpperBranchGeometry.occupied_geometry N hN hlog hL i hi
  change z ≤ Z at hzZ
  change Z < Y at hZY
  change Y ≤ y at hYy
  change Y ≤ X at hYX
  change 0.089*L ≤ log Y at ht
  change log Y ≤ L at ht'
  change exp (log Y/3) ≤ Z at hRZ
  change W ≤ 1.0001*N at hW
  have hYpos : 0 < Y := (zero_lt_one.trans_le (hz.trans hzZ)).trans hZY
  have hXpos := hYpos.trans_le hYX
  have hWpos : 0 < W := mul_pos hXpos hYpos
  have hHN := UpperBranchGeometry.modulus_level N hN hlog hL
  change 10 ≤ log H ∧ log H ≤ L/2 at hHN
  have hHnn : 0 ≤ log H := by linarith [hHN.1]
  have hR1 : 1 ≤ R := one_le_exp (by linarith)
  have hYN : Y ≤ N := hYy.trans (by rw [←exp_log hN,hlog]; exact exp_le_exp.mpr (by linarith))
  have hrZ (r : ℕ) (hrR : (r:ℝ)<R) : (r:ℝ)^2 ≤ Z := by
    have hr' : (r:ℝ)^2 ≤ exp (log Y/3) := by
      have h : (r:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrR.le _
      apply h.trans_eq
      rw [show R^2=exp ((2:ℕ)*(log Y/6)) by rw [exp_nat_mul]]
      congr 1; push_cast; ring
    exact hr'.trans hRZ
  have hlogY := log_nonneg (hz.trans (hzZ.trans hZY.le))
  have hZpos : 0 < Z := zero_lt_one.trans_le (hz.trans hzZ)
  have hratio := log_le_log hYpos (show Y ≤ 1.0001*Z from min_le_left _ _)
  rw [log_mul (by norm_num) hZpos.ne'] at hratio
  have hZlog := log_le_log (exp_pos _) hzZ
  change log (exp (0.089*L)) ≤ log Z at hZlog
  rw [log_exp] at hZlog
  have hsmall (r : ℕ) (hr : 1 < r) (hrR : (r:ℝ) < R) : log r ≤ 0.167*log Z := by
    have hrlog := log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hr : 0 < (r:ℝ)) hrR.le
    change log r ≤ log (exp (log Y/6)) at hrlog
    rw [log_exp] at hrlog
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)]
  have hl := low_conductor_total_of_columns N H (y:=y) (2+10*√Y*log Y) (hz.trans hzZ)
    (zero_le_one.trans hR1) hHN.1 (by positivity) (fun s r hs hr hrR χ hc =>
      hwin Z Y hzZ hZY.le hYN s r hs hr (hrZ r hrR) (hsmall r hr hrR) χ hc)
  have hsqrt : exp (log Y/2)=√Y := by rw [←log_sqrt hYpos.le,exp_log (sqrt_pos.mpr hYpos)]
  have hthird := log_le_log hYpos hYy
  change log Y ≤ log (exp (L/3)) at hthird
  rw [log_exp] at hthird
  have hln := UpperBranchRectError.low_conductor_budget (X:=X) hXpos.le hL ht (by linarith) hHnn hHN.2
  rw [exp_log hYpos,hsqrt] at hln
  have hlow : (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R),
      value s r) ≤ 6*W*L^2*exp (-0.089*L/6) := hl.trans hln
  have hYY : (1:ℝ) ≤ Y := hz.trans (hzZ.trans hZY.le)
  have hXX : (1:ℝ) ≤ X := hYY.trans hYX
  have hh := total_large_conductor_nat (show 1 ≤ ⌊Y⌋₊ from Nat.le_floor (by simpa using hYY))
    (show 1 ≤ ⌊X⌋₊ from Nat.le_floor (by simpa using hXX)) (Nat.floor_le hYpos.le) (Nat.floor_le hXpos.le)
    hR1 hHN.1 (primeColumn N Z Y) (semiprimeColumn N Z y) (column_supports N Z Y y).1 (column_supports N Z Y y).2
  rw [mul_comm Y X,add_comm (√Y) (√X)] at hh
  have hhigh' := UpperBranchRectError.high_conductor_budget (X:=X) hL ht
    (show exp (log Y) ≤ X by rw [exp_log hYpos]; exact hYX) hHnn hHN.2
  rw [exp_log hYpos] at hhigh'
  have hhigh : (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => R≤(r:ℝ)),
      value s r) ≤ 72*H*√W+18*W*L^2*exp (-0.089*L/6) := by
    apply hh.trans
    dsimp only [W,R]
    linarith only [hhigh']
  have hsplit : (∑ s ∈ cofactors H, ∑ r ∈ conductors H s, value s r) =
      (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => R≤(r:ℝ)),value s r) +
      (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R),value s r) := by
    rw [←sum_add_distrib]; apply sum_congr rfl
    intro s hs
    simpa only [not_le] using (sum_filter_add_sum_filter_not (conductors H s) (fun r:ℕ => R≤(r:ℝ)) (value s)).symm
  have hraw := UpperBranchConductor.rect_to_primitive N H D Z Y y z L (exp_pos _) hzZ
    (hzZ.trans (hZY.le.trans hYy)) hYpos.le hHN.1 hHN.2 (fun d hd =>
      ⟨(mem_Icc.mp (hD d hd).1).1,(hD d hd).2.1,(hD d hd).2.2.1,(mem_Icc.mp (hD d hd).1).2,(hD d hd).2.2.2⟩)
  change blockError N L D i ≤ (∑ s ∈ cofactors H, ∑ r ∈ conductors H s,value s r)+2*W*L^2/z at hraw
  rw [hsplit] at hraw
  have hz' : 1/z ≤ exp (-0.089*L/6) := by
    rw [one_div,←exp_neg]; exact exp_le_exp.mpr (by linarith)
  have hdel : 2*W*L^2/z ≤ 2*W*L^2*exp (-0.089*L/6) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hz' (by positivity)
  have hnum : blockError N L D i ≤ 72*H*√W + 26*W*L^2*exp (-0.089*L/6) := by
    linarith only [hraw,hlow,hhigh,hdel]
  apply hnum.trans; apply add_le_add
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
      (sqrt_le_sqrt hW) (sqrt_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW (by norm_num)) (sq_nonneg L)) (exp_pos _).le

theorem block_error_of_windows (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d ∧ d.Coprime N)
    (hwin : UpperBranchCharacterWindow.CharacterWindows N L)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    blockError N L D i ≤ 72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6) :=
  block_error_of_small_windows N hN hlog hL D hD
    (fun Z Y hz hZY hYN s r hs hr hrZ _ => hwin Z Y hz hZY hYN s r hs hr hrZ) i hi

theorem block_error (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d ∧ d.Coprime N)
    (hap : ∀ (x:ℝ) (r:ℕ), exp (0.089*L) ≤ x → x ≤ N → 1<r → (r:ℝ)^2 ≤ x → PrimeAPEndpoint x r)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    blockError N L D i ≤ 72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6) := by
  apply block_error_of_windows N hN hlog hL D hD _ i hi
  intro Z Y hz hZY hYN s r hs hr hrZ χ hc
  let _ : NeZero r := ⟨by omega⟩
  have hZ : 1 ≤ Z := (one_le_exp (by linarith : 0≤0.089*L)).trans hz
  obtain ⟨_,hz0⟩ := hap Z r hz (hZY.trans hYN) hr hrZ
  obtain ⟨_,hy0⟩ := hap Y r (hz.trans hZY) hYN hr (hrZ.trans hZY)
  have hprim : χ.IsPrimitive := by simpa [PrimitiveCharacters.primitiveFamily] using hc
  have hne : χ≠1 := by intro h; subst χ; change (1:DirichletCharacter ℂ r).conductor=r at hprim; rw [DirichletCharacter.conductor_one] at hprim; omega
  have h := UpperErrorLowCharacter.low_conductor_column N r s hs.ne' χ hne hZ hZY hYN hz0 hy0
  have hlogY := log_nonneg (hZ.trans hZY)
  apply h.trans
  gcongr; norm_num

end ChenSections.UpperBranchBlockBudget
