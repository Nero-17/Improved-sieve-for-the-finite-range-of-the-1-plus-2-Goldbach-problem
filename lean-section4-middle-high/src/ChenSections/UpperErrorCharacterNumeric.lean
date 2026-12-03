import ChenSections.UpperErrorCharacterSum

namespace ChenSections.UpperErrorCharacterZeros

open Finset Real UpperErrorCharacterDifference
noncomputable section

private theorem sqrt_large {x : ℝ} (hx : 0<x) (hL : 200≤log x) : 1000 ≤ sqrt x := by
  have he : (1000:ℝ)≤exp 10 := by
    calc
      _ ≤ 2^10 := by norm_num
      _ ≤ (exp 1)^10 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = _ := by rw [←exp_nat_mul]; norm_num
  calc
    _ ≤ _ := he
    _ ≤ _ := (le_log_iff_exp_le (sqrt_pos.mpr hx)).mp (by rw [log_sqrt hx.le]; linarith)

private theorem normalized_zero_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ≠1) (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.re=1/2) {x Q : ℝ}
    (hx : 0<x) (hL : 200≤log x) (hQ : log (q:ℝ)≤Q) :
    let A := Q+8
    let V := log x/2+1
    ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ)*‖zeroDifference ρ x (sqrt x)‖ ≤
      sqrt x*(10.13*(2*A+A*(1+V)+(1/2)*V^2+1+2.01*(A+2+V))) := by
  let M := ⌈sqrt x⌉₊
  have hs := sqrt_large hx hL
  have hp := sqrt_pos.mpr hx
  have hm : sqrt x≤(M:ℝ) := Nat.le_ceil _
  have hm' : (M:ℝ)<sqrt x+1 := Nat.ceil_lt_add_one hp.le
  have hM : 1≤M := by exact_mod_cast (show (1:ℝ)≤M by linarith)
  have hm0 : 0<(M:ℝ) := hp.trans_le hm
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : 0<(q:ℝ) := by linarith
  have ha : log ((q:ℝ)+1)+7≤Q+8 := by
    have h := log_le_log (by positivity : 0<(q:ℝ)+1) (show (q:ℝ)+1≤2*q by linarith)
    rw [log_mul (by norm_num) hq0.ne'] at h
    linarith [log_two_lt_d9]
  have hav : 0≤log ((q:ℝ)+1)+7 := by linarith [log_nonneg (show 1≤(q:ℝ)+1 by linarith)]
  have hv : log M≤log x/2+1 := by
    have h := log_le_log hm0 (show (M:ℝ)≤2*sqrt x by linarith)
    rw [log_mul (by norm_num) hp.ne',log_sqrt hx.le] at h
    linarith [log_two_lt_d9]
  have hv0 := log_nonneg (show (1:ℝ)≤M by exact_mod_cast hM)
  have hs' : sqrt (x+sqrt x) ≤ 1.001*sqrt x := by
    have h := mul_le_mul_of_nonneg_right hs hp.le
    nlinarith only [sq_sqrt (x:=x) hx.le,sq_sqrt (x:=x+sqrt x) (by positivity),
      h,hp,sqrt_nonneg (x+sqrt x)]
  have hrat : 2*(x+sqrt x)/(sqrt x*M)≤2.01 := by
    rw [div_le_iff₀ (mul_pos hp hm0)]
    nlinarith only [mul_le_mul_of_nonneg_left hm hp.le,mul_le_mul_of_nonneg_left hs hp.le,
      sq_sqrt hx.le]
  have hr0 : 0≤2*(x+sqrt x)/(sqrt x*M) := by positivity
  have h' := finite_zero_difference_sum χ hn F hF hx hp M hM
  apply h'.trans
  let a := log ((q:ℝ)+1)+7
  let v := log (M:ℝ)
  let C := 2*a+a*(1+v)+(1/2)*v^2+1+(2*(x+sqrt x)/(sqrt x*M))*(a+2+v)
  let D := 2*(Q+8)+(Q+8)*(1+(log x/2+1))+(1/2)*(log x/2+1)^2+1+2.01*((Q+8)+2+(log x/2+1))
  have hc : 0≤C := by dsimp [C,a,v]; positivity
  have hcd : C≤D := by
    dsimp [C,D,a,v]
    gcongr
    exact hav.trans ha
  calc
    _ = ((2/0.1978)*sqrt (x+sqrt x))*C := by dsimp [C,a,v]; ring
    _ ≤ (10.13*sqrt x)*D := by
      apply mul_le_mul _ hcd hc (by positivity)
      linarith only [hs',hp]
    _ = _ := by dsimp [D]; ring

theorem finite_low_conductor_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ≠1) (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.re=1/2) {x : ℝ}
    (hx : 0<x) (hL : 400≤log x) (hq : log (q:ℝ)≤log x/2) :
    ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ)*‖zeroDifference ρ x (sqrt x)‖ ≤
      4.02*sqrt x*log x^2 := by
  apply (normalized_zero_sum χ hn F hF hx (by linarith) hq).trans
  have h : 10.13*(2*(log x/2+8)+(log x/2+8)*(1+(log x/2+1))+
      (1/2)*(log x/2+1)^2+1+2.01*((log x/2+8)+2+(log x/2+1))) ≤ 4.02*log x^2 := by
    nlinarith only [sq_nonneg (log x-400),hL]
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg x)).trans_eq (by ring)

theorem finite_general_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ≠1) (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.re=1/2) {x : ℝ}
    (hx : 0<x) (hL : 200≤log x) (hq : log (q:ℝ)≤log x) :
    ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ)*‖zeroDifference ρ x (sqrt x)‖ ≤
      6.97*sqrt x*log x^2 := by
  apply (normalized_zero_sum χ hn F hF hx hL hq).trans
  have h : 10.13*(2*(log x+8)+(log x+8)*(1+(log x/2+1))+
      (1/2)*(log x/2+1)^2+1+2.01*((log x+8)+2+(log x/2+1))) ≤ 6.97*log x^2 := by
    nlinarith only [sq_nonneg (log x-200),hL]
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg x)).trans_eq (by ring)

end
end ChenSections.UpperErrorCharacterZeros
