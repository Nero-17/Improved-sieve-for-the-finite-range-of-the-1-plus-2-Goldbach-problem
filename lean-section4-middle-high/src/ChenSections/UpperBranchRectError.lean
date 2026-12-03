import ChenSections.UpperBranchRect
import ChenSections.UpperDecay
import ChenSections.UpperErrors

namespace ChenSections.UpperBranchRectError
open Real Finset UpperBranchRect

/-- The small conductors in a geometric rectangle. Here exp(t/6) is
the dyadic starting conductor and exp t is the upper prime endpoint. -/
theorem low_conductor_budget {X t H L : ℝ} (hX : 0 ≤ X) (hL : 4600 ≤ L)
    (ht : 0.089*L ≤ t) (ht' : 3*t ≤ L) (hH : 0 ≤ log H) (hH' : log H ≤ L/2) :
    1.1*X*log H*((2+10*exp (t/2)*t)*(exp (t/6))^2+
       2*log H*exp (t/6)) ≤ 6*(X*exp t)*L^2*exp (-0.089*L/6) := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hl : 2*log H ≤ L := by linarith
  have h1 : exp (t/6)^2 ≤ exp t*exp (-0.089*L/6) := by
    rw [←exp_nat_mul,←exp_add]; apply exp_le_exp.mpr; norm_num; linarith
  have h2 : exp (t/2)*exp (t/6)^2 ≤ exp t*exp (-0.089*L/6) := by
    rw [←exp_nat_mul,←exp_add,←exp_add]; apply exp_le_exp.mpr; norm_num; linarith
  have h3 : exp (t/6) ≤ exp t*exp (-0.089*L/6) := by
    rw [←exp_add]; apply exp_le_exp.mpr; linarith
  have hbr : (2+10*exp (t/2)*t)*exp (t/6)^2+2*log H*exp (t/6) ≤
      (2+(10/3)*L+L)*(exp t*exp (-0.089*L/6)) := by
    calc
      _ = 2*(exp (t/6)^2)+(10*t)*(exp (t/2)*exp (t/6)^2)+(2*log H)*exp (t/6) := by ring
      _ ≤ 2*(exp t*exp (-0.089*L/6))+((10/3)*L)*(exp t*exp (-0.089*L/6))+
        L*(exp t*exp (-0.089*L/6)) := add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul (by linarith) h2 (by positivity) (by positivity)))
          (mul_le_mul hl h3 (exp_pos _).le hL0.le)
      _ = _ := by ring
  have hnum : 1.1*log H*(2+(10/3)*L+L) ≤ 6*L^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hH' (show 0≤2+(10/3)*L+L by positivity),
      mul_nonneg hL0.le (show 0≤L-1 by linarith)]
  calc
    _ ≤ 1.1*X*log H*((2+(10/3)*L+L)*(exp t*exp (-0.089*L/6))) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (1.1*log H*(2+(10/3)*L+L))*(X*exp t*exp (-0.089*L/6)) := by ring
    _ ≤ (6*L^2)*(X*exp t*exp (-0.089*L/6)) := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by ring

/-- The two lower-order terms in the large-conductor dyadic sum,
after summation of the odd squarefree cofactors. -/
theorem high_conductor_budget {X t H L : ℝ} (hL : 4600 ≤ L)
    (ht : 0.089*L ≤ t) (hX : exp t ≤ X) (hH : 0 ≤ log H) (hH' : log H ≤ L/2) :
    (2*√12*(√X+√(exp t))*√(X*exp t))*(1.1*(log H)^2) +
      2.2*(X*exp t)*log H/exp (t/6) ≤ 18*(X*exp t)*L^2*exp (-0.089*L/6) := by
  have hX0 : 0 < X := (exp_pos _).trans_le hX
  have hL0 : 0 < L := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hW : 0 ≤ X*exp t := by positivity
  have hsy : √(exp t) = exp (t/2) := by
    rw [←sqrt_sq (exp_pos (t/2)).le,←exp_nat_mul]; congr 2; ring
  have hs := sqrt_le_sqrt hX
  have he : exp (-(t/2)) ≤ exp (-0.089*L/6) := exp_le_exp.mpr (by linarith)
  have hxy : (√X+√(exp t))*√(X*exp t) ≤ 2*(X*exp t)*exp (-0.089*L/6) := by
    calc
      _ ≤ (2*√X)*√(X*exp t) := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
      _ = 2*X*exp (t/2) := by
        rw [sqrt_mul hX0.le,hsy,show 2*√X*(√X*exp (t/2))=2*(√X)^2*exp (t/2) by ring,sq_sqrt hX0.le]
      _ = 2*(X*exp t)*exp (-(t/2)) := by
        rw [show 2*(X*exp t)*exp (-(t/2))=2*X*(exp t*exp (-(t/2))) by ring,←exp_add]
        congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hs12 : √(12:ℝ) ≤ 4 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤12)]
  have hH2 : (log H)^2 ≤ (L/2)^2 := by gcongr
  have h1 : 2*√12*(√X+√(exp t))*√(X*exp t)*(1.1*(log H)^2) ≤
      (2*4*(2*(X*exp t)*exp (-0.089*L/6)))*(1.1*(L/2)^2) := by
    rw [show 2*√12*(√X+√(exp t))*√(X*exp t)=
      (2*√12)*((√X+√(exp t))*√(X*exp t)) by ring]
    exact mul_le_mul (mul_le_mul (by linarith) hxy (by positivity) (by norm_num))
      (mul_le_mul_of_nonneg_left hH2 (by norm_num)) (by positivity) (by positivity)
  have hR : 1/exp (t/6) ≤ exp (-0.089*L/6) := by
    rw [one_div,←exp_neg]; exact exp_le_exp.mpr (by linarith)
  have h2 : 2.2*(X*exp t)*log H/exp (t/6) ≤ 2.2*(X*exp t)*(L/2)*exp (-0.089*L/6) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hH' (by positivity)) hR (by positivity) (by positivity)
  apply (add_le_add h1 h2).trans
  have hn : 2*4*2*(1.1*(L/2)^2)+2.2*(L/2) ≤ 18*L^2 := by
    nlinarith only [mul_nonneg hL0.le (show 0≤L-1 by linarith)]
  convert mul_le_mul_of_nonneg_right hn (mul_nonneg hW (exp_pos (-0.089*L/6)).le) using 1 <;> ring

/-- Normalization over all occupied rectangles, including their half
weight in Chen's inequality. -/
theorem total_remainder {N : ℕ} {L U : ℝ} (hN : 0 < (N:ℝ)) (hL : 4600 ≤ L) (hU : 0.74 ≤ U)
    (err : ℕ → ℝ) (hb : ∀ i ∈ occupied N (exp (0.089*L)) (exp (L/3)),
      err i ≤ 72*(√N/L^6)*√(1.0001*N) + 26*(1.0001*N)*L^2*exp (-0.089*L/6)) :
    (∑ i ∈ occupied N (exp (0.089*L)) (exp (L/3)), err i)/2 <
      0.000007*(U*N/L^2) := by
  let C := 72*(√N/L^6)*√(1.0001*N) + 26*(1.0001*N)*L^2*exp (-0.089*L/6)
  have hL0 : 0 < L := by linarith
  have hU0 : 0 < U := by linarith
  have hlog : 0 < log 1.0001 := log_pos (by norm_num)
  have hsum := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hsum
  have hcard := occupied_card N L hL
  have hscale : 0 < 0.74*N/L^2 := by positivity
  have hcost := mul_lt_mul_of_pos_right (UpperDecay.switched_remainder L hL) hscale
  have hid : (L/log 1.0001*C)/2 =
      (36*√1.0001/(0.74*log 1.0001*L^3)+13*1.0001*L^5/(0.74*log 1.0001)*exp (-0.089*L/6))*
        (0.74*N/L^2) := by
    unfold C; rw [sqrt_mul (by norm_num : (0:ℝ)≤1.0001)]
    field_simp; ring_nf; rw [sq_sqrt hN.le]; ring
  calc
    _ ≤ (L/log 1.0001*C)/2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact hsum.trans (mul_le_mul_of_nonneg_right hcard (show 0≤C by unfold C; positivity))
    _ = _ := hid
    _ < 0.000007*(0.74*N/L^2) := hcost
    _ ≤ _ := by gcongr

end ChenSections.UpperBranchRectError
