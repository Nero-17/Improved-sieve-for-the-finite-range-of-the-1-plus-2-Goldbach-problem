import ChenSections.UpperBranchRect
import ChenSections.UpperSupport

namespace ChenSections.UpperBranchGeometry
open Real Finset UpperBranchRect

/-- The integer level of the switched moduli is large enough for the odd
squarefree reciprocal-totient theorem, uniformly on the half-line. -/
theorem modulus_level (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L) :
    10 ≤ log (⌊√N/L^6⌋₊ : ℝ) ∧ log (⌊√N/L^6⌋₊ : ℝ) ≤ L/2 := by
  have hL0 : 0 < L := by linarith
  have hr : log L ≤ L/24 := by
    have h := log_le_sub_one_of_pos (div_pos hL0 (by norm_num : (0:ℝ)<4600))
    rw [log_div hL0.ne' (by norm_num)] at h
    have hln : log (4600:ℝ) ≤ 13*log 2 := by
      calc
        _ ≤ log ((2:ℝ)^13) := log_le_log (by norm_num) (by norm_num)
        _ = _ := by rw [log_pow]; norm_num
    linarith [log_two_lt_d9]
  have he : √N/L^6=exp (L/2-6*log L) := by
    rw [exp_sub,show 6*log L=(6:ℕ)*log L by norm_num,exp_nat_mul,exp_log hL0]
    rw [←hlog,←log_sqrt hN.le,exp_log (sqrt_pos.mpr hN)]
  have hb : exp 10+1 ≤ √N/L^6 := by
    rw [he]
    calc
      _ ≤ exp (20:ℝ) := by
        rw [show (20:ℝ)=(2:ℕ)*10 by norm_num,exp_nat_mul]
        nlinarith [add_one_le_exp (10:ℝ),sq_nonneg (exp 10-1)]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hl : exp 10 ≤ (⌊√N/L^6⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (√(N:ℝ)/L^6)]
  have hpos := (exp_pos 10).trans_le hl
  have h1 := log_le_log (exp_pos 10) hl
  rw [log_exp] at h1
  refine ⟨h1,?_⟩
  have h6 : 1 ≤ L^6 := one_le_pow₀ (by linarith : 1 ≤ L)
  have hi := log_le_log hpos ((Nat.floor_le (by positivity : 0≤√(N:ℝ)/L^6)).trans
    (div_le_self (sqrt_nonneg _) h6))
  rwa [log_sqrt hN.le,hlog] at hi

/-- Uniform facts for an occupied half-open block [Z,Y), with X=N/Z.
In particular Y^(1/3)≤Z is the conductor condition at its lower endpoint. -/
theorem occupied_geometry (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    let Z := blockStart (exp (0.089*L)) i
    let Y := blockEnd (exp (0.089*L)) (exp (L/3)) i
    let X := (N:ℝ)/Z
    exp (0.089*L) ≤ Z ∧ Z < Y ∧ Y ≤ exp (L/3) ∧ Y ≤ X ∧
      0.089*L ≤ log Y ∧ log Y ≤ L ∧ exp (log Y/3) ≤ Z ∧ X*Y ≤ 1.0001*N := by
  intro Z Y X
  have hL0 : 0 < L := by linarith
  have he := exp_pos (0.089*L)
  have hz : exp (0.089*L) ≤ Z := le_mul_of_one_le_right he.le (one_le_exp (by positivity))
  have hZ := he.trans_le hz
  obtain ⟨q,hq,hindex⟩ := mem_image.mp hi
  obtain ⟨_,_,hqz,hqy⟩ := mem_filter.mp hq
  have hcontains := block_contains he hqz hqy
  rw [hindex] at hcontains
  have hZY : Z < Y := hcontains.1.trans_lt hcontains.2
  have hY := hZ.trans hZY
  have hy : Y ≤ exp (L/3) := min_le_right _ _
  have hXY : Y ≤ X := by
    apply (le_div_iff₀ hZ).mpr
    calc
      _ ≤ exp (L/3)*exp (L/3) := mul_le_mul hy (hZY.le.trans hy) hZ.le (exp_pos _).le
      _ = exp (L/3+L/3) := (exp_add ..).symm
      _ ≤ N := by rw [←exp_log hN,hlog]; apply exp_le_exp.mpr; linarith
  have hlo := log_le_log he hz
  have hlo' := log_le_log he (hz.trans hZY.le)
  have hhi := log_le_log hY hy
  rw [log_exp] at hlo hlo' hhi
  have hratio := log_le_log hY (min_le_left (1.0001*Z) (exp (L/3)))
  rw [log_mul (by norm_num) hZ.ne'] at hratio
  have hlog' : log 1.0001 ≤ 0.0001 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.0001)]
  have hlevel : exp (log Y/3) ≤ Z := by
    rw [←exp_log hZ]; apply exp_le_exp.mpr; linarith only [hratio,hlog',hlo,hL]
  exact ⟨hz,hZY,hy,hXY,hlo',by linarith,hlevel,block_area hN.le he i⟩

end ChenSections.UpperBranchGeometry
