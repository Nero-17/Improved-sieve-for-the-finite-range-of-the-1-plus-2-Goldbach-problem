import ChenSections.Section4SpectralPrime
import ChenSections.LowerRowProofEulerCoarse

namespace ChenSections.Section4Spectrum.Window
open Finset MeasureTheory Set Real
open ArithmeticFunction hiding log
noncomputable section

theorem higher_term (W : Window) (i j : ℕ) :
    W.powerCharge ((i+2)^(j+3)) ≤ (1/3)*((i+2:ℕ):ℝ)^(-(3/2):ℝ)*(3/4:ℝ)^j := by
  let p := i+2
  have hp : (2:ℝ) ≤ p := by dsimp [p]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hpos : 0<(p:ℝ) := by linarith
  have hlog : 0<log (p:ℝ) := log_pos (by linarith)
  have hk : 0<((j+3:ℕ):ℝ) := by positivity
  have hs := sqrt_pos.mpr hpos
  have he : (sqrt (p:ℝ))⁻¹ ≤ 3/4 := by
    rw [inv_le_comm₀ hs (by norm_num)]
    norm_num
    nlinarith [sq_sqrt hpos.le]
  have hpower : (sqrt (p:ℝ))⁻¹^3 = (p:ℝ)^(-(3/2):ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_neg hpos.le,←Real.rpow_mul_natCast hpos.le]
    norm_num
  change W.powerCharge (p^(j+3)) ≤ _
  unfold powerCharge
  split_ifs
  · positivity
  have hroot : sqrt ((p:ℝ)^(j+3)) = (sqrt (p:ℝ))^(j+3) := by
    simp only [sqrt_eq_rpow,←Real.rpow_natCast_mul hpos.le,←Real.rpow_mul_natCast hpos.le]
    rw [mul_comm]
  rw [vonMangoldt_apply_pow (by omega : j+3 ≠ 0),Nat.cast_pow,Real.log_pow,hroot]
  have hr : vonMangoldt p / (((j+3:ℕ):ℝ)*log p) ≤ 1/3 := by
    apply (div_le_iff₀ (mul_pos hk hlog)).mpr
    nlinarith only [vonMangoldt_le_log (n:=p),
      mul_nonneg (show 0≤((j+3:ℕ):ℝ)-3 by norm_num) hlog.le]
  have hW : W.ramp (((j+3:ℕ):ℝ)*log p) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hmag : vonMangoldt p / (((j+3:ℕ):ℝ)*log p) *
      W.ramp (((j+3:ℕ):ℝ)*log p) ≤ 1/3 :=
    (mul_le_of_le_one_right (div_nonneg vonMangoldt_nonneg (mul_nonneg hk.le hlog.le)) hW).trans hr
  rw [div_eq_mul_inv,←inv_pow,pow_add,pow_three] 
  have hgeom := pow_le_pow_left₀ (inv_nonneg.mpr hs.le) he j
  calc
    _ ≤ (1/3)*((sqrt (p:ℝ))⁻¹^j*(sqrt (p:ℝ))⁻¹^3) := by
      convert mul_le_mul_of_nonneg_right hmag (show 0≤(sqrt (p:ℝ))⁻¹^j*(sqrt (p:ℝ))⁻¹^3 by positivity)
        using 1 <;> ring
    _ ≤ (1/3)*((3/4:ℝ)^j*(sqrt (p:ℝ))⁻¹^3) := by gcongr
    _ = _ := by rw [hpower]; dsimp [p]; ring

theorem high_power_sum (W : Window) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, W.powerCharge ((i+2)^(j+3))) ≤ 8/3 := by
  have hanti : AntitoneOn (fun x : ℝ => x^(-(3/2) : ℝ)) (Ici (1:ℝ)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by norm_num)
  have hi := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
    (fun t ht => Real.rpow_nonneg (by linarith [show (1:ℝ)<t by simpa using ht]) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at hi
  have ht : (∑' i : ℕ, ((i+2:ℕ):ℝ)^(-(3/2):ℝ)) ≤ 2 := by
    norm_num at hi
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,one_add_one_eq_two] using hi
  have hs := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ)< -1))
  have hpartial := (hs.sum_le_tsum (range N) (fun i _ => by positivity)).trans ht
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  have hgeom := (hg.summable.sum_le_tsum (range N) (fun k _ => by positivity)).trans_eq hg.tsum_eq
  norm_num at hgeom
  calc
    _ ≤ ∑ i ∈ range N, (1/3)*((i+2:ℕ):ℝ)^(-(3/2):ℝ)*4 := by
      apply sum_le_sum
      intro i _
      have h := sum_le_sum (fun j (_ : j∈range N) => W.higher_term i j)
      rw [←mul_sum] at h
      exact h.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ ≤ _ := by
      simp_rw [show ∀ x : ℝ, (1/3)*x*4 = (4/3)*x by intro x; ring]
      rw [←mul_sum]
      linarith only [hpartial]

end
end ChenSections.Section4Spectrum.Window
