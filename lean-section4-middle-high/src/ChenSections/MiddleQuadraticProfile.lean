import ChenMiddle.Ordinary
import SectionFourPrincipalMoments

namespace ChenMiddle.Conversion
open Ordinary Real ChenSections.SectionFourPrincipal
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section

/-- The window used on the full, extended product set. -/
def quadraticProfile (b : ℝ) (J : ℕ) (x : ℝ) := if 0≤x ∧ x≤1 then quadraticWeight b J x else 0

theorem quadraticProfile_nonneg {b : ℝ} (J : ℕ) (hb : 0<b) (hJ : harmonicPartial J≤b) (x : ℝ) :
    0≤quadraticProfile b J x := by
  unfold quadraticProfile; split
  next h =>
    exact (mul_nonneg (sub_nonneg.mpr ((div_le_one hb).mpr hJ)) (mul_nonneg h.1 (sub_nonneg.mpr h.2))).trans
      (quadraticWeight_lower hb h.1 h.2)
  next => rfl

theorem quadraticProfile_majorizes_weight {N p : ℕ} (hp : 0<p) (hlt : p<N) {b : ℝ}
    (hb : 0<b) (hhi : log N≤b) (J : ℕ) :
    weight .quadratic N p ≤ log N*quadraticProfile b J (1-(p:ℝ)/N) := by
  let x : ℝ := 1-(p:ℝ)/N
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hlt)
  have hp' : (0:ℝ)<p := Nat.cast_pos.mpr hp
  have hx : 0≤x := sub_nonneg.mpr ((div_le_one hn).mpr (Nat.cast_le.mpr hlt.le))
  have hx' : x<1 := sub_lt_self _ (div_pos hp' hn)
  have hdef : (p:ℝ)/N=1-x := by dsimp [x]; ring
  have hscaled : (N:ℝ)*(1-x)=p := by rw [←hdef]; field_simp
  have hh := hasSum_pow_div_log_of_abs_lt_one (x:=x) (by simpa [abs_of_nonneg hx] using hx')
  have hs := hh.summable.sum_le_tsum (Finset.range J) (fun j _ => by positivity)
  rw [hh.tsum_eq] at hs
  let series := ∑ j ∈ Finset.range J,x^(j+1)/((j:ℝ)+1)
  have hs0 : 0≤ series := Finset.sum_nonneg (fun j _ => by positivity)
  have hlog : log p ≤ log N-series := by
    rw [←hscaled,log_mul hn.ne' (sub_pos.mpr hx').ne']
    change series ≤ -log (1-x) at hs
    linarith only [hs]
  have hratio : log N*(series/b)≤ series := by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hb).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hhi hs0])
  have hΛ : Λ p≤log N*(1-series/b) :=
    ArithmeticFunction.vonMangoldt_le_log.trans (by linarith only [hlog,hratio])
  have he : (∑ j ∈ Finset.range J,x^(j+1)/(b*((j:ℝ)+1)))=series/b := by
    rw [show series/b=(∑ j∈Finset.range J,x^(j+1)/((j:ℝ)+1))/b by rfl,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_div,mul_comm b]
  change Λ p*((p:ℝ)/N*(1-(p:ℝ)/N)) ≤ log N*quadraticProfile b J x
  have hxdef : 1-(p:ℝ)/N=x := rfl
  rw [hxdef,hdef,quadraticProfile,if_pos ⟨hx,hx'.le⟩,quadraticWeight,he]
  nlinarith only [mul_le_mul_of_nonneg_right hΛ (mul_nonneg (sub_nonneg.mpr hx'.le) hx)]

end
end ChenMiddle.Conversion
