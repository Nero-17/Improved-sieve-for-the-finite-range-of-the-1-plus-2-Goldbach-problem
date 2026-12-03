import ChenSections.Section4SpectralPowerTail

namespace ChenSections.Section4Spectrum
open Real Set Finset MeasureTheory
noncomputable section

/-- A nonintegral lower endpoint costs a single endpoint atom. -/
theorem power_tail_at (s x : ℝ) (hs : 1<s) (hx : 1≤x) (P : Finset ℕ)
    (hP : ∀ p∈P, x≤(p:ℝ)) :
    (∑ p∈P,(p:ℝ)^(-s)) ≤ x^(-s)+x^(1-s)/(s-1) := by
  classical
  let m := ⌈x⌉₊
  have hx₀ : 0<x := zero_lt_one.trans_le hx
  have hm : x≤(m:ℝ) := Nat.le_ceil _
  have hm₀ : 0<(m:ℝ) := hx₀.trans_le hm
  have hshift (p : ℕ) (hp : p∈P) : m≤p := Nat.ceil_le.mpr (hP p hp)
  have hsum := (summable_nat_add_iff m).mpr (summable_nat_rpow.mpr (by linarith : -s < -1))
  have hfin : (∑ p∈P,(p:ℝ)^(-s)) ≤ ∑' k : ℕ, ((k+m:ℕ):ℝ)^(-s) := by
    calc
      _ = ∑ k ∈ P.image (fun p => p-m), ((k+m:ℕ):ℝ)^(-s) := by
        rw [sum_image (fun p hp q hq h => by have h₁ := hshift p hp; have h₂ := hshift q hq; omega)]
        exact sum_congr rfl (fun p hp => by rw [Nat.sub_add_cancel (hshift p hp)])
      _ ≤ _ := hsum.sum_le_tsum _ (fun i _ => by positivity)
  have hanti : AntitoneOn (fun t : ℝ => t^(-s)) (Ici (m:ℝ)) :=
    fun t ht _ _ htu => rpow_le_rpow_of_nonpos (hm₀.trans_le ht) htu (by linarith)
  have hi := AntitoneOn.tsum_comp_add_le_integral m (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) hm₀)
    (fun t ht => Real.rpow_nonneg (hm₀.le.trans (le_of_lt (show (m:ℝ)<t by simpa using ht))) _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -s < -1) hm₀] at hi
  have he := hsum.sum_add_tsum_nat_add 1
  rw [←he] at hfin
  simp only [sum_range_one,Nat.zero_add] at hfin
  have hi' : (∑' n : ℕ, (((n+1)+m:ℕ):ℝ)^(-s)) ≤ (m:ℝ)^(1-s)/(s-1) := by
    convert hi using 1
    · congr 1; funext n; congr 2; omega
    · rw [show -s+1=1-s by ring,show 1-s=-(s-1) by ring,neg_div_neg_eq]
  have h₁ := rpow_le_rpow_of_nonpos hx₀ hm (show -s≤0 by linarith)
  have h₂ := div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos hx₀ hm (show 1-s≤0 by linarith))
    (sub_nonneg.mpr hs.le)
  exact hfin.trans (add_le_add h₁ (hi'.trans h₂))

/-- The variable-endpoint charge at a fixed prime-power exponent, with the
two terms and the maximum in the verifier's higher-prime-power estimate. -/
theorem prime_power_exponent (W : Window) {k : ℕ} (hk : 3≤k) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ W.left≤(k:ℝ)*log p) :
    let start := max (W.left/(k:ℝ)) (log 2)
    (∑ p∈P,W.powerCharge (p^k)) ≤
      (exp (-((k:ℝ)/2)*start)+exp ((1-(k:ℝ)/2)*start)/((k:ℝ)/2-1))/(k:ℝ) := by
  let start := max (W.left/(k:ℝ)) (log 2)
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hk' : 1<(k:ℝ)/2 := by
    have h : (3:ℝ)≤k := by exact_mod_cast hk
    linarith
  have hs : 0 ≤ start := (log_nonneg (by norm_num : (1:ℝ)≤2)).trans (le_max_right _ _)
  have hstart (p : ℕ) (hp : p∈P) : exp start≤(p:ℝ) := by
    obtain ⟨hprime,hleft⟩ := hP p hp
    have hp₀ : 0<(p:ℝ) := by exact_mod_cast hprime.pos
    rw [←Real.exp_log hp₀]
    apply exp_le_exp.mpr (max_le ((div_le_iff₀ hk₀).mpr (by linarith)) _)
    exact log_le_log (by norm_num) (by exact_mod_cast hprime.two_le)
  have hsum := power_tail_at ((k:ℝ)/2) (exp start) hk' (one_le_exp_iff.mpr hs) P hstart
  have hpterm (p : ℕ) (hp : p∈P) : W.powerCharge (p^k) ≤ (1/(k:ℝ))*(p:ℝ)^(-((k:ℝ)/2)) := by
    have hprime := (hP p hp).1
    have hp₀ : 0<(p:ℝ) := by exact_mod_cast hprime.pos
    refine (W.powerCharge_le hprime (by omega)).trans_eq ?_
    rw [Nat.cast_pow,sqrt_eq_rpow,←rpow_natCast_mul hp₀.le,rpow_neg hp₀.le,div_eq_mul_inv]
    ring_nf
  change _ ≤ (exp (-((k:ℝ)/2)*start)+exp ((1-(k:ℝ)/2)*start)/((k:ℝ)/2-1))/(k:ℝ)
  have hb := sum_le_sum hpterm
  rw [←mul_sum] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  simp only [rpow_def_of_pos (exp_pos start),log_exp]
  rw [mul_comm start (-((k:ℝ)/2)),mul_comm start (1-(k:ℝ)/2)]
  ring

def exponentFee (L : ℝ) (k : ℕ) : ℝ :=
  let start := max (L/(k:ℝ)) (log 2)
  (exp (-((k:ℝ)/2)*start)+exp ((1-(k:ℝ)/2)*start)/((k:ℝ)/2-1))/(k:ℝ)

theorem exponentFee_nonneg (L : ℝ) {k : ℕ} (hk : 3≤k) : 0≤exponentFee L k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  unfold exponentFee
  dsimp only
  exact div_nonneg (add_nonneg (exp_pos _).le (div_nonneg (exp_pos _).le (by linarith)))
    (Nat.cast_nonneg _)

/-- Starting at exponent 25 the same decreasing integral bound is a single geometric tail. -/
theorem exponentFee_tail (L : ℝ) (j : ℕ) :
    exponentFee L (j+25) ≤ ((1+2/(25/2-1))*exp (-(25/2)*log 2)/25)*
      (exp (-log 2/2))^j := by
  let k : ℝ := (j:ℝ)+25
  let start := max (L/k) (log 2)
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hk : 25≤k := by dsimp [k]; linarith
  have hs : log 2 ≤ start := le_max_right _ _
  have he₁ := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (show -(k/2)≤0 by linarith))
  have he₂ := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (show 1-k/2≤0 by linarith))
  have hp : exp ((1-k/2)*log 2)=2*exp (-(k/2)*log 2) := by
    rw [show (1-k/2)*log 2=log 2+(-(k/2)*log 2) by ring,exp_add,exp_log (by norm_num : (0:ℝ)<2)]
  rw [hp] at he₂
  have hden : exp ((1-k/2)*start)/(k/2-1) ≤
      (2*exp (-(k/2)*log 2))/(25/2-1) :=
    div_le_div₀ (by positivity) he₂ (by norm_num) (by linarith)
  have ht := div_le_div₀ (add_nonneg (exp_pos _).le (by positivity)) (add_le_add he₁ hden)
    (by norm_num : (0:ℝ)<25) hk
  have hgeom : exp (-(k/2)*log 2)=exp (-(25/2)*log 2)*(exp (-log 2/2))^j := by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    dsimp only [k]
    ring
  unfold exponentFee
  push_cast
  change (exp (-(k/2)*start)+exp ((1-k/2)*start)/(k/2-1))/k ≤ _
  refine ht.trans_eq ?_
  rw [hgeom]
  ring

theorem exponentFee_tail_sum (L : ℝ) (n : ℕ) :
    (∑ j∈range n,exponentFee L (j+25)) ≤
      (1+2/(25/2-1))*exp (-(25/2)*log 2)/(25*(1-exp (-log 2/2))) := by
  have hratio : exp (-log 2/2)<1 := exp_lt_one_iff.mpr (by linarith [log_pos (by norm_num : (1:ℝ)<2)])
  have hg := hasSum_geometric_of_lt_one (exp_pos (-log 2/2)).le hratio
  have hb := (hg.summable.sum_le_tsum (range n) (fun j _ => by positivity)).trans_eq hg.tsum_eq
  have ht := sum_le_sum (fun j (_ : j ∈ range n) => exponentFee_tail L j)
  rw [←mul_sum] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem prime_power_exponent_sum (W : Window) {k : ℕ} (hk : 3≤k)
    (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) :
    (∑ p∈P,W.powerCharge (p^k)) ≤ exponentFee W.left k := by
  classical
  let S := P.filter (fun p => W.powerCharge (p^k)≠0)
  have he : (∑ p∈P,W.powerCharge (p^k)) = ∑ p∈S,W.powerCharge (p^k) := by
    dsimp only [S]
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : W.powerCharge (p^k)=0 <;> simp [h]
  rw [he]
  apply prime_power_exponent W hk
  intro p h
  obtain ⟨hm,hnz⟩ := mem_filter.mp h
  obtain ⟨_,_,_,_,_,hL,_⟩ := W.powerCharge_support hnz
  exact ⟨hp p hm,by simpa only [Nat.cast_pow,log_pow] using hL.le⟩

end
end ChenSections.Section4Spectrum
