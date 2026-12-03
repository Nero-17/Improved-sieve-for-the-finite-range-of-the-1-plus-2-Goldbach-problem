import ChenSections.UpperErrorCharacterShell
import ChenSections.UpperErrorCharacterBins
import ChenSections.UpperErrorCharacterWeights

namespace ChenSections.UpperErrorCharacterZeros

open Finset Real UpperErrorCharacterDifference
noncomputable section

private def binWeight (x h : ℝ) (M k : ℕ) : ℝ :=
  if k=0 then 2*sqrt (x+h) else if k≤M then sqrt (x+h)/k
  else (2*(x+h)*sqrt (x+h)/h)/(k:ℝ)^2

private theorem in_bin_weight {ρ : ℂ} (hρ : ρ.re=1/2) {x h : ℝ}
    (hx : 0<x) (hh : 0<h) (M k : ℕ) (hk : ⌊|ρ.im|⌋₊=k) :
    ‖zeroDifference ρ x h‖ ≤ binWeight x h M k := by
  have hp := zero_difference_bounds hρ hx hh
  have hri := Complex.abs_im_le_norm ρ
  have hri' := Complex.abs_im_le_norm (ρ+1)
  simp only [Complex.add_im,Complex.one_im,add_zero] at hri'
  have hk' : (k:ℝ)≤|ρ.im| := by simpa only [hk] using Nat.floor_le (abs_nonneg ρ.im)
  unfold binWeight
  split_ifs with h0 hM
  · have hr := Complex.abs_re_le_norm ρ
    rw [hρ,abs_of_pos (by norm_num)] at hr
    apply hp.1.trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right hr (sqrt_nonneg (x+h))]
  · exact hp.1.trans (div_le_div_of_nonneg_left (sqrt_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero h0)
      (hk'.trans hri))
  · have hk0 : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hden := mul_le_mul (hk'.trans hri) (hk'.trans hri') hk0.le (norm_nonneg _)
    apply hp.2.trans
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left hden hh.le

private theorem finite_bin_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ≠1)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.re=1/2) {x h : ℝ} (hx : 0<x) (hh : 0<h)
    (M J : ℕ) (hJ : ∀ ρ ∈ F, ⌊|ρ.im|⌋₊<J) :
    ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ)*‖zeroDifference ρ x h‖ ≤
    (2/0.1978)*∑ k ∈ range J, (log ((q:ℝ)+1)+7+log (max 1 (k:ℝ)))*binWeight x h M k := by
  let m (ρ : ℂ) : ℝ := (analyticOrderAt χ.LFunction ρ).toNat
  have hmap (ρ : ℂ) (hρ : ρ∈F) : ⌊|ρ.im|⌋₊∈range J := mem_range.mpr (hJ ρ hρ)
  rw [mul_sum]
  calc
    _ = ∑ k ∈ range J, ∑ ρ ∈ heightBin F k, m ρ*‖zeroDifference ρ x h‖ :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      have hw : 0≤binWeight x h M k := by unfold binWeight; split_ifs <;> positivity
      have hcount := heightBin_mass χ hn F hF k
      calc
        _ ≤ ∑ ρ ∈ heightBin F k, m ρ*binWeight x h M k := by
          apply sum_le_sum
          intro ρ hρ
          obtain ⟨hmem,hk⟩ := mem_filter.mp hρ
          exact mul_le_mul_of_nonneg_left (in_bin_weight (hF ρ hmem) hx hh M k hk) (by dsimp [m]; positivity)
        _ = (∑ ρ ∈ heightBin F k,m ρ)*binWeight x h M k := (sum_mul ..).symm
        _ ≤ _ := (mul_le_mul_of_nonneg_right hcount hw).trans_eq (by ring)

/-- Low and high ordinates are aggregated with their own Fourier weights.
The bound is uniform over every finite subset of the critical line. -/
theorem finite_zero_difference_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ≠1)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.re=1/2) {x h : ℝ} (hx : 0<x) (hh : 0<h)
    (M : ℕ) (hM : 1≤M) :
    let A := log ((q:ℝ)+1)+7
    ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ)*‖zeroDifference ρ x h‖ ≤
      (2/0.1978)*(sqrt (x+h)*(2*A+A*(1+log M)+(1/2)*log M^2+1)+
        (2*(x+h)*sqrt (x+h)/h)*((A+2+log M)/M)) := by
  classical
  let A := log ((q:ℝ)+1)+7
  have hA : 0≤A := by
    dsimp [A]
    linarith [log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) q] : 1≤(q:ℝ)+1)]
  let K := F.sup (fun ρ => ⌊|ρ.im|⌋₊)
  apply (finite_bin_sum χ hn F hF hx hh M ((M+1)+K) (fun ρ hρ => by
    have h : ⌊|ρ.im|⌋₊≤K := le_sup (f:=fun z : ℂ => ⌊|z.im|⌋₊) hρ
    omega)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let f (k : ℕ) := (A+log (max 1 (k:ℝ)))*binWeight x h M k
  change (∑ k ∈ range ((M+1)+K), f k) ≤ _
  rw [sum_range_add,sum_range_succ']
  have h0 : f 0 = 2*A*sqrt (x+h) := by simp [f,binWeight]; ring
  have hlow (j : ℕ) (hj : j∈range M) : f (j+1) =
      sqrt (x+h)*((A+log ((j:ℝ)+1))/((j:ℝ)+1)) := by
    have h := mem_range.mp hj
    simp only [f,binWeight,Nat.succ_ne_zero,ite_false,ite_eq_left (show j+1≤M by omega),
      Nat.cast_add_one,max_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) j] : 1≤(j:ℝ)+1)]
    ring
  have hhigh (j : ℕ) : f (M+1+j) = (2*(x+h)*sqrt (x+h)/h)*
      ((A+log ((M:ℝ)+(j:ℝ)+1))/((M:ℝ)+(j:ℝ)+1)^2) := by
    have hn' : ¬ M+1+j≤M := by omega
    have hn'' : M+1+j≠0 := by omega
    have hc : ((M+1+j:ℕ):ℝ)=(M:ℝ)+(j:ℝ)+1 := by push_cast; ring
    have hm' : 1≤(M:ℝ)+(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) M,Nat.cast_nonneg (α:=ℝ) j]
    simp only [f,binWeight,ite_eq_right hn'',ite_eq_right hn',hc,max_eq_right hm']
    ring
  rw [h0,sum_congr rfl hlow]
  simp_rw [hhigh]
  rw [←mul_sum,←mul_sum]
  have hlo := UpperErrorTernary.sum_log_div_le hA (by norm_num : (0:ℝ)≤1) M
  simp only [one_mul] at hlo
  have hhi := inverse_square_log_tail A hA M K hM
  linarith only [mul_le_mul_of_nonneg_left hlo (sqrt_nonneg (x+h)),
    mul_le_mul_of_nonneg_left hhi (by positivity : 0≤2*(x+h)*sqrt (x+h)/h)]

end
end ChenSections.UpperErrorCharacterZeros
