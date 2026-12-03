import ChenSections.Section4SpectralZetaCut
import ChenSections.Section4SpectralCover

namespace ChenSections.Section4Spectrum
open Complex Zeta23 Zeta23.ThmE DirichletWindowFormula
noncomputable section

def verifierWidths : List ℚ := [7/10,9/10,1,5/4,27/20,8/5,2]

private theorem width_arithmetic {a : ℚ} (ha : a∈verifierWidths) :
    1/2<a ∧ a+1/2≤3 := by
  simp only [verifierWidths,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem width_noninteger {a : ℚ} (ha : a∈verifierWidths) (κ : ℕ) (t : ℝ) :
    (((1/4+(κ:ℝ)/2+(a:ℝ)/2:ℝ):ℂ)+I*(t/2:ℝ)) ∈ Complex.integerComplement := by
  rintro ⟨n,hn⟩
  have h := congrArg Complex.re hn
  simp [Complex.add_re] at h
  have he : (40:ℝ)*(n:ℝ) = 10+20*(κ:ℝ)+20*(a:ℝ) := by linarith
  have hex : ∃ m : ℤ, m∈[14,18,20,25,27,32,40] ∧ (m:ℝ)=20*(a:ℝ) := by
    simp only [verifierWidths,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨14,by decide,by norm_num⟩
    · exact ⟨18,by decide,by norm_num⟩
    · exact ⟨20,by decide,by norm_num⟩
    · exact ⟨25,by decide,by norm_num⟩
    · exact ⟨27,by decide,by norm_num⟩
    · exact ⟨32,by decide,by norm_num⟩
    · exact ⟨40,by decide,by norm_num⟩
  obtain ⟨m,hm,hm'⟩ := hex
  rw [←hm'] at he
  have hi : (40:ℤ)*n=10+20*(κ:ℤ)+m := by exact_mod_cast he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

/-- The original finite 64-term Euler ledger bounds the real Poisson mass for all
seven rational widths used in the verifier's fixed, wide and cumulative modes. -/
theorem verifier_poisson [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hprim : χ.IsPrimitive)
    {a : ℚ} (ha : a∈verifierWidths) (t : ℝ) :
    let Z := LZeros (LSeam_of hq hprim)
    let σ := (a:ℝ)+1/2
    Summable (fun ρ : Z.carrier => (Z.mult ρ:ℝ)*poissonKernel a (ρ.val.im-t)) ∧
      (∑' ρ : Z.carrier, (Z.mult ρ:ℝ)*poissonKernel a (ρ.val.im-t)) ≤
        (Real.log q+Real.log (4+|t|)+poissonOffset σ (logarithmCeiling σ/zetaFloor σ))/2 := by
  obtain ⟨h₁,h₂⟩ := width_arithmetic ha
  have hA : ((1/2:ℚ):ℝ)<(a:ℝ) := Rat.cast_lt.mpr h₁
  have hB : ((a+1/2:ℚ):ℝ)≤((3:ℚ):ℝ) := Rat.cast_le.mpr h₂
  push_cast at hA hB
  let s : ℂ := (((a:ℝ)+1/2:ℝ):ℂ)+I*t
  have hs : s.re=(a:ℝ)+1/2 := by simp [s,Complex.add_re]
  have he := (Complex.re_le_norm _).trans (finite_euler_bound χ (s:=s) (by rw [hs]; linarith))
  rw [hs] at he
  exact signed_poisson χ hq hprim hA hB t (width_noninteger ha (parity χ) t) he

end
end ChenSections.Section4Spectrum
