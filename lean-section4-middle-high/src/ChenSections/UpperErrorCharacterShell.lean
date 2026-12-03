import ChenSections.UpperErrorCharacterZeros

namespace ChenSections.UpperErrorCharacterZeros

open Finset Real
noncomputable section

def heightBin (F : Finset ℂ) (k : ℕ) := F.filter (fun ρ => ⌊|ρ.im|⌋₊=k)

theorem heightBin_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ≠1)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.re=1/2) (k : ℕ) :
    ∑ ρ ∈ heightBin F k, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ) ≤
      2*(log ((q:ℝ)+1)+7+log (max 1 (k:ℝ)))/0.1978 := by
  classical
  let T := (k:ℝ)+1/2
  let G := heightBin F k
  let m (ρ : ℂ) : ℝ := (analyticOrderAt χ.LFunction ρ).toNat
  have hb {ρ : ℂ} (hρ : ρ ∈ G) : ρ.re = 1/2 ∧ (k:ℝ)≤|ρ.im| ∧ |ρ.im|<(k:ℝ)+1 := by
    obtain ⟨h,hk⟩ := mem_filter.mp hρ
    refine ⟨hF ρ h,?_,?_⟩
    · simpa only [hk] using Nat.floor_le (abs_nonneg ρ.im)
    · simpa only [hk] using Nat.lt_floor_add_one |ρ.im|
  have hplus := window_count χ hn T (G.filter (fun ρ => 0≤ρ.im)) (fun ρ hρ => by
    obtain ⟨h,hp⟩ := mem_filter.mp hρ
    obtain ⟨hr,hk,hk'⟩ := hb h
    rw [abs_of_nonneg hp] at hk hk'
    exact ⟨hr,abs_le.mpr (by dsimp [T]; constructor <;> linarith)⟩)
  have hminus := window_count χ hn (-T) (G.filter (fun ρ => ¬0≤ρ.im)) (fun ρ hρ => by
    obtain ⟨h,hp⟩ := mem_filter.mp hρ
    obtain ⟨hr,hk,hk'⟩ := hb h
    rw [abs_of_neg (lt_of_not_ge hp)] at hk hk'
    exact ⟨hr,abs_le.mpr (by dsimp [T]; constructor <;> linarith)⟩)
  change (∑ ρ ∈ G, m ρ) ≤ _
  rw [←sum_filter_add_sum_filter_not G (fun ρ => 0≤ρ.im) m]
  apply (add_le_add hplus hminus).trans
  have hT : 0≤T := by dsimp [T]; positivity
  simp only [abs_neg,abs_of_nonneg hT]
  have hmax : 1 ≤ max 1 (k:ℝ) := le_max_left _ _
  have hm : (k:ℝ) ≤ max 1 (k:ℝ) := le_max_right _ _
  have hl := log_le_log (show 0<T+4 by linarith)
    (show T+4 ≤ 6*max 1 (k:ℝ) by dsimp [T]; linarith)
  rw [log_mul (by norm_num) (by linarith)] at hl
  have h6 : log 6 ≤ 2 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  rw [←add_div,div_le_div_iff_of_pos_right (by norm_num)]
  linarith only [hl,h6]

end
end ChenSections.UpperErrorCharacterZeros
