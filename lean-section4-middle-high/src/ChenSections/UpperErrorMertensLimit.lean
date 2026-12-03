import ChenSections.UpperErrorPNT
import ChenSections.UpperSupportProofMertens

namespace ChenSections.UpperErrorMertensLimit

open Finset Filter Real UpperSupportProof
open scoped Topology

theorem weightedMangoldt_split {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    weightedMangoldt 1 v = weightedMangoldt 1 u + weightedMangoldt u v := by
  have heq : integerInterval 1 v = integerInterval 1 u ∪ integerInterval u v := by
    ext n
    simp only [Finset.mem_union, mem_integerInterval]
    constructor
    · intro hn
      rcases lt_or_ge (n:ℝ) u with h | h
      · exact Or.inl ⟨hn.1,h⟩
      · exact Or.inr ⟨h,hn.2⟩
    · rintro (h | h)
      · exact ⟨h.1,h.2.trans_le huv⟩
      · exact ⟨hu.trans h.1,h.2⟩
  have hdis : Disjoint (integerInterval 1 u) (integerInterval u v) := by
    refine Finset.disjoint_left.mpr (fun n hl hr => ?_)
    exact (mem_integerInterval.mp hl).2.not_ge (mem_integerInterval.mp hr).1
  simp only [weightedMangoldt, heq, Finset.sum_union hdis]

/-- The half-integer cutoffs avoid every endpoint jump in the sharp sum. -/
theorem mangoldt_limit : Tendsto (fun n : ℕ =>
    weightedMangoldt 1 ((n:ℝ)+1/2) - log (log ((n:ℝ)+1/2)))
      atTop (𝓝 eulerMascheroniConstant) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1/2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hE := (Asymptotics.isLittleO_one_iff _).mp TernaryGoldbach.PNTMertens.E₂Λ.bound'
  have hlim := (tendsto_const_nhds (x := eulerMascheroniConstant)).add (hE.comp ht)
  rw [add_zero] at hlim
  apply hlim.congr (fun n => ?_)
  have hf : ⌊(n:ℝ)+1/2⌋₊ = n := by
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor <;> linarith
  have hset : integerInterval 1 ((n:ℝ)+1/2) = Ioc 0 n := by
    ext m
    simp only [mem_integerInterval,Finset.mem_Ioc]
    by_cases h : m ≤ n
    · have hr : (m:ℝ) ≤ n := by exact_mod_cast h
      constructor
      · rintro ⟨ha,_⟩
        exact ⟨by exact_mod_cast ha,h⟩
      · rintro ⟨ha,_⟩
        exact ⟨by exact_mod_cast ha,by linarith⟩
    · have hr : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
      constructor <;> rintro ⟨ha,hb⟩ <;> linarith
  have hs := TernaryGoldbach.PNTMertens.sum_mangoldt_div_log_eq ((n:ℝ)+1/2)
  rw [hf] at hs
  simp only [weightedMangoldt,hset,Function.comp_apply]
  linarith only [hs]

/-- Taking the upper endpoint to infinity identifies the integration constant
and transfers a uniform interval error to the actual one-sided partial sum. -/
theorem mangoldt_from_interval {u E : ℝ} (hu : 23 ≤ u)
    (h : ∀ v : ℝ, u ≤ v → |weightedMangoldt u v - log (log v/log u)| ≤ E) :
    |weightedMangoldt 1 u - log (log u) - eulerMascheroniConstant| ≤ E := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1/2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hu' : 0 < log u := Real.log_pos (by linarith)
  have hlim := (mangoldt_limit.sub_const (weightedMangoldt 1 u-log (log u))).abs
  have bound : ∀ᶠ n : ℕ in atTop, |(weightedMangoldt 1 ((n:ℝ)+1/2) - log (log ((n:ℝ)+1/2))) -
      (weightedMangoldt 1 u-log (log u))| ≤ E := by
    filter_upwards [ht.eventually_ge_atTop u] with n hn
    have hv : 0 < log ((n:ℝ)+1/2) := log_pos (by linarith)
    have he := h _ hn
    rw [Real.log_div hv.ne' hu'.ne'] at he
    rw [weightedMangoldt_split (by linarith : 1≤u) hn]
    convert he using 2
    ring
  have hh := le_of_tendsto hlim bound
  simpa only [abs_sub_comm] using hh

theorem mangoldt_from_integratedPsi (hpsi : IntegratedPsiBound) {u : ℝ} (hu : 23 ≤ u) :
    |weightedMangoldt 1 u - log (log u) - eulerMascheroniConstant| ≤
      2*u^(-1/4:ℝ)/log u :=
  mangoldt_from_interval hu (fun v hv => mangoldt_harmonic_interval_abs hpsi u v hu hv)

end ChenSections.UpperErrorMertensLimit
