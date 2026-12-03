import ChenSections.UpperMassProofLabels
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The first-coordinate slice of the continuous first-rejection regions. -/

namespace ChenSections.UpperMassProof

noncomputable section

open MeasureTheory Set
open scoped ENNReal

theorem firstRejection_iff {n : ℕ} {s : ℝ} {x : Fin (n+1) → ℝ} :
    x ∈ firstRejection n s ↔ s ≤ prefixTest x (Fin.last n) ∧
      ∀ j < Fin.last n, j.val % 2 = n % 2 → prefixTest x j < s := by
  classical
  simp only [firstRejection, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  constructor
  · intro h
    refine ⟨h.1, fun j hj hp => ?_⟩
    simpa [hj, hp] using h.2 j
  · intro h
    refine ⟨h.1, fun j => ?_⟩
    split
    · rename_i hj
      exact h.2 j hj.1 hj.2
    · exact mem_univ _

private theorem sum_initial {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    ∑ k ∈ Finset.Iic j, x k = ∑ k, if k ≤ j then x k else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp

theorem prefixTest_zero {n : ℕ} (t : ℝ) (v : Fin n → ℝ) :
    prefixTest (Fin.cons t v) 0 = 3*t := by
  simp [prefixTest, sum_initial]
  ring

theorem prefixTest_scaled {n : ℕ} (t : ℝ) (v : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    prefixTest (Fin.cons t (fun k => t*v k)) j.succ = t*(1+prefixTest v j) := by
  simp only [prefixTest, sum_initial, Fin.sum_univ_succ (n := n+1), Fin.zero_le, ite_true,
    Fin.cons_zero, Fin.cons_succ, Fin.succ_le_succ_iff]
  have hsum : (∑ k, if k ≤ j then t*v k else 0) =
      t * (∑ k, if k ≤ j then v k else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp_all
  rw [hsum]
  ring

/-- Slicing at the largest label and dividing the others by that label
shifts the threshold to s/t−1. At odd total length the first test must pass. -/
theorem firstRejection_cons_iff {n : ℕ} (s t : ℝ) (ht : 0 < t) (v : Fin (n+1) → ℝ) :
    Fin.cons t (fun k => t*v k) ∈ firstRejection (n+1) s ↔
      ((n+1)%2 = 0 → 3*t < s) ∧ v ∈ firstRejection n (s/t-1) := by
  rw [firstRejection_iff, firstRejection_iff]
  have hlast : Fin.last (n+1) = (Fin.last n).succ := rfl
  have hzero : (0 : Fin (n+2)) < Fin.last (n+1) := by
    change 0 < n+1
    omega
  rw [hlast, prefixTest_scaled]
  constructor
  · intro h
    refine ⟨fun hpar => ?_, ?_, ?_⟩
    · have hh := h.2 0 hzero (by simpa using hpar.symm)
      simpa only [prefixTest_zero] using hh
    · apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ ht).mpr
      nlinarith only [h.1]
    · intro j hj hp
      have hh := h.2 j.succ (Fin.succ_lt_succ_iff.mpr hj) (by
        change (j.val+1)%2=(n+1)%2
        omega)
      rw [prefixTest_scaled] at hh
      apply (lt_sub_iff_add_lt).mpr
      apply (lt_div_iff₀ ht).mpr
      nlinarith only [hh]
  · intro h
    refine ⟨?_, ?_⟩
    · have hh := (div_le_iff₀ ht).mp ((sub_le_iff_le_add).mp h.2.1)
      nlinarith only [hh]
    · intro j
      induction j using Fin.cases with
      | zero =>
        intro _ hp
        rw [prefixTest_zero]
        exact h.1 (by simpa using hp.symm)
      | succ j =>
        intro hj hp
        rw [prefixTest_scaled]
        have hp' : j.val%2 = n%2 := by
          change (j.val+1)%2=(n+1)%2 at hp
          omega
        have hh := h.2.2 j (Fin.succ_lt_succ_iff.mp hj) hp'
        have := (lt_div_iff₀ ht).mp ((lt_sub_iff_add_lt).mp hh)
        nlinarith only [this]

/-- Allowing equal successive labels enlarges the union of the disjoint
prime boxes and makes the rescaled first-coordinate slice closed at one. -/
def orderedSimplex (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {v | Antitone v ∧ (∀ i, 0 < v i) ∧ (∀ i, v i ≤ 1)}

theorem strict_subset_ordered (n : ℕ) : prefixSimplex n ⊆ orderedSimplex n :=
  fun _ h => ⟨h.1.antitone, h.2⟩

theorem orderedSimplex_cons_iff {n : ℕ} (t : ℝ) (ht : 0 < t) (v : Fin (n+1) → ℝ) :
    Fin.cons t (fun i => t*v i) ∈ orderedSimplex (n+1) ↔ t ≤ 1 ∧ v ∈ orderedSimplex n := by
  constructor
  · intro h
    refine ⟨h.2.2 0, ?_, ?_, ?_⟩
    · intro i j hij
      exact (mul_le_mul_iff_right₀ ht).mp (h.1 (Fin.succ_le_succ_iff.mpr hij))
    · intro i
      exact (mul_pos_iff_of_pos_left ht).mp (h.2.1 i.succ)
    · intro i
      have hi : t*v i ≤ t := h.1 (Fin.zero_le i.succ)
      nlinarith only [hi, ht]
  · rintro ⟨ht', hv⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero =>
        intro j _
        induction j using Fin.cases with
        | zero => rfl
        | succ j =>
          change t*v j ≤ t
          nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (hv.2.2 j))]
      | succ i =>
        intro j
        induction j using Fin.cases with
        | zero => intro hij; simp at hij
        | succ j => intro hij; exact mul_le_mul_of_nonneg_left (hv.1 (Fin.succ_le_succ_iff.mp hij)) ht.le
    · intro i
      induction i using Fin.cases with
      | zero => exact ht
      | succ i => exact mul_pos ht (hv.2.1 i)
    · intro i
      induction i using Fin.cases with
      | zero => exact ht'
      | succ i =>
        change t * v i ≤ 1
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (hv.2.2 i))]

theorem prefixKernel_scaled {n : ℕ} (t : ℝ) (ht : 0 < t) (v : Fin (n+1) → ℝ) :
    prefixKernel (Fin.cons t (fun k => t*v k)) =
      ENNReal.ofReal ((t⁻¹)^(n+3)) * prefixKernel v := by
  unfold prefixKernel
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Fin.prod_univ_succ]
  change t⁻¹ * (∏ i : Fin n, (t * v i.castSucc)⁻¹) * ((t * v (Fin.last n)) ^ 2)⁻¹ = _
  simp only [mul_inv_rev, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_pow, inv_pow, pow_succ]
  ring

theorem measurable_orderedSimplex (n : ℕ) : MeasurableSet (orderedSimplex n) := by
  have hm : MeasurableSet {x : Fin (n+1) → ℝ | Antitone x} := by
    have heq : {x : Fin (n+1) → ℝ | Antitone x} =
        ⋂ (i : Fin (n+1)) (j : Fin (n+1)), if i ≤ j then {x | x j ≤ x i} else univ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iInter]
      constructor
      · intro h i j
        split
        · rename_i hle; exact h hle
        · exact mem_univ _
      · intro h i j hle
        simpa [hle] using h i j
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    split
    · exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · exact MeasurableSet.univ
  change MeasurableSet ({x : Fin (n+1) → ℝ | Antitone x} ∩
    ({x | ∀ k, 0 < x k} ∩ {x | ∀ k, x k ≤ 1}))
  apply hm.inter
  simp only [ofPred_forall]
  exact (MeasurableSet.iInter fun k => measurableSet_lt measurable_const (measurable_pi_apply k)).inter
    (MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k) measurable_const)

def geometricIntegrand (n : ℕ) (s : ℝ) : (Fin (n+1) → ℝ) → ℝ≥0∞ :=
  (firstRejection n s ∩ orderedSimplex n).indicator prefixKernel

def geometricTerm (n : ℕ) (s : ℝ) : ℝ≥0∞ := ∫⁻ x, geometricIntegrand n s x

theorem measurable_geometricIntegrand (n : ℕ) (s : ℝ) : Measurable (geometricIntegrand n s) := by
  refine Measurable.indicator ?_ ((measurable_firstRejection n s).inter (measurable_orderedSimplex n))
  unfold prefixKernel
  fun_prop

theorem scaledIntegral {d : ℕ} (t : ℝ) (ht : 0 < t) (f : (Fin d → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, f (t • x)) = ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_const_smul t), Measure.map_addHaar_smul _ ht.ne',
    lintegral_smul_measure]
  simp [abs_of_pos (inv_pos.mpr (pow_pos ht d))]

theorem rescaledIntegrand {n : ℕ} (s t : ℝ) (ht : 0 < t) (v : Fin (n+1) → ℝ)
    (ht' : t ≤ 1) (hfirst : (n+1)%2=0 → 3*t < s) :
    geometricIntegrand (n+1) s (Fin.cons t (t • v)) =
      ENNReal.ofReal ((t⁻¹)^(n+3)) * geometricIntegrand n (s/t-1) v := by
  have he : Fin.cons t (t • v) ∈ firstRejection (n+1) s ∩ orderedSimplex (n+1) ↔
      v ∈ firstRejection n (s/t-1) ∩ orderedSimplex n := by
    change (Fin.cons t (fun k => t*v k) ∈ firstRejection (n+1) s ∧
        Fin.cons t (fun k => t*v k) ∈ orderedSimplex (n+1)) ↔ _
    rw [firstRejection_cons_iff s t ht, orderedSimplex_cons_iff t ht]
    change (((n+1)%2=0 → 3*t<s) ∧ v ∈ firstRejection n (s/t-1)) ∧
        (t≤1 ∧ v ∈ orderedSimplex n) ↔ v ∈ firstRejection n (s/t-1) ∧ v ∈ orderedSimplex n
    tauto
  unfold geometricIntegrand
  by_cases h : v ∈ firstRejection n (s/t-1) ∩ orderedSimplex n
  · rw [indicator_of_mem (he.mpr h), indicator_of_mem h]
    exact prefixKernel_scaled t ht v
  · simp [indicator_of_notMem h, indicator_of_notMem (fun h' => h (he.mp h'))]

theorem slicedIntegral {n : ℕ} (s t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hfirst : (n+1)%2=0 → 3*t < s) :
    (∫⁻ v : Fin (n+1) → ℝ, geometricIntegrand (n+1) s (Fin.cons t v)) =
      ENNReal.ofReal ((t^2)⁻¹) * geometricTerm n (s/t-1) := by
  let f := fun v : Fin (n+1) → ℝ => geometricIntegrand (n+1) s (Fin.cons t v)
  have hf : Measurable f := by
    apply (measurable_geometricIntegrand _ _).comp
    apply Measurable.of_eval
    intro i
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have hsub := scaledIntegral t ht f hf
  have hscl : (∫⁻ v, f (t • v)) =
      ENNReal.ofReal ((t⁻¹)^(n+3)) * geometricTerm n (s/t-1) := by
    simp_rw [f, rescaledIntegrand s t ht _ ht' hfirst]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hone : ENNReal.ofReal (t^(n+1)) * ENNReal.ofReal ((t^(n+1))⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    simp [(pow_ne_zero _ ht.ne')]
  have hratio : ENNReal.ofReal (t^(n+1)) * ENNReal.ofReal ((t⁻¹)^(n+3)) =
      ENNReal.ofReal ((t^2)⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show n+3=(n+1)+2 by omega, pow_add (t⁻¹) (n+1) 2, ← mul_assoc, inv_pow]
    simp [ht.ne', inv_pow]
  calc
    _ = ENNReal.ofReal (t^(n+1)) * ∫⁻ v, f (t • v) := by
      rw [hsub, ← mul_assoc, hone, one_mul]
    _ = _ := by rw [hscl, ← mul_assoc, hratio]

theorem firstCoordinateIntegral {n : ℕ} (s : ℝ) :
    geometricTerm (n+1) s = ∫⁻ t, ∫⁻ v : Fin (n+1) → ℝ,
      geometricIntegrand (n+1) s (Fin.cons t v) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) 0).symm
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+2) => ℝ) 0).symm
  have hmap := hp.lintegral_comp (measurable_geometricIntegrand (n+1) s)
  have he (p : ℝ × (Fin (n+1) → ℝ)) : e p = Fin.cons p.1 p.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply] <;> rfl
  change _ = geometricTerm (n+1) s at hmap
  rw [← hmap]
  change (∫⁻ p : ℝ × (Fin (n+1) → ℝ), geometricIntegrand (n+1) s (e p)
      ∂((volume : Measure ℝ).prod volume)) = _
  calc
    _ = ∫⁻ t, ∫⁻ v, geometricIntegrand (n+1) s (e (t,v)) :=
      lintegral_prod (fun p : ℝ × (Fin (n+1) → ℝ) => geometricIntegrand (n+1) s (e p))
        ((measurable_geometricIntegrand (n+1) s).comp e.measurable).aemeasurable
    _ = _ := by simp only [he]

def firstRange (n : ℕ) (s : ℝ) : Set ℝ :=
  {t | 0 < t ∧ t ≤ 1 ∧ ((n+1)%2=0 → 3*t < s)}

def levelRange (n : ℕ) (s : ℝ) : Set ℝ := {w | s ≤ w ∧ ((n+1)%2=0 → 3 < w)}

theorem measurable_firstRange (n : ℕ) (s : ℝ) : MeasurableSet (firstRange n s) := by
  by_cases hp : (n+1)%2=0
  · have h : firstRange n s = Ioc 0 1 ∩ {t | 3*t<s} := by
      ext t; simp [firstRange, hp, and_assoc]
    rw [h]
    exact measurableSet_Ioc.inter (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)
  · have h : firstRange n s = Ioc 0 1 := by ext t; simp [firstRange, hp]
    rw [h]
    exact measurableSet_Ioc

theorem projection_in_firstRange {n : ℕ} {s t : ℝ} {v : Fin (n+1) → ℝ}
    (h : Fin.cons t v ∈ firstRejection (n+1) s ∩ orderedSimplex (n+1)) : t ∈ firstRange n s := by
  refine ⟨h.2.2.1 0, h.2.2.2 0, fun hp => ?_⟩
  have hz : (0 : Fin (n+2)) < Fin.last (n+1) := by change 0 < n+1; omega
  simpa only [prefixTest_zero] using
    (firstRejection_iff.mp h.1).2 0 hz (by simpa only [Fin.val_zero, Nat.zero_mod] using hp.symm)

theorem sliced_geometricTerm (n : ℕ) (s : ℝ) : geometricTerm (n+1) s =
    ∫⁻ t in firstRange n s, ENNReal.ofReal ((t^2)⁻¹) * geometricTerm n (s/t-1) := by
  rw [firstCoordinateIntegral, ← lintegral_indicator (measurable_firstRange n s)]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ firstRange n s
  · rw [indicator_of_mem ht]
    exact slicedIntegral s t ht.1 ht.2.1 ht.2.2
  · rw [indicator_of_notMem ht]
    have hz (v : Fin (n+1) → ℝ) : geometricIntegrand (n+1) s (Fin.cons t v) = 0 :=
      indicator_of_notMem (fun h => ht (projection_in_firstRange h)) _
    simp only [hz, lintegral_zero]

theorem reciprocal_image (n : ℕ) (s : ℝ) (hs : 0 < s) :
    (fun t : ℝ => s/t) '' firstRange n s = levelRange n s := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · apply (le_div_iff₀ ht.1).mpr
      nlinarith [mul_nonneg hs.le (sub_nonneg.mpr ht.2.1)]
    · intro hp
      exact (lt_div_iff₀ ht.1).mpr (ht.2.2 hp)
  · intro hw
    have hwpos := hs.trans_le hw.1
    refine ⟨s/w, ⟨div_pos hs hwpos, (div_le_one hwpos).mpr hw.1, fun hp => ?_⟩, ?_⟩
    · have h := hw.2 hp
      have hmul := mul_lt_mul_of_pos_left h hs
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hwpos).mpr (by linarith)
    · field_simp

/-- Fixing the first coordinate, rescaling in n+1 real dimensions, and
then making the one-dimensional substitution w=s/t gives the exact alternating
delay recursion for the geometric first-rejection integral. -/
theorem geometricRecurrence (n : ℕ) (s : ℝ) (hs : 0 < s) :
    ENNReal.ofReal s * geometricTerm (n+1) s =
      ∫⁻ w in levelRange n s, geometricTerm n (w-1) := by
  have hder (t : ℝ) (ht : t ∈ firstRange n s) :
      HasDerivWithinAt (fun u : ℝ => s/u) (-s/t^2) (firstRange n s) t := by
    convert ((hasDerivAt_const t s).div (hasDerivAt_id' t) ht.1.ne').hasDerivWithinAt using 1
    ring
  have hinj : InjOn (fun t : ℝ => s/t) (firstRange n s) := by
    intro t ht u hu he
    have h : s*u = s*t := (div_eq_div_iff ht.1.ne' hu.1.ne').mp he
    exact (mul_left_cancel₀ hs.ne' h).symm
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul (measurable_firstRange n s)
    hder hinj (fun w => geometricTerm n (w-1))
  rw [reciprocal_image n s hs] at hchange
  rw [hchange, sliced_geometricTerm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le]
  congr 2
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))]
  ring

end

end ChenSections.UpperMassProof
