import ChenSections.UpperSupportProofCounting
import ChenSections.UpperBranchWeights

namespace ChenSections.UpperSupportProof

open MeasureTheory UpperBranchWeights UpperBranchProof
noncomputable section

def meanCoefficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (passes : Ω → List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ) (d : ℕ) : ℝ :=
  ∫ ω, retainedCoefficient (passes ω) upper ps d ∂μ

theorem measurable_coefficient {Ω : Type*} [MeasurableSpace Ω]
    (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (upper : Bool) (ps : List ℕ) (d : ℕ) :
    Measurable (fun ω => retainedCoefficient (passes ω) upper ps d) := by
  classical
  let : MeasurableSpace (List (List ℕ)) := ⊤
  let : DiscreteMeasurableSpace (List (List ℕ)) := ⟨fun _ => trivial⟩
  have hm (ps : List ℕ) (upper : Bool) (v : List ℕ) :
      Measurable (fun ω => retainedWords (passes ω) upper ps v) := by
    induction ps generalizing upper v with
    | nil => exact measurable_const
    | cons p ps ih =>
      have htake := ih (!upper) (p::v)
      have hmap : Measurable (fun ω => (retainedWords (passes ω) (!upper) ps (p::v)).map
          (List.cons p)) := (measurable_of_countable _).comp htake
      have hset : MeasurableSet {ω | (!upper || passes ω v p) = true} := by
        cases upper <;> simp [hpass]
      have hadd : Measurable (fun ω => if !upper || passes ω v p then
          (retainedWords (passes ω) (!upper) ps (p::v)).map (List.cons p) else []) :=
        hmap.ite hset measurable_const
      exact (measurable_of_countable (fun z : List (List ℕ) × List (List ℕ) => z.1 ++ z.2)).comp
        ((ih upper v).prodMk hadd)
  exact (measurable_of_countable (fun ws : List (List ℕ) =>
    match ws.find? (fun w => w.prod == d) with
    | none => (0:ℝ) | some w => (-1:ℝ)^w.length)).comp (hm ps upper [])

theorem integrable_coefficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (upper : Bool) (ps : List ℕ) (d : ℕ) :
    Integrable (fun ω => retainedCoefficient (passes ω) upper ps d) μ :=
  (integrable_const (1:ℝ)).mono' (measurable_coefficient passes hpass upper ps d).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω : Ω => by
      simpa [Real.norm_eq_abs] using retainedCoefficient_abs_le (passes ω) upper ps d))

theorem meanCoefficient_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (passes : Ω → List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ) (d : ℕ) :
    |meanCoefficient μ passes upper ps d| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=1)
    (f:=fun ω => retainedCoefficient (passes ω) upper ps d)
    (Filter.Eventually.of_forall (fun ω : Ω => by
      simpa [Real.norm_eq_abs] using retainedCoefficient_abs_le (passes ω) upper ps d))
  simpa [meanCoefficient,Real.norm_eq_abs] using h

def meanDivisorRow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (passes : Ω → List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ) : DivisorRow :=
  ⟨(possibleModuli ps).filter (fun d => meanCoefficient μ passes upper ps d ≠ 0),
    meanCoefficient μ passes upper ps⟩

theorem meanDivisorRow_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (passes : Ω → List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ) :
    (meanDivisorRow μ passes upper ps).bounded :=
  fun d _ => meanCoefficient_abs_le μ passes upper ps d

theorem meanDivisorRow_value {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (upper : Bool) (ps : List ℕ) (n : ℕ) :
    (meanDivisorRow μ passes upper ps).value n =
      ∫ ω, (∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient (passes ω) upper ps d else 0) ∂μ := by
  classical
  rw [integral_finsetSum]
  · unfold DivisorRow.value divisorWeight meanDivisorRow
    simp only
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∣ n
    · simp only [hd,ite_true]
      change (if meanCoefficient μ passes upper ps d ≠ 0 then meanCoefficient μ passes upper ps d else 0)
        = meanCoefficient μ passes upper ps d
      split <;> simp_all
    · simp [hd]
  · intro d hd
    by_cases h : d ∣ n
    · simpa [h] using integrable_coefficient μ passes hpass upper ps d
    · simp [h]

theorem meanDivisorRow_sandwich {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (passes : Ω → List ℕ → ℕ → Bool)
    (hpass : ∀ v p, MeasurableSet {ω | passes ω v p = true})
    (ps : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps,p.Prime) (n : ℕ) :
    (meanDivisorRow μ passes false ps).value n ≤ (if ∀ p ∈ ps, ¬p ∣ n then 1 else 0) ∧
      (if ∀ p ∈ ps, ¬p ∣ n then 1 else 0) ≤ (meanDivisorRow μ passes true ps).value n := by
  classical
  rw [meanDivisorRow_value μ passes hpass false ps n,meanDivisorRow_value μ passes hpass true ps n]
  have hi (upper : Bool) : Integrable (fun ω =>
      ∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient (passes ω) upper ps d else 0) μ := by
    apply integrable_finsetSum
    intro d _
    by_cases h : d ∣ n
    · simpa [h] using integrable_coefficient μ passes hpass upper ps d
    · simp [h]
  have hlo := integral_mono (hi false) (integrable_const (if ∀ p ∈ ps, ¬p ∣ n then (1:ℝ) else 0))
    (fun ω => (pointwise_divisor_sandwich (passes ω) ps hps hp n).1)
  have hup := integral_mono (integrable_const (if ∀ p ∈ ps, ¬p ∣ n then (1:ℝ) else 0)) (hi true)
    (fun ω => (pointwise_divisor_sandwich (passes ω) ps hps hp n).2)
  simpa using And.intro hlo hup

end
end ChenSections.UpperSupportProof
