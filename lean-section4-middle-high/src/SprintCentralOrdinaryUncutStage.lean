import SprintChordSquare
import SprintTailOrdinaryWheelHarmonic
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

open private tailThirtyHarmonicCoefficient from SprintTailOrdinaryWheelHarmonic

def CentralUncutAdmissible (prime : ℕ) : Prop := prime.Prime ∧ 2 < prime ∧ prime.Coprime 30

private def centralUncutStageAllowed (treated : Finset ℕ) (n : ℕ) : Prop :=
  n.Coprime 30 ∧ ∀ p ∈ treated, ¬p ^ 2 ∣ n

def centralUncutStageWeight (treated : Finset ℕ) (n : ℕ) : ℝ :=
  if centralUncutStageAllowed treated n then
    (n : ℝ)⁻¹ * ∏ p ∈ treated, (if p ∣ n then (p : ℝ) / ((p : ℝ) - 2) else 1)
  else 0

def centralUncutStageHarmonic (treated : Finset ℕ) (radius : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊radius⌋₊, centralUncutStageWeight treated n

def centralUncutCorrection (p : ℕ) : ℝ := (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))

theorem centralUncutCorrection_nonneg {p : ℕ} (admissible : CentralUncutAdmissible p) :
    0 ≤ centralUncutCorrection p := by
  have above : (2 : ℝ) < p := by exact_mod_cast admissible.2.1
  unfold centralUncutCorrection
  positivity

theorem centralUncutStage_empty (radius : ℝ) : centralUncutStageHarmonic ∅ radius = tailThirtyHarmonic radius := by
  unfold centralUncutStageHarmonic tailThirtyHarmonic
  apply sum_congr rfl
  intro n _
  simp [centralUncutStageWeight, centralUncutStageAllowed, tailThirtyHarmonicCoefficient]

private theorem centralUncutStageWeight_nonnegative {treated : Finset ℕ}
    (admissible : ∀ p ∈ treated, CentralUncutAdmissible p) (n : ℕ) : 0 ≤ centralUncutStageWeight treated n := by
  unfold centralUncutStageWeight
  split_ifs
  · apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    apply prod_nonneg
    intro p member
    have above : (2 : ℝ) < p := by exact_mod_cast (admissible p member).2.1
    split_ifs <;> positivity
  · exact le_rfl

theorem centralUncutStage_nonnegative {treated : Finset ℕ}
    (admissible : ∀ p ∈ treated, CentralUncutAdmissible p) (radius : ℝ) :
    0 ≤ centralUncutStageHarmonic treated radius :=
  sum_nonneg fun n _ => centralUncutStageWeight_nonnegative admissible n

theorem centralUncutStage_mono {treated : Finset ℕ}
    (admissible : ∀ p ∈ treated, CentralUncutAdmissible p) : Monotone (centralUncutStageHarmonic treated) := by
  intro small large order
  unfold centralUncutStageHarmonic
  apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => centralUncutStageWeight_nonnegative admissible n)
  exact fun n member => mem_Icc.mpr ⟨(mem_Icc.mp member).1, (mem_Icc.mp member).2.trans (Nat.floor_mono order)⟩

private theorem centralUncutStageWeight_mul {treated : Finset ℕ} {p : ℕ}
    (admissible : ∀ q ∈ treated, CentralUncutAdmissible q) (prime : CentralUncutAdmissible p)
    (fresh : p ∉ treated) (n : ℕ) : centralUncutStageWeight treated (p * n) =
      centralUncutStageWeight treated n / (p : ℝ) := by
  have orthogonal (q : ℕ) (member : q ∈ treated) : q.Coprime p :=
    (Nat.coprime_primes (admissible q member).1 prime.1).mpr (fun eq => fresh (eq ▸ member))
  have coherent : centralUncutStageAllowed treated (p * n) ↔ centralUncutStageAllowed treated n := by
    unfold centralUncutStageAllowed
    simp only [Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨coprime, noSquares⟩
      exact ⟨coprime.2, fun q member => mt ((orthogonal q member).pow_left 2).dvd_mul_left.mpr (noSquares q member)⟩
    · rintro ⟨coprime, noSquares⟩
      exact ⟨⟨prime.2.2, coprime⟩, fun q member => mt ((orthogonal q member).pow_left 2).dvd_mul_left.mp (noSquares q member)⟩
  unfold centralUncutStageWeight
  rw [coherent]
  split_ifs with present
  · have weights : (∏ q ∈ treated, (if q ∣ p * n then (q : ℝ) / ((q : ℝ) - 2) else 1)) =
        ∏ q ∈ treated, (if q ∣ n then (q : ℝ) / ((q : ℝ) - 2) else 1) :=
      prod_congr rfl fun q member => by simp only [(orthogonal q member).dvd_mul_left]
    rw [weights, Nat.cast_mul, mul_inv_rev]
    simp only [div_eq_mul_inv]
    ring
  · simp

private theorem centralUncutStageWeight_insert {treated : Finset ℕ} {p n : ℕ} (fresh : p ∉ treated) :
    centralUncutStageWeight (insert p treated) n =
      if p ^ 2 ∣ n then 0 else centralUncutStageWeight treated n *
        (if p ∣ n then (p : ℝ) / ((p : ℝ) - 2) else 1) := by
  have valid : centralUncutStageAllowed (insert p treated) n ↔
      centralUncutStageAllowed treated n ∧ ¬p ^ 2 ∣ n := by
    simp only [centralUncutStageAllowed, mem_insert]
    constructor
    · rintro ⟨coprime, noSquares⟩
      exact ⟨⟨coprime, fun q member => noSquares q (Or.inr member)⟩, noSquares p (Or.inl rfl)⟩
    · rintro ⟨⟨coprime, noSquares⟩, newAllowed⟩
      exact ⟨coprime, fun q member => member.elim (fun equal => equal.symm ▸ newAllowed) (noSquares q)⟩
  unfold centralUncutStageWeight
  rw [valid, prod_insert fresh]
  by_cases repeated : p ^ 2 ∣ n
  · simp [repeated]
  · by_cases oldAllowed : centralUncutStageAllowed treated n
    · simp [repeated, oldAllowed] <;> ring
    · simp [repeated, oldAllowed]

private theorem centralUncutStageWeight_difference {treated : Finset ℕ} {p n : ℕ}
    (admissible : ∀ q ∈ treated, CentralUncutAdmissible q) (prime : CentralUncutAdmissible p) (fresh : p ∉ treated) :
    centralUncutStageWeight (insert p treated) n = centralUncutStageWeight treated n +
      2 * centralUncutCorrection p * (if p ∣ n then centralUncutStageWeight treated (n / p) else 0) -
      centralUncutCorrection p * (if p^2 ∣ n then centralUncutStageWeight treated (n / p^2) else 0) := by
  have pPositive : (0 : ℝ) < p := Nat.cast_pos.mpr prime.1.pos
  have pmTwo : (2 : ℝ) < p := by exact_mod_cast prime.2.1
  have pmTwoPositive : 0 < (p : ℝ) - 2 := sub_pos.mpr pmTwo
  have multiply {m : ℕ} (hit : p ∣ m) :
      centralUncutStageWeight treated (m / p) = (p : ℝ) * centralUncutStageWeight treated m := by
    have scale := centralUncutStageWeight_mul admissible prime fresh (m / p)
    rw [mul_comm p, Nat.div_mul_cancel hit] at scale
    exact ((eq_div_iff pPositive.ne').mp scale).symm.trans (mul_comm _ _)
  have double {m : ℕ} (hit : p^2 ∣ m) :
      centralUncutStageWeight treated (m / p^2) = (p : ℝ)^2 * centralUncutStageWeight treated m := by
    have scale : centralUncutStageWeight treated (p^2 * (m / p^2)) =
        centralUncutStageWeight treated (m / p^2) / (p : ℝ)^2 := by
      simp only [pow_two, mul_assoc, centralUncutStageWeight_mul admissible prime fresh, div_div]
    rw [mul_comm (p^2), Nat.div_mul_cancel hit] at scale
    exact ((eq_div_iff (pow_ne_zero 2 pPositive.ne')).mp scale).symm.trans (mul_comm _ _)
  rw [centralUncutStageWeight_insert fresh]
  by_cases repeated : p ^ 2 ∣ n
  · have hit : p ∣ n := (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)).trans repeated
    simp only [repeated, hit, ite_true, multiply hit, double repeated, centralUncutCorrection]
    field_simp [pPositive.ne', pmTwoPositive.ne'] <;> ring
  · by_cases hit : p ∣ n
    · simp only [repeated, hit, ite_false, ite_true, multiply hit, mul_zero, sub_zero, centralUncutCorrection]
      field_simp [pPositive.ne', pmTwoPositive.ne'] <;> ring
    · simp [repeated, hit]

private theorem centralUncut_sum_multiples (radius : ℝ) {d : ℕ} (positive : 0 < d) (weight : ℕ → ℝ) :
    (∑ n ∈ Icc 1 ⌊radius⌋₊, if d ∣ n then weight (n / d) else 0) =
      ∑ n ∈ Icc 1 ⌊radius / (d : ℝ)⌋₊, weight n := by
  have castPositive : (0 : ℝ) < d := Nat.cast_pos.mpr positive
  have support : (Icc 1 ⌊radius⌋₊).filter (fun n => d ∣ n) =
      (Icc 1 ⌊radius / (d : ℝ)⌋₊).image (fun n => d * n) := by
    ext n
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨member, m, rfl⟩
      have bounds := mem_Icc.mp member
      have positiveM : 0 < m := by
        cases m with
        | zero => simp at bounds
        | succ m => exact Nat.succ_pos _
      have product := (Nat.le_floor_iff' (Nat.mul_pos positive positiveM).ne').mp bounds.2
      push_cast at product
      exact ⟨m, mem_Icc.mpr ⟨positiveM, Nat.le_floor ((le_div_iff₀ castPositive).mpr (by rwa [mul_comm]))⟩, rfl⟩
    · rintro ⟨m, member, rfl⟩
      have bounds := mem_Icc.mp member
      have quotient := (Nat.le_floor_iff' (Nat.one_le_iff_ne_zero.mp bounds.1)).mp bounds.2
      have product : ((d * m : ℕ) : ℝ) ≤ radius := by
        rw [Nat.cast_mul, mul_comm]
        exact (le_div_iff₀ castPositive).mp quotient
      exact ⟨mem_Icc.mpr ⟨Nat.mul_pos positive bounds.1, Nat.le_floor product⟩, dvd_mul_right _ _⟩
  rw [← sum_filter, support, sum_image (fun _ _ _ _ equal => Nat.eq_of_mul_eq_mul_left positive equal)]
  apply sum_congr rfl
  intro n _
  rw [Nat.mul_comm d, Nat.mul_div_cancel _ positive]

/-- Updating a still-untreated prime acts on the old nonnegative harmonic
sum by the explicit first- and second-power shifts. -/
theorem centralUncutStage_insert {treated : Finset ℕ} {p : ℕ}
    (admissible : ∀ q ∈ treated, CentralUncutAdmissible q) (prime : CentralUncutAdmissible p)
    (fresh : p ∉ treated) (radius : ℝ) :
    centralUncutStageHarmonic (insert p treated) radius = centralUncutStageHarmonic treated radius +
      centralUncutCorrection p * (2 * centralUncutStageHarmonic treated (radius / (p : ℝ)) -
        centralUncutStageHarmonic treated (radius / (p : ℝ)^2)) := by
  unfold centralUncutStageHarmonic
  simp_rw [centralUncutStageWeight_difference admissible prime fresh]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    centralUncut_sum_multiples _ prime.1.pos, centralUncut_sum_multiples _ (pow_pos prime.1.pos 2), Nat.cast_pow]
  ring

#print axioms centralUncutStage_insert

end

end UnifiedSievePilot
