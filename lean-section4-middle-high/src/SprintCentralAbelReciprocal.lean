import ChenSections.MiddleRevisedReciprocalTail
import SprintSecantReciprocalCorrection

namespace UnifiedSievePilot

open ChenSections.MiddleRevised Filter Real Set
open scoped Topology

noncomputable section

/-- The half-weight used by an ordinary outer mark on an open-lower prime interval. -/
def centralOpenReciprocalMass (left right : ℝ) : ℝ :=
  ∑ prime ∈ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime,
    1 / (2 * ((prime : ℝ) - 1))

/-- The same physical weight, including any prime at the left endpoint. -/
def centralClosedReciprocalMass (left right : ℝ) : ℝ :=
  ∑ prime ∈ (Finset.Icc ⌈left⌉₊ ⌊right⌋₊).filter Nat.Prime,
    1 / (2 * ((prime : ℝ) - 1))

theorem centralOpenReciprocalMass_le {cutoff left right harmonicFee : ℝ}
    (cutoffLarge : 1 < cutoff) (lower : cutoff ≤ left) (ordered : left ≤ right)
    (harmonic : reciprocalPrimeMass left right ≤ log (log right) - log (log left) + harmonicFee) :
    centralOpenReciprocalMass left right ≤
      (log (log right) - log (log left)) / 2 + (harmonicFee + 1 / (cutoff - 1)) / 2 := by
  have leftLarge := cutoffLarge.trans_le lower
  have floorPositive : 0 < ⌊left⌋₊ := by
    exact (Nat.le_floor_iff (by positivity : 0 ≤ left)).2 (by simpa using leftLarge.le)
  have raw := highSquareGross_oneOverSub_le_oneOver (weight := fun _ => (1 : ℝ))
    floorPositive (Nat.floor_mono ordered) (fun _ _ => le_rfl)
  have floorBelow : cutoff - 1 ≤ (⌊left⌋₊ : ℝ) := by
    linarith only [lower, Nat.lt_floor_add_one left]
  have denominatorFee : 1 / (⌊left⌋₊ : ℝ) ≤ 1 / (cutoff - 1) :=
    div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr cutoffLarge) floorBelow
  have scaled : centralOpenReciprocalMass left right =
      (∑ prime ∈ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime,
        1 / ((prime : ℝ) - 1)) / 2 := by
    unfold centralOpenReciprocalMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro prime _
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  unfold reciprocalPrimeMass at harmonic
  rw [scaled]
  linarith only [raw, denominatorFee, harmonic]

theorem centralOpenReciprocalMass_le_twoThirds {cutoff left right harmonicFee : ℝ}
    (cutoffLarge : 2 ≤ cutoff) (lower : cutoff ≤ left) (ordered : left ≤ right)
    (harmonic : reciprocalPrimeMass left right ≤ log (log right) - log (log left) + harmonicFee) :
    centralOpenReciprocalMass left right ≤
      (log (log right) - log (log left)) / 2 + (harmonicFee + (2 / 3) * (1 / (cutoff - 1))) / 2 := by
  have leftLarge := cutoffLarge.trans lower
  have floorEnough : 2 ≤ ⌊left⌋₊ :=
    (Nat.le_floor_iff (by positivity : 0 ≤ left)).2 (by simpa using leftLarge)
  have raw := ordinaryGross_oneOverSub_le_oneOver_twoThirds floorEnough (Nat.floor_mono ordered)
  have floorBelow : cutoff - 1 ≤ (⌊left⌋₊ : ℝ) := by
    linarith only [lower, Nat.lt_floor_add_one left]
  have denominatorFee : 1 / (⌊left⌋₊ : ℝ) ≤ 1 / (cutoff - 1) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith only [cutoffLarge]) floorBelow
  have scaled : centralOpenReciprocalMass left right =
      (∑ prime ∈ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime,
        1 / ((prime : ℝ) - 1)) / 2 := by
    unfold centralOpenReciprocalMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro prime _
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  unfold reciprocalPrimeMass at harmonic
  rw [scaled]
  linarith only [raw, denominatorFee, harmonic]

private theorem centralOpenReciprocalMass_eventuallyEq_closed {left : ℝ}
    (leftPositive : 0 < left) (right : ℝ) :
    (fun x => centralOpenReciprocalMass x right) =ᶠ[𝓝[<] left]
      fun _ => centralClosedReciprocalMass left right := by
  have ceilClose : (⌈left⌉₊ : ℝ) - 1 < left := by
    linarith only [Nat.ceil_lt_add_one leftPositive.le]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ceilClose),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds leftPositive)] with x xLt xClose xPositive
  change x < left at xLt
  change (⌈left⌉₊ : ℝ) - 1 < x at xClose
  change 0 < x at xPositive
  have lowerEq (prime : ℕ) : ⌊x⌋₊ < prime ↔ ⌈left⌉₊ ≤ prime := by
    rw [Nat.floor_lt xPositive.le]
    constructor
    · intro xLtPrime
      by_contra! primeLtCeil
      have : (prime : ℝ) + 1 ≤ (⌈left⌉₊ : ℝ) := by
        exact_mod_cast (Nat.succ_le_iff.mpr primeLtCeil)
      linarith only [this, xLtPrime, xClose]
    · intro ceilLePrime
      exact xLt.trans_le ((Nat.le_ceil left).trans (by exact_mod_cast ceilLePrime))
  unfold centralOpenReciprocalMass centralClosedReciprocalMass
  apply Finset.sum_congr
  · ext prime
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, lowerEq]
  · intro prime _
    rfl

/-- Passing to a closed suffix preserves any uniform logarithmic fee, including
when its left endpoint equals a prime. -/
theorem centralClosedReciprocalMass_le_of_open {cutoff left right fee : ℝ}
    (cutoffLarge : 1 < cutoff) (aboveCutoff : cutoff < left) (ordered : left ≤ right)
    (openBound : ∀ x ∈ Icc cutoff right,
      centralOpenReciprocalMass x right ≤ (log (log right) - log (log x)) / 2 + fee) :
    centralClosedReciprocalMass left right ≤ (log (log right) - log (log left)) / 2 + fee := by
  have leftLarge := cutoffLarge.trans aboveCutoff
  have baseline : ContinuousAt (fun x => (log (log right) - log (log x)) / 2 + fee) left :=
    ((continuousAt_const.sub ((continuousAt_log (log_pos leftLarge).ne').comp
      (continuousAt_log (by positivity)))).div_const _).add continuousAt_const
  have tends : Tendsto (fun x => (log (log right) - log (log x)) / 2 + fee) (𝓝[<] left)
      (𝓝 ((log (log right) - log (log left)) / 2 + fee)) :=
    baseline.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto tends
  filter_upwards [centralOpenReciprocalMass_eventuallyEq_closed (by positivity : 0 < left) right,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds aboveCutoff)] with x equal xLt xAbove
  rw [← equal]
  have xLeRight := (le_of_lt xLt).trans ordered
  exact openBound x ⟨le_of_lt xAbove, xLeRight⟩

theorem centralClosedReciprocalMass_le {cutoff left right harmonicFee : ℝ}
    (cutoffLarge : 1 < cutoff) (aboveCutoff : cutoff < left) (ordered : left ≤ right)
    (harmonic : ∀ x ∈ Icc cutoff right,
      reciprocalPrimeMass x right ≤ log (log right) - log (log x) + harmonicFee) :
    centralClosedReciprocalMass left right ≤
      (log (log right) - log (log left)) / 2 + (harmonicFee + 1 / (cutoff - 1)) / 2 :=
  centralClosedReciprocalMass_le_of_open cutoffLarge aboveCutoff ordered
    (fun x member => centralOpenReciprocalMass_le cutoffLarge member.1 member.2 (harmonic x member))

#print axioms reciprocalPrimeMass_signed_defect
#print axioms centralOpenReciprocalMass_le
#print axioms centralClosedReciprocalMass_le
#print axioms centralOpenReciprocalMass_le_twoThirds

end
end UnifiedSievePilot
