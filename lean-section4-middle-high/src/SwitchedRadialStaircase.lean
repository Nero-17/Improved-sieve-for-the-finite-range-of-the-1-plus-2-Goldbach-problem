import SwitchedRadialPrefix
import SwitchedRadialTailCaps

namespace UnifiedSievePilot

open Finset Real

def switchedRadialRefundNodes : Finset ℕ := {127, 211, 331, 701, 1823, 9234, 18468, 36936, 147744, 590976}

def switchedRadialRefundTicks : ℕ → ℕ
  | 127 => 12872158100000
  | 211 => 4958565300000
  | 331 => 5920298500000
  | 701 => 4190478700000
  | 1823 => 3237926000000
  | 9234 => 1394906700000
  | 18468 => 781367900000
  | 36936 => 508600400000
  | 147744 => 552370200000
  | 590976 => 215129400000
  | _ => 0

/-- Compressed upper envelope of the actual reciprocal-prime prefix, with
ten explicitly paid negative atoms. -/
theorem switchedRadial_truePrefix_envelope_at
    {x : ℝ} (fromStart : 77 ≤ x)
    (tail : 4617 ≤ x → switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
      (switchedRadialFiniteTailHeight x : ℝ) / switchedRadialTick) :
    switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
      ((296423801300000 : ℝ) / switchedRadialTick) -
        ∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x),
          (switchedRadialRefundTicks n : ℝ) / switchedRadialTick := by
  have nonnegative : 0 ≤ x := by linarith
  by_cases next0 : x < 127
  · have step00 : ¬ ((127 : ℝ) ≤ x) := by linarith only [next0]
    have step10 : ¬ ((211 : ℝ) ≤ x) := by linarith only [next0]
    have step20 : ¬ ((331 : ℝ) ≤ x) := by linarith only [next0]
    have step30 : ¬ ((701 : ℝ) ≤ x) := by linarith only [next0]
    have step40 : ¬ ((1823 : ℝ) ≤ x) := by linarith only [next0]
    have step50 : ¬ ((9234 : ℝ) ≤ x) := by linarith only [next0]
    have step60 : ¬ ((18468 : ℝ) ≤ x) := by linarith only [next0]
    have step70 : ¬ ((36936 : ℝ) ≤ x) := by linarith only [next0]
    have step80 : ¬ ((147744 : ℝ) ≤ x) := by linarith only [next0]
    have step90 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next0]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2964238013 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step00, step10, step20, step30, step40, step50, step60, step70, step80, step90]
    rw [total]
    have floor0 : ⌊x⌋₊ < (127 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step00)
    have floor1 : ⌊x⌋₊ < (211 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step10)
    have floor2 : ⌊x⌋₊ < (331 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step20)
    have floor3 : ⌊x⌋₊ < (701 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step30)
    have floor4 : ⌊x⌋₊ < (1823 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step40)
    have finite : x ≤ 4617 := by linarith only [next0]
    have check := switchedRadialFinitePrefix_height fromStart finite
    norm_num [switchedRadialFiniteHeight, switchedRadialTick, floor0, floor1, floor2, floor3, floor4] at check ⊢
    exact check
  by_cases next1 : x < 211
  · have step01 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 127).trans (le_of_not_gt next0)
    have step11 : ¬ ((211 : ℝ) ≤ x) := by linarith only [next1]
    have step21 : ¬ ((331 : ℝ) ≤ x) := by linarith only [next1]
    have step31 : ¬ ((701 : ℝ) ≤ x) := by linarith only [next1]
    have step41 : ¬ ((1823 : ℝ) ≤ x) := by linarith only [next1]
    have step51 : ¬ ((9234 : ℝ) ≤ x) := by linarith only [next1]
    have step61 : ¬ ((18468 : ℝ) ≤ x) := by linarith only [next1]
    have step71 : ¬ ((36936 : ℝ) ≤ x) := by linarith only [next1]
    have step81 : ¬ ((147744 : ℝ) ≤ x) := by linarith only [next1]
    have step91 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next1]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2835516432 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step01, step11, step21, step31, step41, step51, step61, step71, step81, step91]
    rw [total]
    have floor0 : (127 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step01
    have floor1 : ⌊x⌋₊ < (211 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step11)
    have floor2 : ⌊x⌋₊ < (331 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step21)
    have floor3 : ⌊x⌋₊ < (701 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step31)
    have floor4 : ⌊x⌋₊ < (1823 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step41)
    have finite : x ≤ 4617 := by linarith only [next1]
    have check := switchedRadialFinitePrefix_height fromStart finite
    norm_num [switchedRadialFiniteHeight, switchedRadialTick, not_lt_of_ge floor0, floor1, floor2, floor3, floor4] at check ⊢
    exact check
  by_cases next2 : x < 331
  · have step02 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 211).trans (le_of_not_gt next1)
    have step12 : ((211 : ℝ) ≤ x) := by exact (by norm_num : (211 : ℝ) ≤ 211).trans (le_of_not_gt next1)
    have step22 : ¬ ((331 : ℝ) ≤ x) := by linarith only [next2]
    have step32 : ¬ ((701 : ℝ) ≤ x) := by linarith only [next2]
    have step42 : ¬ ((1823 : ℝ) ≤ x) := by linarith only [next2]
    have step52 : ¬ ((9234 : ℝ) ≤ x) := by linarith only [next2]
    have step62 : ¬ ((18468 : ℝ) ≤ x) := by linarith only [next2]
    have step72 : ¬ ((36936 : ℝ) ≤ x) := by linarith only [next2]
    have step82 : ¬ ((147744 : ℝ) ≤ x) := by linarith only [next2]
    have step92 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next2]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2785930779 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step02, step12, step22, step32, step42, step52, step62, step72, step82, step92]
    rw [total]
    have floor0 : (127 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step02
    have floor1 : (211 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step12
    have floor2 : ⌊x⌋₊ < (331 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step22)
    have floor3 : ⌊x⌋₊ < (701 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step32)
    have floor4 : ⌊x⌋₊ < (1823 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step42)
    have finite : x ≤ 4617 := by linarith only [next2]
    have check := switchedRadialFinitePrefix_height fromStart finite
    norm_num [switchedRadialFiniteHeight, switchedRadialTick, not_lt_of_ge floor0, not_lt_of_ge floor1, floor2, floor3, floor4] at check ⊢
    exact check
  by_cases next3 : x < 701
  · have step03 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 331).trans (le_of_not_gt next2)
    have step13 : ((211 : ℝ) ≤ x) := by exact (by norm_num : (211 : ℝ) ≤ 331).trans (le_of_not_gt next2)
    have step23 : ((331 : ℝ) ≤ x) := by exact (by norm_num : (331 : ℝ) ≤ 331).trans (le_of_not_gt next2)
    have step33 : ¬ ((701 : ℝ) ≤ x) := by linarith only [next3]
    have step43 : ¬ ((1823 : ℝ) ≤ x) := by linarith only [next3]
    have step53 : ¬ ((9234 : ℝ) ≤ x) := by linarith only [next3]
    have step63 : ¬ ((18468 : ℝ) ≤ x) := by linarith only [next3]
    have step73 : ¬ ((36936 : ℝ) ≤ x) := by linarith only [next3]
    have step83 : ¬ ((147744 : ℝ) ≤ x) := by linarith only [next3]
    have step93 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next3]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2726727794 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step03, step13, step23, step33, step43, step53, step63, step73, step83, step93]
    rw [total]
    have floor0 : (127 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step03
    have floor1 : (211 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step13
    have floor2 : (331 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step23
    have floor3 : ⌊x⌋₊ < (701 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step33)
    have floor4 : ⌊x⌋₊ < (1823 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step43)
    have finite : x ≤ 4617 := by linarith only [next3]
    have check := switchedRadialFinitePrefix_height fromStart finite
    norm_num [switchedRadialFiniteHeight, switchedRadialTick, not_lt_of_ge floor0, not_lt_of_ge floor1, not_lt_of_ge floor2, floor3, floor4] at check ⊢
    exact check
  by_cases next4 : x < 1823
  · have step04 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 701).trans (le_of_not_gt next3)
    have step14 : ((211 : ℝ) ≤ x) := by exact (by norm_num : (211 : ℝ) ≤ 701).trans (le_of_not_gt next3)
    have step24 : ((331 : ℝ) ≤ x) := by exact (by norm_num : (331 : ℝ) ≤ 701).trans (le_of_not_gt next3)
    have step34 : ((701 : ℝ) ≤ x) := by exact (by norm_num : (701 : ℝ) ≤ 701).trans (le_of_not_gt next3)
    have step44 : ¬ ((1823 : ℝ) ≤ x) := by linarith only [next4]
    have step54 : ¬ ((9234 : ℝ) ≤ x) := by linarith only [next4]
    have step64 : ¬ ((18468 : ℝ) ≤ x) := by linarith only [next4]
    have step74 : ¬ ((36936 : ℝ) ≤ x) := by linarith only [next4]
    have step84 : ¬ ((147744 : ℝ) ≤ x) := by linarith only [next4]
    have step94 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next4]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2684823007 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step04, step14, step24, step34, step44, step54, step64, step74, step84, step94]
    rw [total]
    have floor0 : (127 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step04
    have floor1 : (211 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step14
    have floor2 : (331 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step24
    have floor3 : (701 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step34
    have floor4 : ⌊x⌋₊ < (1823 : ℕ) := (Nat.floor_lt nonnegative).mpr (lt_of_not_ge step44)
    have finite : x ≤ 4617 := by linarith only [next4]
    have check := switchedRadialFinitePrefix_height fromStart finite
    norm_num [switchedRadialFiniteHeight, switchedRadialTick, not_lt_of_ge floor0, not_lt_of_ge floor1, not_lt_of_ge floor2, not_lt_of_ge floor3, floor4] at check ⊢
    exact check
  by_cases next5 : x < 9234
  · have step05 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 1823).trans (le_of_not_gt next4)
    have step15 : ((211 : ℝ) ≤ x) := by exact (by norm_num : (211 : ℝ) ≤ 1823).trans (le_of_not_gt next4)
    have step25 : ((331 : ℝ) ≤ x) := by exact (by norm_num : (331 : ℝ) ≤ 1823).trans (le_of_not_gt next4)
    have step35 : ((701 : ℝ) ≤ x) := by exact (by norm_num : (701 : ℝ) ≤ 1823).trans (le_of_not_gt next4)
    have step45 : ((1823 : ℝ) ≤ x) := by exact (by norm_num : (1823 : ℝ) ≤ 1823).trans (le_of_not_gt next4)
    have step55 : ¬ ((9234 : ℝ) ≤ x) := by linarith only [next5]
    have step65 : ¬ ((18468 : ℝ) ≤ x) := by linarith only [next5]
    have step75 : ¬ ((36936 : ℝ) ≤ x) := by linarith only [next5]
    have step85 : ¬ ((147744 : ℝ) ≤ x) := by linarith only [next5]
    have step95 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next5]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2652443747 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step05, step15, step25, step35, step45, step55, step65, step75, step85, step95]
    rw [total]
    have floor0 : (127 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step05
    have floor1 : (211 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step15
    have floor2 : (331 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step25
    have floor3 : (701 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step35
    have floor4 : (1823 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr step45
    by_cases finite : x ≤ 4617
    · have check := switchedRadialFinitePrefix_height fromStart finite
      norm_num [switchedRadialFiniteHeight, switchedRadialTick, not_lt_of_ge floor0, not_lt_of_ge floor1, not_lt_of_ge floor2, not_lt_of_ge floor3, not_lt_of_ge floor4] at check ⊢
      exact check
    · have check := tail (le_of_not_ge finite)
      norm_num [switchedRadialFiniteTailHeight, next5, switchedRadialTick] at check ⊢
      exact check
  by_cases next6 : x < 18468
  · have step06 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 9234).trans (le_of_not_gt next5)
    have step16 : ((211 : ℝ) ≤ x) := by exact (by norm_num : (211 : ℝ) ≤ 9234).trans (le_of_not_gt next5)
    have step26 : ((331 : ℝ) ≤ x) := by exact (by norm_num : (331 : ℝ) ≤ 9234).trans (le_of_not_gt next5)
    have step36 : ((701 : ℝ) ≤ x) := by exact (by norm_num : (701 : ℝ) ≤ 9234).trans (le_of_not_gt next5)
    have step46 : ((1823 : ℝ) ≤ x) := by exact (by norm_num : (1823 : ℝ) ≤ 9234).trans (le_of_not_gt next5)
    have step56 : ((9234 : ℝ) ≤ x) := by exact (by norm_num : (9234 : ℝ) ≤ 9234).trans (le_of_not_gt next5)
    have step66 : ¬ ((18468 : ℝ) ≤ x) := by linarith only [next6]
    have step76 : ¬ ((36936 : ℝ) ≤ x) := by linarith only [next6]
    have step86 : ¬ ((147744 : ℝ) ≤ x) := by linarith only [next6]
    have step96 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next6]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2638494680 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step06, step16, step26, step36, step46, step56, step66, step76, step86, step96]
    rw [total]
    have check := tail (by linarith only [step56])
    norm_num [switchedRadialFiniteTailHeight, next5, next6, switchedRadialTick] at check ⊢
    exact check
  by_cases next7 : x < 36936
  · have step07 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 18468).trans (le_of_not_gt next6)
    have step17 : ((211 : ℝ) ≤ x) := by exact (by norm_num : (211 : ℝ) ≤ 18468).trans (le_of_not_gt next6)
    have step27 : ((331 : ℝ) ≤ x) := by exact (by norm_num : (331 : ℝ) ≤ 18468).trans (le_of_not_gt next6)
    have step37 : ((701 : ℝ) ≤ x) := by exact (by norm_num : (701 : ℝ) ≤ 18468).trans (le_of_not_gt next6)
    have step47 : ((1823 : ℝ) ≤ x) := by exact (by norm_num : (1823 : ℝ) ≤ 18468).trans (le_of_not_gt next6)
    have step57 : ((9234 : ℝ) ≤ x) := by exact (by norm_num : (9234 : ℝ) ≤ 18468).trans (le_of_not_gt next6)
    have step67 : ((18468 : ℝ) ≤ x) := by exact (by norm_num : (18468 : ℝ) ≤ 18468).trans (le_of_not_gt next6)
    have step77 : ¬ ((36936 : ℝ) ≤ x) := by linarith only [next7]
    have step87 : ¬ ((147744 : ℝ) ≤ x) := by linarith only [next7]
    have step97 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next7]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2630681001 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step07, step17, step27, step37, step47, step57, step67, step77, step87, step97]
    rw [total]
    have check := tail (by linarith only [step67])
    norm_num [switchedRadialFiniteTailHeight, next5, next6, next7, switchedRadialTick] at check ⊢
    exact check
  by_cases next8 : x < 147744
  · have step08 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 36936).trans (le_of_not_gt next7)
    have step18 : ((211 : ℝ) ≤ x) := by exact (by norm_num : (211 : ℝ) ≤ 36936).trans (le_of_not_gt next7)
    have step28 : ((331 : ℝ) ≤ x) := by exact (by norm_num : (331 : ℝ) ≤ 36936).trans (le_of_not_gt next7)
    have step38 : ((701 : ℝ) ≤ x) := by exact (by norm_num : (701 : ℝ) ≤ 36936).trans (le_of_not_gt next7)
    have step48 : ((1823 : ℝ) ≤ x) := by exact (by norm_num : (1823 : ℝ) ≤ 36936).trans (le_of_not_gt next7)
    have step58 : ((9234 : ℝ) ≤ x) := by exact (by norm_num : (9234 : ℝ) ≤ 36936).trans (le_of_not_gt next7)
    have step68 : ((18468 : ℝ) ≤ x) := by exact (by norm_num : (18468 : ℝ) ≤ 36936).trans (le_of_not_gt next7)
    have step78 : ((36936 : ℝ) ≤ x) := by exact (by norm_num : (36936 : ℝ) ≤ 36936).trans (le_of_not_gt next7)
    have step88 : ¬ ((147744 : ℝ) ≤ x) := by linarith only [next8]
    have step98 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next8]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2625594997 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step08, step18, step28, step38, step48, step58, step68, step78, step88, step98]
    rw [total]
    have check := tail (by linarith only [step78])
    norm_num [switchedRadialFiniteTailHeight, next5, next6, next7, next8, switchedRadialTick] at check ⊢
    exact check
  by_cases next9 : x < 590976
  · have step09 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 147744).trans (le_of_not_gt next8)
    have step19 : ((211 : ℝ) ≤ x) := by exact (by norm_num : (211 : ℝ) ≤ 147744).trans (le_of_not_gt next8)
    have step29 : ((331 : ℝ) ≤ x) := by exact (by norm_num : (331 : ℝ) ≤ 147744).trans (le_of_not_gt next8)
    have step39 : ((701 : ℝ) ≤ x) := by exact (by norm_num : (701 : ℝ) ≤ 147744).trans (le_of_not_gt next8)
    have step49 : ((1823 : ℝ) ≤ x) := by exact (by norm_num : (1823 : ℝ) ≤ 147744).trans (le_of_not_gt next8)
    have step59 : ((9234 : ℝ) ≤ x) := by exact (by norm_num : (9234 : ℝ) ≤ 147744).trans (le_of_not_gt next8)
    have step69 : ((18468 : ℝ) ≤ x) := by exact (by norm_num : (18468 : ℝ) ≤ 147744).trans (le_of_not_gt next8)
    have step79 : ((36936 : ℝ) ≤ x) := by exact (by norm_num : (36936 : ℝ) ≤ 147744).trans (le_of_not_gt next8)
    have step89 : ((147744 : ℝ) ≤ x) := by exact (by norm_num : (147744 : ℝ) ≤ 147744).trans (le_of_not_gt next8)
    have step99 : ¬ ((590976 : ℝ) ≤ x) := by linarith only [next9]
    have total :
        ((296423801300000 : ℝ) / switchedRadialTick) -
          (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2620071295 := by
      norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step09, step19, step29, step39, step49, step59, step69, step79, step89, step99]
    rw [total]
    have check := tail (by linarith only [step89])
    norm_num [switchedRadialFiniteTailHeight, next5, next6, next7, next8, next9, switchedRadialTick] at check ⊢
    exact check
  have step010 : ((127 : ℝ) ≤ x) := by exact (by norm_num : (127 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have step110 : ((211 : ℝ) ≤ x) := by exact (by norm_num : (211 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have step210 : ((331 : ℝ) ≤ x) := by exact (by norm_num : (331 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have step310 : ((701 : ℝ) ≤ x) := by exact (by norm_num : (701 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have step410 : ((1823 : ℝ) ≤ x) := by exact (by norm_num : (1823 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have step510 : ((9234 : ℝ) ≤ x) := by exact (by norm_num : (9234 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have step610 : ((18468 : ℝ) ≤ x) := by exact (by norm_num : (18468 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have step710 : ((36936 : ℝ) ≤ x) := by exact (by norm_num : (36936 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have step810 : ((147744 : ℝ) ≤ x) := by exact (by norm_num : (147744 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have step910 : ((590976 : ℝ) ≤ x) := by exact (by norm_num : (590976 : ℝ) ≤ 590976).trans (le_of_not_gt next9)
  have total :
      ((296423801300000 : ℝ) / switchedRadialTick) -
        (∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x), (switchedRadialRefundTicks n : ℝ) / switchedRadialTick) = 0.2617920001 := by
    norm_num [switchedRadialRefundNodes, switchedRadialRefundTicks, switchedRadialTick, Finset.sum_filter, Finset.sum_insert, Finset.sum_singleton, step010, step110, step210, step310, step410, step510, step610, step710, step810, step910]
  rw [total]
  have check := tail (by linarith only [step910])
  norm_num [switchedRadialFiniteTailHeight, next5, next6, next7, next8, next9, switchedRadialTick] at check ⊢
  exact check

theorem switchedRadial_analyticHeight_le_finiteTailHeight {x : ℝ} (above : 4617 ≤ x) :
    switchedRadialAnalyticHeight x ≤ (switchedRadialFiniteTailHeight x : ℝ) / switchedRadialTick := by
  have estimates := switchedRadialAnalyticHeight_pilot (x := x)
  unfold switchedRadialFiniteTailHeight
  split_ifs with first second third fourth fifth
  · convert estimates.1 above using 1 <;> norm_num [switchedRadialTick]
  · convert estimates.2.1 (le_of_not_gt first) using 1 <;> norm_num [switchedRadialTick]
  · convert estimates.2.2.1 (le_of_not_gt second) using 1 <;> norm_num [switchedRadialTick]
  · convert estimates.2.2.2.1 (le_of_not_gt third) using 1 <;> norm_num [switchedRadialTick]
  · convert estimates.2.2.2.2.1 (le_of_not_gt fourth) using 1 <;> norm_num [switchedRadialTick]
  · convert estimates.2.2.2.2.2 (le_of_not_gt fifth) using 1 <;> norm_num [switchedRadialTick]

theorem switchedRadial_truePrefix_envelope
    (analyticTail : ∀ x : ℝ, 4617 ≤ x →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤ switchedRadialAnalyticHeight x)
    {x : ℝ} (fromStart : 77 ≤ x) :
    switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
      ((296423801300000 : ℝ) / switchedRadialTick) -
        ∑ n ∈ switchedRadialRefundNodes.filter (fun n : ℕ => (n : ℝ) ≤ x),
          (switchedRadialRefundTicks n : ℝ) / switchedRadialTick :=
  switchedRadial_truePrefix_envelope_at fromStart fun above =>
    (analyticTail x above).trans (switchedRadial_analyticHeight_le_finiteTailHeight above)

#print axioms switchedRadial_truePrefix_envelope

end UnifiedSievePilot
