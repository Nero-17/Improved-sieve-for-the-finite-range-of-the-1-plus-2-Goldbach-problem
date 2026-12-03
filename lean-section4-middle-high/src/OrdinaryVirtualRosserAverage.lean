import OrdinaryVirtualRosserWeights
import OrdinaryProgressionSum

namespace UnifiedSievePilot

open Finset MeasureTheory Set Real
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical

noncomputable section

def ordinaryPilotTail (N : ℕ) : Finset ℕ :=
  (rootPrimes (ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (N : ℝ))))).toFinset

theorem ordinaryPilotTail_eq_physical {N : ℕ} (positive : 0 < N)
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100) :
    ordinaryPilotTail N = ordinaryPrimePrefix ⌊exp ((3 / 32 : ℝ) * log (N : ℝ))⌋₊ := by
  let cutoff := exp ((3 / 32 : ℝ) * log (N : ℝ))
  have limits := ordinaryPilot_primeCutoff left right
  have notPrime : cutoff ≠ 79 := ordinaryPrimeCutoff_ne_prime positive (by decide : Nat.Prime 79)
  unfold ordinaryPilotTail
  rw [rootPrimes_toFinset_eq_ordinaryPrimePrefix, ordinaryPilot_realPrefix limits.1 limits.2]
  change ordinaryPrimePrefix (ordinaryPilotRootCap cutoff) =
    if cutoff < 79 then ordinaryPrimePrefix 73 else ordinaryPrimePrefix 79
  unfold ordinaryPilotRootCap
  by_cases below : cutoff < 79
  · simp only [ite_eq_left below, ite_eq_left below.le]
  · have above : ¬cutoff ≤ 79 := fun atMost => notPrime (le_antisymm atMost (le_of_not_gt below))
    simp only [ite_eq_right below, ite_eq_right above]

theorem ordinaryPilotTail_prime {N p : ℕ} (member : p ∈ ordinaryPilotTail N) :
    7 < p ∧ p.Prime :=
  of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp member)).2

theorem ordinaryPilotHead_prime {p : ℕ} (member : p ∈ ordinarySpectrumHead) :
    p.Prime ∧ 2 < p ∧ p ≤ 7 := by
  simp only [ordinarySpectrumHead, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl <;> decide

private theorem ordinaryPilotHeadTail_disjoint (N : ℕ) :
    Disjoint ordinarySpectrumHead (ordinaryPilotTail N) := by
  rw [Finset.disjoint_left]
  intro p head tail
  exact (not_lt_of_ge (ordinaryPilotHead_prime head).2.2) (ordinaryPilotTail_prime tail).1

private theorem ordinaryRosser_sign_pow (degree : ℕ) :
    (-1 : ℝ)^degree = if degree % 2 = 0 then 1 else -1 := by
  induction degree with
  | zero => norm_num
  | succ degree ih =>
    rw [pow_succ, ih]
    by_cases even : degree % 2 = 0
    · have later : (degree + 1) % 2 ≠ 0 := by omega
      simp [even, later]
    · have later : (degree + 1) % 2 = 0 := by omega
      simp [even, later]

def ordinaryVirtualRosserAveragedWeight (N complement : ℕ) (active : Finset ℕ)
    (parity : OrdinaryParity) (level : ℝ) : ℝ :=
  (∏ p ∈ ordinarySpectrumHead, (1 - ordinaryVirtualHit active complement p)) *
    ∫ sample, (match parity with
      | .lower => (rosserMass (ordinaryVirtualHit active complement)
          (actualLabelPass (ordinaryPhysicalLabel (log (N : ℝ)) (sieveSample (ordinaryPilotTail N) sample)) level)
          ((ordinaryPilotTail N).sort (· ≥ ·)) []).2
      | .upper => (rosserMass (ordinaryVirtualHit active complement)
          (actualLabelPass (ordinaryPhysicalLabel (log (N : ℝ)) (sieveSample (ordinaryPilotTail N) sample)) level)
          ((ordinaryPilotTail N).sort (· ≥ ·)) []).1) ∂uniformLabelDraws (ordinaryPilotTail N)

private theorem ordinaryVirtualRosserTail_average_eq {N : ℕ} (positive : 0 < N)
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (density : ℕ → ℝ) (parity : OrdinaryParity) (level : ℝ) :
    let length := log (N : ℝ)
    let tail := ordinaryPilotTail N
    let μ := uniformLabelDraws tail
    (∫ sample, (match parity with
      | .lower => (rosserMass density (actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) level)
          (tail.sort (· ≥ ·)) []).2
      | .upper => (rosserMass density (actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) level)
          (tail.sort (· ≥ ·)) []).1) ∂μ) =
    ∑ d ∈ tail.powerset, μ.real {sample | ordinaryRosserPasses parity
      (fun p => ordinaryPhysicalLabel length (sieveSample tail sample) p / length) (level / length)
      (d.sort (· ≥ ·))} * ∏ p ∈ d, -density p := by
  dsimp only
  let length := log (N : ℝ)
  let tail := ordinaryPilotTail N
  let μ := uniformLabelDraws tail
  let value (word : List ℕ) := (word.map density).prod
  let signed (word : List ℕ) := ordinaryWordSign word * value word
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [left]
  have tailEq := ordinaryPilotTail_eq_physical positive left right
  have pointwise (sample : ↥tail → ℝ) :
      (match parity with
        | .lower => (rosserMass density (actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) level)
            (tail.sort (· ≥ ·)) []).2
        | .upper => (rosserMass density (actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) level)
            (tail.sort (· ≥ ·)) []).1) =
      ∑ word ∈ ordinaryPhysicalDivisors length,
        ({s : ↥tail → ℝ | ordinaryRosserPasses parity
          (fun p => ordinaryPhysicalLabel length (sieveSample tail s) p / length) (level / length) word}).indicator
          (fun _ => signed word) sample := by
    have expansion := ordinaryRosserMass_eq_physicalWordSum parity (level := level) lengthPositive
      (sieveSample tail sample) density
    change tail = _ at tailEq
    rw [← tailEq] at expansion
    refine expansion.trans ?_
    unfold ordinaryRosserSum
    apply sum_congr rfl
    intro word _
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, signed, ordinaryWordSign, value]
    split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all μ pointwise)]
  have averaged := (ordinaryWeightedAcceptance_integral tail parity length (level / length)
    (ordinaryPhysicalDivisors length) id signed).2
  simp only [id_eq] at averaged
  refine averaged.trans ?_
  have divisors := ordinaryPilotPhysicalDivisors_eq positive left right
  change ordinaryPhysicalDivisors length = tail.powerset.image (fun d => d.sort (· ≥ ·)) at divisors
  rw [divisors, Finset.sum_image]
  · apply sum_congr rfl
    intro d _
    congr 1
    unfold signed ordinaryWordSign value
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _)]
    have same : (d.sort (· ≥ ·)).toFinset = d := by
      ext p
      exact List.mem_toFinset.trans (Finset.mem_sort _)
    rw [same]
    have signs : (∏ p ∈ d, -density p) = (-1 : ℝ)^d.card * ∏ p ∈ d, density p := by
      calc
        _ = ∏ p ∈ d, (-1 : ℝ) * density p := prod_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [prod_mul_distrib, prod_const]
    rw [signs, Finset.length_sort, ordinaryRosser_sign_pow]
  · intro a _ b _ same
    ext p
    exact (Finset.mem_sort _).symm.trans ((congrArg (p ∈ ·) same).to_iff.trans (Finset.mem_sort _))

/-- The physical averaged Rosser weight with virtual missing coordinates
is represented by the original full head-and-tail coefficient table. -/
theorem ordinaryVirtualRosserAveragedWeight_eq {N : ℕ} (positive : 0 < N)
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (complement : ℕ) (active : Finset ℕ) (parity : OrdinaryParity) (level : ℝ) :
    let length := log (N : ℝ)
    let tail := ordinaryPilotTail N
    let eligible := ordinarySpectrumHead ∪ tail
    ordinaryVirtualRosserAveragedWeight N complement active parity level =
      ∑ d ∈ eligible.powerset, ordinaryCRTAvgCoefficient tail parity length (level / length) d *
        (((modulus (d ∩ active)).totient : ℝ) *
          if modulus (d ∩ active) ∣ complement then (1 : ℝ) else 0) := by
  dsimp only
  let length := log (N : ℝ)
  let tail := ordinaryPilotTail N
  let density := ordinaryVirtualHit active complement
  let event := ordinaryCRTDrawEvent tail parity length (level / length)
  let μ := uniformLabelDraws tail
  let eligible := ordinarySpectrumHead ∪ tail
  have separates : Disjoint ordinarySpectrumHead tail := ordinaryPilotHeadTail_disjoint N
  have expanded :
      (∑ d ∈ eligible.powerset, ordinaryCRTAvgCoefficient tail parity length (level / length) d *
        (((modulus (d ∩ active)).totient : ℝ) * if modulus (d ∩ active) ∣ complement then (1 : ℝ) else 0)) =
      ∑ d ∈ eligible.powerset, μ.real (event d) * ∏ p ∈ d, -density p := by
    apply sum_congr rfl
    intro d member
    have support := Finset.mem_powerset.mp member
    have facts (p : ℕ) (present : p ∈ d) : p.Prime ∧ 2 < p := by
      rcases mem_union.mp (support present) with head | t
      · exact ⟨(ordinaryPilotHead_prime head).1, (ordinaryPilotHead_prime head).2.1⟩
      · exact ⟨(ordinaryPilotTail_prime t).2, (by decide : 2 < 7).trans (ordinaryPilotTail_prime t).1⟩
    exact ordinaryVirtualCRT_term active d complement (fun p h => (facts p h).1) (fun p h => (facts p h).2) _
  unfold ordinaryVirtualRosserAveragedWeight
  rw [ordinaryVirtualRosserTail_average_eq positive left right density parity level, expanded]
  change _ = ∑ d ∈ (ordinarySpectrumHead ∪ tail).powerset, μ.real (event d) * ∏ p ∈ d, -density p
  have headFactor : (∏ p ∈ ordinarySpectrumHead, (1 - density p)) =
      ∑ h ∈ ordinarySpectrumHead.powerset, ∏ p ∈ h, -density p := by
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_one_add]
  rw [ordinaryCRTPowersetUnion_sum ordinarySpectrumHead tail separates, headFactor]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro head headMember
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro body bodyMember
  have headSubset := Finset.mem_powerset.mp headMember
  have bodySubset := Finset.mem_powerset.mp bodyMember
  have bodyFilter : (head ∪ body).filter (fun p => 7 < p) = body := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun h => h.1.elim (fun headMem => ?_) id,
      fun h => ⟨Or.inr h, (ordinaryPilotTail_prime (bodySubset h)).1⟩⟩
    exact ((not_lt_of_ge (ordinaryPilotHead_prime (headSubset headMem)).2.2) h.2).elim
  unfold event ordinaryCRTDrawEvent
  rw [bodyFilter, Finset.prod_union (separates.mono headSubset bodySubset)]
  ring

#print axioms ordinaryPilotTail_eq_physical
#print axioms ordinaryVirtualRosserAveragedWeight_eq

end
end UnifiedSievePilot
