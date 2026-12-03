import PilotPoissonSampleSpectrum

namespace UnifiedSievePilot

open Finset Real
open ChenMiddle.Conversion ChenSections.SectionFour.QuadraticMellin
open scoped Classical

noncomputable section

def pilotPoissonBandMark (length : ℝ) (upperBand : Bool) (q : ℕ) : Prop :=
  if upperBand then (77 / 288 : ℝ) * length < log (q : ℝ)
  else log (q : ℝ) ≤ (77 / 288 : ℝ) * length

private def bandEnd (upperBand : Bool) : ℝ := if upperBand then 17 / 48 else 77 / 288

private theorem shortPoints_mem {length : ℝ} {upperBand : Bool} {q : ℕ} :
    q ∈ pilotPoissonShortPoints length upperBand ↔
      q.Prime ∧ pilotPoissonBandStart upperBand * length < log (q : ℝ) ∧
        log (q : ℝ) ≤ bandEnd upperBand * length := by
  have convertBounds (start finish : ℝ) :
      q ∈ switchedShortWindow start finish length ↔
        q.Prime ∧ start * length < log (q : ℝ) ∧ log (q : ℝ) ≤ finish * length := by
    constructor
    · intro member
      obtain ⟨interval, prime⟩ := mem_filter.mp member
      obtain ⟨above, below⟩ := mem_Ioc.mp interval
      have qPos : (0 : ℝ) < q := Nat.cast_pos.mpr prime.pos
      exact ⟨prime, (lt_log_iff_exp_lt qPos).2 ((Nat.floor_lt (exp_pos _).le).1 above),
        (log_le_iff_le_exp qPos).2 ((Nat.le_floor_iff (exp_pos _).le).1 below)⟩
    · rintro ⟨prime, above, below⟩
      have qPos : (0 : ℝ) < q := Nat.cast_pos.mpr prime.pos
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).2
        ((lt_log_iff_exp_lt qPos).1 above), Nat.le_floor ((log_le_iff_le_exp qPos).1 below)⟩, prime⟩
  cases upperBand
  · exact convertBounds _ _
  · exact convertBounds _ _

private theorem packetProfile_zero {N m : ℕ} (NPositive : 0 < N) (outside : N ≤ m) :
    quadraticProfile (log (N : ℝ)) 4 ((m : ℝ) / N) = 0 := by
  rcases outside.eq_or_lt with equal | above
  · subst m
    rw [div_self (Nat.cast_ne_zero.mpr NPositive.ne')]
    simp [quadraticProfile, ChenSections.SectionFourPrincipal.quadraticWeight]
  · have strictly : 1 < (m : ℝ) / N :=
      (one_lt_div (Nat.cast_pos.mpr NPositive)).2 (by exact_mod_cast above)
    unfold quadraticProfile
    simp [not_le_of_gt strictly]

private theorem packetProduct_cast (q r s : ℕ) :
    ((q * r * s : ℕ) : ℝ) = (q : ℝ) * r * s := by push_cast; rfl

set_option maxHeartbeats 1300000 in
/-- A signed physical band is exactly the full rectangular Mellin triple. The
quadratic profile removes products beyond the physical cutoff. -/
theorem pilotPoissonPhysicalBand_eq_characterTriple {f N : ℕ} (positive : 0 < log (N : ℝ))
    (NPositive : 0 < N) (upperBand : Bool) (χ : DirichletCharacter ℂ f)
    (shortWeight : ℝ → ℝ) :
    let length := log (N : ℝ)
    let window := pilotPoissonWindow length upperBand positive
    let primes := (range N).filter Nat.Prime
    (∑ t ∈ (switchedAmbientTriples N).filter (fun t => pilotPoissonBandMark length upperBand t.1),
      χ (t.1 * t.2.1 * t.2.2 : ℕ) *
        Complex.ofReal (shortWeight (log (t.1 : ℝ)) *
          revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2 *
          quadraticProfile length 4 (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / N))) =
      characterTriple χ N length (pilotPoissonShortPoints length upperBand) primes primes
        shortWeight window.ramp window.ramp := by
  classical
  intro length window primes
  let physical := (switchedAmbientTriples N).filter (fun t => pilotPoissonBandMark length upperBand t.1)
  let support := physical.filter (fun t => revisedUpperLongWeight length t.2.1 ≠ 0 ∧
    revisedUpperLongWeight length t.2.2 ≠ 0)
  let rectangle := (pilotPoissonShortPoints length upperBand).product (primes.product primes)
  let oldTerm (t : ℕ × ℕ × ℕ) := χ (t.1 * t.2.1 * t.2.2 : ℕ) *
    Complex.ofReal (shortWeight (log (t.1 : ℝ)) * revisedUpperLongWeight length t.2.1 *
      revisedUpperLongWeight length t.2.2 *
      quadraticProfile length 4 (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / N))
  let newTerm (t : ℕ × ℕ × ℕ) := χ (t.1 * t.2.1 * t.2.2 : ℕ) *
    Complex.ofReal (shortWeight (log (t.1 : ℝ)) * window.ramp (log (t.2.1 : ℝ)) *
      window.ramp (log (t.2.2 : ℝ)) *
      quadraticProfile length 4 (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / N))
  have rampBounds {q r s : ℕ} (productBelow : q * r * s < N)
      (qPrime : q.Prime) (rPrime : r.Prime) (sPrime : s.Prime)
      (qAbove : pilotPoissonBandStart upperBand * length ≤ log (q : ℝ))
      (rAbove : (31 / 96 : ℝ) * length ≤ log (r : ℝ))
      (sAbove : (31 / 96 : ℝ) * length ≤ log (s : ℝ)) :
      log (r : ℝ) ≤ window.last ∧ log (s : ℝ) ≤ window.last := by
    have qp : (0 : ℝ) < q := Nat.cast_pos.mpr qPrime.pos
    have rp : (0 : ℝ) < r := Nat.cast_pos.mpr rPrime.pos
    have sp : (0 : ℝ) < s := Nat.cast_pos.mpr sPrime.pos
    have products : (q : ℝ) * r * s < N := by exact_mod_cast productBelow
    have budget := Real.log_lt_log (mul_pos (mul_pos qp rp) sp) products
    rw [Real.log_mul (mul_ne_zero qp.ne' rp.ne') sp.ne', Real.log_mul qp.ne' rp.ne'] at budget
    exact ⟨pilotPoissonWindow_covers upperBand positive qAbove sAbove budget.le,
      pilotPoissonWindow_covers upperBand positive qAbove rAbove (by linarith only [budget])⟩
  have pointSupport {q r s : ℕ} (member : (q,r,s) ∈ support) :
      (q,r,s) ∈ rectangle ∧ log (r : ℝ) ≤ window.last ∧ log (s : ℝ) ≤ window.last := by
    obtain ⟨inside, rNotZero, sNotZero⟩ := mem_filter.mp member
    obtain ⟨ambient, band⟩ := mem_filter.mp inside
    obtain ⟨allPrime, _, _, _, _⟩ := mem_filter.mp ambient
    obtain ⟨qMem, longMem⟩ := mem_product.mp allPrime
    have qPrime := (mem_filter.mp qMem).2
    obtain ⟨qLower, qUpper, _, _, bounds⟩ :=
      switchedPhysical_product_support positive ambient rNotZero sNotZero
    have shortMem : q ∈ pilotPoissonShortPoints length upperBand := by
      apply shortPoints_mem.2
      cases upperBand
      · exact ⟨qPrime, qLower, band⟩
      · exact ⟨qPrime, band, qUpper.le⟩
    have atStart := (shortPoints_mem.1 shortMem).2.1.le
    exact ⟨mem_product.mpr ⟨shortMem, longMem⟩,
      (bounds _ atStart).1.le, (bounds _ atStart).2.le⟩
  have equals (t : ℕ × ℕ × ℕ) (member : t ∈ support) : oldTerm t = newTerm t := by
    rcases t with ⟨q, r, s⟩
    have bounds := pointSupport member
    dsimp [oldTerm, newTerm]
    rw [pilotPoissonWindow_ramp_eq_physical upperBand positive r bounds.2.1,
      pilotPoissonWindow_ramp_eq_physical upperBand positive s bounds.2.2]
  have zeroOld (t : ℕ × ℕ × ℕ) (inPhysical : t ∈ physical) (outside : t ∉ support) :
      oldTerm t = 0 := by
    by_cases rNonzero : revisedUpperLongWeight length t.2.1 ≠ 0
    · have sZero : revisedUpperLongWeight length t.2.2 = 0 :=
        not_ne_iff.mp (fun sNonzero => outside (mem_filter.mpr ⟨inPhysical,rNonzero,sNonzero⟩))
      simp [oldTerm, sZero]
    · simp [oldTerm, not_ne_iff.mp rNonzero]
  have zeroNew (t : ℕ × ℕ × ℕ) (inRectangle : t ∈ rectangle) (outside : t ∉ support) :
      newTerm t = 0 := by
    rcases t with ⟨q, r, s⟩
    by_cases productBelow : q * r * s < N
    · by_cases rNonzero : window.ramp (log (r : ℝ)) ≠ 0
      · by_cases sNonzero : window.ramp (log (s : ℝ)) ≠ 0
        · obtain ⟨qMem, longMem⟩ := mem_product.mp inRectangle
          obtain ⟨rMem, sMem⟩ := mem_product.mp longMem
          obtain ⟨qPrime, qAbove, qBelow⟩ := shortPoints_mem.1 qMem
          have rPrime := (mem_filter.mp rMem).2
          have sPrime := (mem_filter.mp sMem).2
          have rGate : (31 / 96 : ℝ) * length < log (r : ℝ) := by
            exact lt_of_not_ge (fun before => rNonzero (window.left_zero before))
          have sGate : (31 / 96 : ℝ) * length < log (s : ℝ) := by
            exact lt_of_not_ge (fun before => sNonzero (window.left_zero before))
          have qGlobal : (3 / 32 : ℝ) * length < log (q : ℝ) := by
            cases upperBand
            · exact qAbove
            · exact (show (3 / 32 : ℝ) * length ≤ (77 / 288) * length by linarith).trans_lt qAbove
          have inBand : pilotPoissonBandMark length upperBand q := by
            cases upperBand
            · exact qBelow
            · exact qAbove
          have qRange : q ∈ primes := by
            have qLe : q ≤ q * r * s :=
              (Nat.le_mul_of_pos_right q rPrime.pos).trans (Nat.le_mul_of_pos_right _ sPrime.pos)
            exact mem_filter.mpr ⟨mem_range.mpr (qLe.trans_lt productBelow), qPrime⟩
          have prior (n : ℕ) (prime : n.Prime) (gate : (3 / 32 : ℝ) * length < log (n : ℝ)) :
              exp ((3 / 32 : ℝ) * length) < (n : ℝ) :=
            (lt_log_iff_exp_lt (Nat.cast_pos.mpr prime.pos)).1 gate
          have ambient : (q,r,s) ∈ switchedAmbientTriples N :=
            mem_filter.mpr ⟨mem_product.mpr ⟨qRange, longMem⟩, productBelow, prior q qPrime qGlobal,
              prior r rPrime (by linarith only [positive,rGate]),
              prior s sPrime (by linarith only [positive,sGate])⟩
          have bounds := rampBounds productBelow qPrime rPrime sPrime qAbove.le rGate.le sGate.le
          rw [pilotPoissonWindow_ramp_eq_physical upperBand positive r bounds.1] at rNonzero
          rw [pilotPoissonWindow_ramp_eq_physical upperBand positive s bounds.2] at sNonzero
          exact (outside (mem_filter.mpr ⟨mem_filter.mpr ⟨ambient,inBand⟩,rNonzero,sNonzero⟩)).elim
        · simp [newTerm, not_ne_iff.mp sNonzero]
      · simp [newTerm, not_ne_iff.mp rNonzero]
    · have zero : quadraticProfile length 4 (((q * r * s : ℕ) : ℝ) / N) = 0 :=
        packetProfile_zero NPositive (le_of_not_gt productBelow)
      simp only [newTerm, Prod.fst, Prod.snd, zero, mul_zero, Complex.ofReal_zero]
  change (∑ t ∈ physical, oldTerm t) = _
  calc
    _ = ∑ t ∈ support, oldTerm t := (Finset.sum_subset (filter_subset _ _) zeroOld).symm
    _ = ∑ t ∈ support, newTerm t := sum_congr rfl equals
    _ = ∑ t ∈ rectangle, newTerm t := Finset.sum_subset (fun t member => (pointSupport member).1) zeroNew
    _ = _ := by
      change (∑ t ∈ pilotPoissonShortPoints length upperBand ×ˢ (primes ×ˢ primes), newTerm t) = _
      rw [Finset.sum_product]
      simp only [Finset.sum_product, newTerm, characterTriple, packetProduct_cast]

end

end UnifiedSievePilot
