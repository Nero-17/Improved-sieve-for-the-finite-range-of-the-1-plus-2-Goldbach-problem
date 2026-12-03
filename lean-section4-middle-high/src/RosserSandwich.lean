import OrdinaryRosser
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace UnifiedSievePilot

noncomputable section

/- The first-rejection recursion is ported from the verified UpperMass
   module. Its pass function is independent of the level and label units. -/

def sieveProduct {α : Type*} (g : α → ℝ) : List α → ℝ
  | [] => 1
  | p :: ps => (1 - g p) * sieveProduct g ps

/-- Skipping a prime retains the same parity. Including it reverses parity
and introduces a factor of `-g p`. The upper state tests the next inclusion. -/
def rosserMass {α : Type*} (g : α → ℝ) (passes : List α → α → Bool) :
    List α → List α → ℝ × ℝ
  | [], _ => (1, 1)
  | p :: ps, selected =>
    let skip := rosserMass g passes ps selected
    let take := rosserMass g passes ps (p :: selected)
    (skip.1 - (if passes selected p then g p * take.2 else 0),
      skip.2 - g p * take.1)

/-- Each first rejection charges the entire unpruned product on the remaining
primes. The coordinates collect first rejections at odd and even depth. -/
def rejectedMass {α : Type*} (g : α → ℝ) (passes : List α → α → Bool) :
    List α → List α → ℝ × ℝ
  | [], _ => (0, 0)
  | p :: ps, selected =>
    let skip := rejectedMass g passes ps selected
    let take := rejectedMass g passes ps (p :: selected)
    (skip.1 + (if passes selected p then g p * take.2 else g p * sieveProduct g ps),
      skip.2 + g p * take.1)

theorem firstRejectionDecomposition {α : Type*} (g : α → ℝ)
    (passes : List α → α → Bool) (ps : List α) (selected : List α) :
    (rosserMass g passes ps selected).1 - sieveProduct g ps =
        (rejectedMass g passes ps selected).1 ∧
      sieveProduct g ps - (rosserMass g passes ps selected).2 =
        (rejectedMass g passes ps selected).2 := by
  induction ps generalizing selected with
  | nil => simp [rosserMass, sieveProduct, rejectedMass]
  | cons p ps ih =>
    obtain ⟨upperSkip, lowerSkip⟩ := ih selected
    obtain ⟨upperTake, lowerTake⟩ := ih (p :: selected)
    cases test : passes selected p <;>
      simp [rosserMass, sieveProduct, rejectedMass, test, ← upperSkip, ← lowerSkip,
        ← upperTake, ← lowerTake] <;>
      constructor <;> ring

theorem sieveProduct_nonneg {α : Type*} (g : α → ℝ) (hg : ∀ p, g p ≤ 1)
    (ps : List α) : 0 ≤ sieveProduct g ps := by
  induction ps with
  | nil => simp [sieveProduct]
  | cons p ps ih => exact mul_nonneg (sub_nonneg.mpr (hg p)) ih

theorem rejectedMass_nonneg {α : Type*} (g : α → ℝ)
    (hg : ∀ p, 0 ≤ g p) (hg' : ∀ p, g p ≤ 1)
    (passes : List α → α → Bool) (ps selected : List α) :
    0 ≤ (rejectedMass g passes ps selected).1 ∧ 0 ≤ (rejectedMass g passes ps selected).2 := by
  induction ps generalizing selected with
  | nil => simp [rejectedMass]
  | cons p ps ih =>
    obtain ⟨upperSkip, lowerSkip⟩ := ih selected
    obtain ⟨upperTake, lowerTake⟩ := ih (p :: selected)
    constructor
    · apply add_nonneg upperSkip
      split
      · exact mul_nonneg (hg p) lowerTake
      · exact mul_nonneg (hg p) (sieveProduct_nonneg g hg' ps)
    · exact add_nonneg lowerSkip (mul_nonneg (hg p) upperTake)

/-- Multiplicative densities give mass bounds. Taking `g` to be the
divisibility indicators gives the same inequalities for individual integers. -/
theorem rosserSandwich {α : Type*} (g : α → ℝ)
    (hg : ∀ p, 0 ≤ g p) (hg' : ∀ p, g p ≤ 1)
    (passes : List α → α → Bool) (ps selected : List α) :
    (rosserMass g passes ps selected).2 ≤ sieveProduct g ps ∧
      sieveProduct g ps ≤ (rosserMass g passes ps selected).1 := by
  obtain ⟨upper, lower⟩ := firstRejectionDecomposition g passes ps selected
  obtain ⟨hupper, hlower⟩ := rejectedMass_nonneg g hg hg' passes ps selected
  exact ⟨sub_nonneg.mp (hlower.trans lower.ge), sub_nonneg.mp (hupper.trans upper.ge)⟩

def primeDivisibility (complement prime : ℕ) : ℝ :=
  if prime ∣ complement then 1 else 0

def actualLabelPass (label : ℕ → ℝ) (level : ℝ) (selected : List ℕ) (prime : ℕ) : Bool := by
  classical
  exact decide ((selected.map label).sum + 3 * label prime < level)

theorem primeDivisibility_product (complement : ℕ) (primes : List ℕ) :
    sieveProduct (primeDivisibility complement) primes =
      if ∀ p ∈ primes, ¬p ∣ complement then 1 else 0 := by
  induction primes with
  | nil => simp [sieveProduct]
  | cons p tail ih =>
    by_cases divides : p ∣ complement <;> simp [sieveProduct, primeDivisibility, divides, ih]

/-- Each actual integer complement lies between the two Rosser polynomials
at any fixed realization of the manuscript's random labels. -/
theorem actualRosser_sandwich (complement : ℕ) (primes : List ℕ)
    (label : ℕ → ℝ) (level : ℝ) :
    (rosserMass (primeDivisibility complement) (actualLabelPass label level) primes []).2 ≤
        (if ∀ p ∈ primes, ¬p ∣ complement then 1 else 0) ∧
      (if ∀ p ∈ primes, ¬p ∣ complement then 1 else 0) ≤
        (rosserMass (primeDivisibility complement) (actualLabelPass label level) primes []).1 := by
  rw [← primeDivisibility_product complement primes]
  apply rosserSandwich
  · intro p; unfold primeDivisibility; split <;> norm_num
  · intro p; unfold primeDivisibility; split <;> norm_num

#print axioms firstRejectionDecomposition
#print axioms actualRosser_sandwich

end

end UnifiedSievePilot
