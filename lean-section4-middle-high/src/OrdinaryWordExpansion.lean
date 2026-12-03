import RosserSandwich
import Mathlib.Data.Nat.GCD.BigOperators

namespace UnifiedSievePilot

noncomputable section

def rosserAcceptedWords {α : Type*} (passes : List α → α → Bool) :
    Bool → List α → List α → List (List α)
  | _, [], _ => [[]]
  | upper, p :: ps, selected =>
    rosserAcceptedWords passes upper ps selected ++
      if !upper || passes selected p then
        (rosserAcceptedWords passes (!upper) ps (p :: selected)).map (p :: ·)
      else []

def signedWordMass {α : Type*} (density : α → ℝ) (word : List α) : ℝ :=
  (word.map fun p => -density p).prod

private theorem wordMap_scale {α : Type*} (words : List (List α)) (density : α → ℝ) (p : α) :
    (words.map (fun word => signedWordMass density (p :: word))).sum =
      -(density p) * (words.map (signedWordMass density)).sum := by
  induction words with
  | nil => simp
  | cons word rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [show signedWordMass density (p :: word) = (-density p) * signedWordMass density word from rfl,
      mul_add]

/-- The unfolded upper and lower polynomials are exactly signed sums over
the true accepted words of the common Rosser recursion. -/
theorem rosserMass_eq_wordSums {α : Type*} (density : α → ℝ) (passes : List α → α → Bool)
    (primes selected : List α) :
    (rosserMass density passes primes selected).1 =
        ((rosserAcceptedWords passes true primes selected).map (signedWordMass density)).sum ∧
    (rosserMass density passes primes selected).2 =
        ((rosserAcceptedWords passes false primes selected).map (signedWordMass density)).sum := by
  induction primes generalizing selected with
  | nil => simp [rosserMass, rosserAcceptedWords, signedWordMass]
  | cons p ps ih =>
    obtain ⟨upperSkip, lowerSkip⟩ := ih selected
    obtain ⟨upperTake, lowerTake⟩ := ih (p :: selected)
    cases test : passes selected p <;>
      simp [rosserMass, rosserAcceptedWords, test, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, wordMap_scale, ← upperSkip, ← lowerSkip, ← upperTake, ← lowerTake,
        sub_eq_add_neg, neg_mul]

theorem rosserAcceptedWords_sublist {α : Type*} (passes : List α → α → Bool) {upper : Bool}
    {primes selected word : List α} (member : word ∈ rosserAcceptedWords passes upper primes selected) :
    word.Sublist primes := by
  induction primes generalizing selected word upper with
  | nil =>
    have equal : word = [] := by simpa [rosserAcceptedWords] using member
    simp [equal]
  | cons p ps ih =>
    simp only [rosserAcceptedWords, List.mem_append] at member
    rcases member with skipped | included
    · exact List.Sublist.cons _ (ih skipped)
    · split_ifs at included
      next =>
        obtain ⟨tail, before, rfl⟩ := List.mem_map.mp included
        exact List.Sublist.cons_cons _ (ih before)
      next => simp at included

def rosserWordPasses {α : Type*} (passes : List α → α → Bool) :
    Bool → List α → List α → Prop
  | _, _, [] => True
  | upper, selected, p :: ps =>
    (upper = true → passes selected p = true) ∧ rosserWordPasses passes (!upper) (p :: selected) ps

/-- The Rosser word enumerator accepts exactly the sublists satisfying the
tests appropriate to their positions. -/
theorem mem_rosserAcceptedWords {α : Type*} (passes : List α → α → Bool)
    {upper : Bool} {primes selected word : List α} :
    word ∈ rosserAcceptedWords passes upper primes selected ↔
      word.Sublist primes ∧ rosserWordPasses passes upper selected word := by
  induction primes generalizing selected word upper with
  | nil => cases word <;> simp [rosserAcceptedWords, rosserWordPasses]
  | cons p ps ih =>
    have tested : (!upper || passes selected p) = true ↔
        (upper = true → passes selected p = true) := by
      cases upper <;> simp
    constructor
    · intro member
      simp only [rosserAcceptedWords, List.mem_append] at member
      rcases member with skipped | included
      · have pass := ih.mp skipped
        exact ⟨List.Sublist.cons _ pass.1, pass.2⟩
      · split_ifs at included with allowed
        · obtain ⟨tail, previous, rfl⟩ := List.mem_map.mp included
          have pass := ih.mp previous
          exact ⟨List.Sublist.cons_cons _ pass.1, (show rosserWordPasses passes upper selected (p :: tail) from
            ⟨tested.mp allowed, pass.2⟩)⟩
        · simp at included
    · rintro ⟨sublist, pass⟩
      cases sublist with
      | cons _ skips =>
        exact List.mem_append_left _ (ih.mpr ⟨skips, pass⟩)
      | cons_cons _ takes =>
        have checks := pass
        rw [rosserWordPasses] at checks
        have allowed := tested.mpr checks.1
        simp only [rosserAcceptedWords, List.mem_append, allowed, ite_true, List.mem_map]
        exact Or.inr ⟨_, ih.mpr ⟨takes, checks.2⟩, rfl⟩

local instance (parity : OrdinaryParity) (position : ℕ) : Decidable (parity.tested position) := by
  cases parity <;> unfold OrdinaryParity.tested <;> infer_instance

theorem rosserWordPasses_eq_physicalTest (parity : OrdinaryParity) (label : ℕ → ℝ)
    (level : ℝ) (word : List ℕ) (position : ℕ) (selected : List ℕ) :
    rosserWordPasses (actualLabelPass label level) (decide (parity.tested position)) selected word ↔
      ordinaryRosserPassesFrom parity label level position (selected.map label).sum word := by
  classical
  induction word generalizing position selected with
  | nil => simp [rosserWordPasses, ordinaryRosserPassesFrom]
  | cons p ps ih =>
    have opposite : ¬parity.tested position ↔ parity.tested (position + 1) := by
      cases parity <;>
        simp only [OrdinaryParity.tested] <;>
        omega
    have parityFlip : (!decide (parity.tested position)) = decide (parity.tested (position + 1)) := by
      by_cases now : parity.tested position
      · have later : ¬parity.tested (position + 1) := fun value => opposite.mpr value now
        simp [now, later]
      · have later := opposite.mp now
        simp [now, later]
    simp only [rosserWordPasses, ordinaryRosserPassesFrom, actualLabelPass, decide_eq_true_eq,
      parityFlip, ih, List.map_cons, List.sum_cons]
    rw [add_comm (label p)]

theorem rosserWordPasses_at_root (parity : OrdinaryParity) (label : ℕ → ℝ) (level : ℝ) (word : List ℕ) :
    rosserWordPasses (actualLabelPass label level) (match parity with
      | .lower => false
      | .upper => true) [] word ↔ ordinaryRosserPasses parity label level word := by
  have equality := rosserWordPasses_eq_physicalTest parity label level word 1 []
  cases parity <;> simpa [ordinaryRosserPasses, OrdinaryParity.tested] using equality

theorem physicalWord_primeProduct_divides {word : List ℕ} {complement : ℕ}
    (distinct : word.Nodup) (primes : ∀ p ∈ word, p.Prime) :
    word.prod ∣ complement ↔ ∀ p ∈ word, p ∣ complement := by
  have primeProduct_coprime (prime : ℕ) (rest : List ℕ) (primeIsPrime : prime.Prime)
      (absent : prime ∉ rest) (allPrime : ∀ q ∈ rest, q.Prime) : prime.Coprime rest.prod := by
    induction rest with
    | nil => simp
    | cons q qs ih =>
      have pq : prime.Coprime q := (Nat.coprime_primes primeIsPrime (allPrime q (by simp))).mpr
        (fun equal => absent (by simp [equal]))
      have tail := ih (fun occurrence => absent (List.mem_cons_of_mem _ occurrence))
        (fun p member => allPrime p (List.mem_cons_of_mem _ member))
      simpa only [List.prod_cons] using pq.mul_right tail
  induction word with
  | nil => simp
  | cons p ps ih =>
    have pPrime := primes p (by simp)
    have tailPrimes : ∀ q ∈ ps, q.Prime := fun q member => primes q (List.mem_cons_of_mem _ member)
    have copy := List.nodup_cons.mp distinct
    have coprime := primeProduct_coprime p ps pPrime copy.1 tailPrimes
    rw [List.prod_cons]
    constructor
    · intro divides q h
      simp only [List.mem_cons] at h
      rcases h with rfl | tail
      · exact (dvd_mul_right _ ps.prod).trans divides
      · exact (ih copy.2 tailPrimes).mp ((dvd_mul_left ps.prod p).trans divides) q tail
    · intro divides
      exact coprime.mul_dvd_of_dvd_of_dvd (divides p (by simp))
        ((ih copy.2 tailPrimes).mpr fun q member => divides q (List.mem_cons_of_mem _ member))

/-- An actual accepted squarefree word contributes its exact progression
indicator, with the Rosser sign. -/
theorem actualSignedWordMass_eq_progression {word : List ℕ} {complement : ℕ}
    (distinct : word.Nodup) (primes : ∀ p ∈ word, p.Prime) :
    signedWordMass (primeDivisibility complement) word =
      if word.prod ∣ complement then (-1 : ℝ) ^ word.length else 0 := by
  have expansion :
      signedWordMass (primeDivisibility complement) word =
        if ∀ p ∈ word, p ∣ complement then (-1 : ℝ) ^ word.length else 0 := by
    induction word with
    | nil => simp [signedWordMass]
    | cons p ps ih =>
      have tailProof := (List.nodup_cons.mp distinct).2
      have tailPrimes : ∀ q ∈ ps, q.Prime := fun q member => primes q (List.mem_cons_of_mem _ member)
      have consMass : signedWordMass (primeDivisibility complement) (p :: ps) =
          (-primeDivisibility complement p) * signedWordMass (primeDivisibility complement) ps := rfl
      have all : (∀ q ∈ p :: ps, q ∣ complement) ↔ p ∣ complement ∧ ∀ q ∈ ps, q ∣ complement :=
        List.forall_mem_cons
      rw [consMass, ih tailProof tailPrimes]
      by_cases together : ∀ q ∈ p :: ps, q ∣ complement
      · obtain ⟨head, tail⟩ := all.mp together
        rw [ite_eq_left together, ite_eq_left tail, primeDivisibility, ite_eq_left head, List.length_cons, pow_succ]
        ring
      · rw [ite_eq_right together]
        by_cases head : p ∣ complement
        · rw [ite_eq_right (fun tail => together (all.mpr ⟨head, tail⟩)), mul_zero]
        · rw [primeDivisibility, ite_eq_right head, neg_zero, zero_mul]
  rw [expansion]
  by_cases divides : word.prod ∣ complement
  · rw [ite_eq_left divides, ite_eq_left ((physicalWord_primeProduct_divides distinct primes).mp divides)]
  · rw [ite_eq_right divides, ite_eq_right (fun all =>
      divides ((physicalWord_primeProduct_divides distinct primes).mpr all))]

#print axioms rosserMass_eq_wordSums
#print axioms mem_rosserAcceptedWords
#print axioms rosserWordPasses_eq_physicalTest
#print axioms actualSignedWordMass_eq_progression

end

end UnifiedSievePilot
