import ChenSections.MiddleRevisedCentralFrequencyColumns
import ChenSections.MiddleRevisedCentralPoissonOffsets

namespace ChenSections.MiddleRevised

open ChenSections.Section4Spectrum

/-- The short column in the actual Mellin integral is the one whose
prime-power error was evaluated at the frozen length. -/
theorem commonFrequencyShortWindow_eq_centralM {length : ℝ} (lower : 90 ≤ length) :
    commonFrequencyShortWindow lower = centralMWindow length lower := by
  unfold commonFrequencyShortWindow centralMWindow
  congr 1 <;> ring

theorem commonFrequencyLongWindow_eq_centralH {length : ℝ} (lower : 90 ≤ length) :
    commonFrequencyLongWindow lower = centralHWindow length lower := by
  unfold commonFrequencyLongWindow centralHWindow
  congr 1 <;> ring

theorem commonFrequencyUpperWindow_eq_centralK {length : ℝ} (lower : 90 ≤ length) :
    commonFrequencyUpperWindow lower = centralKWindow length lower := by
  unfold commonFrequencyUpperWindow commonFrequencyLongWindow centralKWindow
  congr 1 <;> ring

/-- The three audited prime-power bounds apply to the actual physical
columns in the switched Mellin integral. -/
theorem commonFrequency_primeDifference_bounds [GeneralizedRiemannHypothesis] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (N : ℕ) {length : ℝ} (lower : 90 ≤ length) (height : ℝ) :
    ‖(commonFrequencyShortWindow lower).mangoldtColumn χ N height -
      (commonFrequencyShortWindow lower).primeColumn χ N height‖ ≤ 0.949071366020 ∧
    ‖(commonFrequencyLongWindow lower).mangoldtColumn χ N height -
      (commonFrequencyLongWindow lower).primeColumn χ N height‖ ≤ 0.314920169473 ∧
    ‖(commonFrequencyUpperWindow lower).mangoldtColumn χ N height -
      (commonFrequencyUpperWindow lower).primeColumn χ N height‖ ≤ 0.140409914895 := by
  rw [commonFrequencyShortWindow_eq_centralM, commonFrequencyLongWindow_eq_centralH,
    commonFrequencyUpperWindow_eq_centralK]
  exact ⟨centralM_prime_difference_le χ N lower height, centralH_prime_difference_le χ N lower height,
    centralK_prime_difference_le χ N lower height⟩

#print axioms commonFrequency_primeDifference_bounds

end ChenSections.MiddleRevised
