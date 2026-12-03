import ChenSections.UpperBranchSmallConductor
import ChenSections.UpperErrorCharacterAbel

namespace ChenSections.UpperBranchMangoldt
open Real UpperErrorCharacterAbel

/-- At the upper endpoint the conductor is at most the square root.
On its Abel interval it is at most the running argument. -/
structure PrimitiveMangoldtBounds : Prop where
  endpoint (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 3≤q) (hp : χ.IsPrimitive) (hn : χ≠1) (x : ℝ) (hx : 0<x)
    (hl : 400≤log x) (hc : log q≤log x/2) :
      ‖mangoldtCharacter χ x‖ ≤ 4.05*sqrt x*(log x)^2
  interval (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 3≤q) (hp : χ.IsPrimitive) (hn : χ≠1) (t : ℝ) (ht : 0<t)
    (hl : 200≤log t) (hc : log q≤log t) :
      ‖mangoldtCharacter χ t‖ ≤ 7*sqrt t*(log t)^2

private theorem prime_prefix (h : PrimitiveMangoldtBounds) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3≤q) (hp : χ.IsPrimitive) (hn : χ≠1)
    {x B : ℝ} (hx : 0<x) (hl : 400≤log x) (hc : log q≤log x/2)
    (hm : 22≤(B-4.05)*log x) :
    ‖UpperErrorProjection.characterColumn (UpperProduct.primesAtMost x) χ‖ ≤ B*sqrt x*log x := by
  apply primes_from_mangoldt_budget χ hx hl hm (h.endpoint q χ hq hp hn x hx hl hc)
  intro t ht
  have hp0 := sqrt_pos.mpr hx
  have hh := log_le_log hp0 ht.1
  rw [log_sqrt hx.le] at hh
  exact h.interval q χ hq hp hn t (hp0.trans_le ht.1) (by linarith) (by linarith)

theorem primitive_prime_bounds (h : PrimitiveMangoldtBounds) :
    UpperBranchSmallConductor.PrimitivePrimeBounds := by
  constructor
  · intro x q _ hx hl hq hc χ hp hn
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
    have hh := log_le_log (pow_pos hq0 2) hc
    rw [log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact prime_prefix h χ hq hp hn hx (by linarith) (by linarith) (by linarith)
  · intro x q _ hx hl hq hc χ hp hn
    exact prime_prefix h χ hq hp hn hx (by linarith) (by linarith) (by linarith)

end ChenSections.UpperBranchMangoldt
