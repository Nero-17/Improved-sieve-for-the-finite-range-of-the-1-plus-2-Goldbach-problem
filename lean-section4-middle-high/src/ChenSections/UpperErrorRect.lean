import ChenSections.UpperErrorProjection
import ChenSections.UpperErrorNonunits
import ChenSections.UpperBranchRect

namespace ChenSections.UpperErrorRect

open UpperErrorProjection UpperErrorNonunits UpperBranchRect
open scoped Classical BigOperators

noncomputable def primeColumn (N : ℕ) (Z Y : ℝ) :=
  (Finset.range N).filter (fun q : ℕ => q.Prime ∧ Z ≤ (q:ℝ) ∧ (q:ℝ) < Y)
noncomputable def semiprimeColumn (N : ℕ) (Z y : ℝ) :=
  (Finset.range N).filter (fun n : ℕ => (n:ℝ) ≤ N/Z ∧
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ y ≤ (r:ℝ) ∧ r ≤ s ∧ n = r*s)

theorem rectPairs_eq (N : ℕ) (Z Y y : ℝ) :
    rectPairs N Z Y y = primeColumn N Z Y ×ˢ semiprimeColumn N Z y := by
  ext ⟨q,n⟩
  simp only [rectPairs,primeColumn,semiprimeColumn,Finset.mem_filter,Finset.mem_product]
  constructor
  · rintro ⟨⟨hq,hn⟩,hp,hZ,hY,hx,hfac⟩
    exact ⟨⟨hq,hp,hZ,hY⟩,hn,hx,hfac⟩
  · rintro ⟨⟨hq,hp,hZ,hY⟩,hn,hx,hfac⟩
    exact ⟨⟨hq,hn⟩,hp,hZ,hY,hx,hfac⟩

/-- Fixed-modulus remainder for the manuscript's actual enlarged block, measured
from its full cardinality divided by φ(d). -/
theorem rectColumn_error (N d : ℕ) [NeZero d] (hc : N.Coprime d)
    (Z Y y z : ℝ) (hz : 0 < z) (hzZ : z ≤ Z) (hzy : z ≤ y) :
    |((rectColumn N Z Y y d).card:ℝ) - (rectPairs N Z Y y).card/(d.totient:ℝ)| ≤
      (1/(d.totient:ℝ)) * (∑ χ ∈ (@Finset.erase (DirichletCharacter ℂ d) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1),
        ‖characterColumn (primeColumn N Z Y) χ‖*‖characterColumn (semiprimeColumn N Z y) χ‖)
      + 2 * ⌊Y⌋₊ * ⌊(N:ℝ)/Z⌋₊ * d.primeFactors.card / (z*d.totient) := by
  have hZ := hz.trans_le hzZ
  let s := primeColumn N Z Y
  let t := semiprimeColumn N Z y
  have hs : s ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro q hq
    obtain ⟨_,hp,_,hu⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hp.one_le,Nat.le_floor hu.le⟩
  have ht : t ⊆ Finset.Icc 1 ⌊(N:ℝ)/Z⌋₊ := by
    intro n hn
    obtain ⟨_,hu,r,w,hr,hw,_,_,rfl⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.pos hw.pos,Nat.le_floor hu⟩
  have hsr : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
    intro n hn p hp hd
    obtain ⟨_,hn,hl,_⟩ := Finset.mem_filter.mp hn
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hn).mp hd
    exact hzZ.trans hl
  have htr : ∀ n ∈ t, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
    intro n hn p hp hd
    obtain ⟨_,_,r,w,hr,hw,hyr,hrw,rfl⟩ := Finset.mem_filter.mp hn
    rcases hp.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
      exact hzy.trans hyr
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hw).mp h
      exact (hzy.trans hyr).trans (by exact_mod_cast hrw)
  have h1 := rectangle_nonprincipal s t N d hc
  have h2 := full_center_cost s t (NeZero.ne d) hz hs ht hsr htr
  rw [abs_sub_comm] at h2
  have h3 := (abs_sub_le ((congruentPairs s t N d).card:ℝ) _ ((s.card:ℝ)*t.card/d.totient)).trans
    (add_le_add h1 h2)
  simpa only [rectColumn, rectPairs_eq, Finset.card_product, Nat.cast_mul, congruentPairs, s, t] using h3

end ChenSections.UpperErrorRect
