import ChenSections.SharedWindowsTailLargeSieve

namespace ChenSections.TailConductor

open Finset Real
open scoped Classical
noncomputable section

private theorem sparse_sum {M : ℕ} (s : Finset ℕ) (hs : s ⊆ Icc 1 M) (f : ℕ → ℂ) :
    (∑ i : Fin M, if i.val+1 ∈ s then f (i.val+1) else 0) = ∑ n ∈ s, f n := by
  classical
  let t := (univ : Finset (Fin M)).filter (fun i => i.val+1 ∈ s)
  have ht : t.image (fun i : Fin M => i.val+1) = s := by
    ext n
    constructor
    · intro hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact (mem_filter.mp hi).2
    · intro hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hn)
      let i : Fin M := ⟨n-1, by omega⟩
      have he : i.val+1=n := by dsimp [i]; omega
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he ▸ hn⟩,he⟩
  rw [← Finset.sum_filter]
  change (∑ i ∈ t, f (i.val+1)) = _
  rw [← ht, Finset.sum_image]
  intro i hi j hj he
  apply Fin.ext
  exact Nat.add_right_cancel he

private def sparseIndicator {M : ℕ} (s : Finset ℕ) (i : Fin M) : ℂ :=
  if i.val+1 ∈ s then 1 else 0

private theorem sparse_column {M r c : ℕ} (s : Finset ℕ) (hs : s ⊆ Icc 1 M)
    (χ : DirichletCharacter ℂ r) :
    column univ (fun i : Fin M => (1:ℤ)+i.val)
      (mask c (fun i : Fin M => (1:ℤ)+i.val) (sparseIndicator s)) χ =
      column s (fun n : ℕ => (n:ℤ)) (mask c (fun n : ℕ => (n:ℤ)) (fun _ => 1)) χ := by
  unfold column
  rw [← sparse_sum s hs]
  apply Finset.sum_congr rfl; intro i hi
  simp only [Nat.cast_add, Nat.cast_one, add_comm (1:ℤ) (i.val:ℤ)]
  by_cases h : i.val+1 ∈ s <;> simp [mask, sparseIndicator, h, ite_mul, add_comm (1:ℤ) (i.val:ℤ)]

/-- Natural finite columns for the actual prime/semiprime rectangle. -/
theorem total_large_conductor_nat {M N H : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {X Y R : ℝ} (hmx : (M:ℝ) ≤ X) (hny : (N:ℝ) ≤ Y)
    (hR : 1 ≤ R) (hH : 10 ≤ Real.log H)
    (s t : Finset ℕ) (hs : s ⊆ Icc 1 M) (ht : t ⊆ Icc 1 N) :
    (∑ c ∈ cofactors H, ∑ r ∈ (conductors H c).filter (fun r : ℕ => R ≤ (r:ℝ)),
      primitiveColumnCost s t (fun n : ℕ => (n:ℤ)) (fun n : ℕ => (n:ℤ))
        (fun _ => 1) (fun _ => 1) c r) ≤
      72*H*√(X*Y) + 2*√12*(√X+√Y)*√(X*Y)*1.1*(Real.log H)^2 + 2.2*(X*Y)*Real.log H/R := by
  have h := total_large_conductor_sum hM hN hmx hny hR hH 1 1 (sparseIndicator s)
    (sparseIndicator t)
    (fun i => by unfold sparseIndicator; split_ifs <;> simp)
    (fun j => by unfold sparseIndicator; split_ifs <;> simp)
  simpa only [primitiveColumnCost, sparse_column s hs, sparse_column t ht] using h

end
end ChenSections.TailConductor
