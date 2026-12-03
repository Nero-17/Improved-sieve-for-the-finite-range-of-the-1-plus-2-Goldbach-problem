import ChenSections.LowerRowProofAbel
import ChenSections.LowerRowProofTables
import ChenSections.LowerOrdinary

namespace ChenSections.LowerRowProof
open Set Real
noncomputable section
private instance : Inhabited Row := ⟨⟨0,0,0,0,0,false,0⟩⟩

theorem weight_per_prime (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j=1 ∨ j=2)
    (a : Coefficients) :
    weight j a (log (p:ℝ)) / p = a.A/(p^j).totient + a.C + a.D*log p := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rcases hj with rfl | rfl
  · rw [pow_one,Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    simp [weight,Real.exp_log (by positivity : 0 < (p:ℝ))]
    field_simp <;> ring
  · rw [Nat.totient_prime_pow_succ hp 1, pow_one, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    simp [weight, Real.exp_log (by positivity : 0 < (p:ℝ))]
    field_simp <;> ring

private abbrev membership (p : Option Row) (r : Row) :=
  (p,r) ∈ withPrevious firstRows ++ withPrevious squareRows
private def carry (primes : Finset ℕ) (B : ℝ) (r : Row) (t : ℝ) :=
  weight r.j r.coeff t * discrepancy primes B t
private def rangeCheck (r : Row) := decide (65/16 ≤ r.u ∧ r.w ≤ 43/2)
private theorem in_range {p r} (h : membership p r) :
    (65/16:ℝ) ≤ r.u ∧ (r.w:ℝ) ≤ 43/2 := by
  have hall : ((withPrevious firstRows) ++ (withPrevious squareRows)).all (fun x => rangeCheck x.2) = true := by decide +kernel
  obtain ⟨hv,hw⟩ := of_decide_eq_true (List.all_eq_true.mp hall (p,r) h)
  have h₁ : ((65/16:ℚ):ℝ) ≤ (r.u:ℝ) := Rat.cast_le.mpr hv
  have h₂ : (r.w:ℝ) ≤ ((43/2:ℚ):ℝ) := Rat.cast_le.mpr hw
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem step_bound (primes : Finset ℕ) (B : ℝ)
    (hM : ∀ t ∈ Icc (65/16:ℝ) (43/2), |discrepancy primes B t| ≤ rho t)
    {p : Option Row} {r : Row} (h : membership p r) :
    primeRowSum primes r < r.budget + carry primes B r r.w -
      carry primes B (p.getD r) r.u := by
  obtain ⟨hu,hw,-,-,-,-⟩ := certificate_sound p r (List.all_eq_true.mp all_rows_certified (p,r) h)
  obtain ⟨hl,hh⟩ := in_range h
  have hrow := primeRowSum_le primes B r (by linarith) hw
    (fun t ht => hM t ⟨hl.trans ht.1,ht.2.trans hh⟩)
  have hcost := row_integral_variation_jump_lt p r h
  cases p with
  | none =>
    simp only [leftJump,add_zero] at hcost
    simp only [Option.getD_none,carry]
    linarith only [hrow,hcost]
  | some p =>
    have hδ := hM r.u ⟨hl,hw.trans hh⟩
    have hc := mul_le_mul_of_nonneg_left hδ
      (abs_nonneg (weight p.j p.coeff r.u - weight r.j r.coeff r.u))
    have hx := le_abs_self ((weight p.j p.coeff r.u - weight r.j r.coeff r.u) *
      discrepancy primes B r.u)
    rw [abs_mul] at hx
    rw [abs_sub_comm (weight p.j p.coeff r.u)] at hc hx
    simp only [leftJump] at hcost
    simp only [Option.getD_some,carry]
    linarith only [hrow,hcost,hc,hx]

private def links (prev : Row) : List Row → Bool
  | [] => true
  | r::rs => decide (prev.w=r.u ∧ membership (some prev) r) && links r rs
private def last (prev : Row) : List Row → Row
  | [] => prev
  | r::rs => last r rs
private def budgets (rs : List Row) : ℚ := (rs.map Row.budget).sum

private theorem tail_bound (primes : Finset ℕ) (B : ℝ)
    (hM : ∀ t ∈ Icc (65/16:ℝ) (43/2), |discrepancy primes B t| ≤ rho t)
    (prev : Row) (rs : List Row) (hl : links prev rs = true) :
    (rs.map (primeRowSum primes)).sum ≤ (budgets rs:ℝ) + carry primes B (last prev rs) (last prev rs).w -
      carry primes B prev prev.w := by
  induction rs generalizing prev with
  | nil => simp [budgets,last]
  | cons r rs ih =>
    obtain ⟨h,hrest⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨hedge,hmem⟩ := of_decide_eq_true h
    have hone := step_bound primes B hM hmem
    simp only [Option.getD_some, ← hedge] at hone
    have htail := ih r hrest
    simp only [List.map_cons,List.sum_cons,budgets,Rat.cast_add,last] at htail ⊢
    linarith only [hone,htail]

private theorem weight_nonneg {p r} (h : membership p r) {t : ℝ} (ht : 0 < t) :
    0 ≤ weight r.j r.coeff t := by
  obtain ⟨-,-,hA,hC,hD,-⟩ := certificate_sound p r (List.all_eq_true.mp all_rows_certified (p,r) h)
  unfold weight
  have he : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  split <;> positivity

private theorem column_bound (primes : Finset ℕ) (B : ℝ)
    (hM : ∀ t ∈ Icc (65/16:ℝ) (43/2), |discrepancy primes B t| ≤ rho t)
    (hB : B ≤ 0.26157) (head : Row) (rs : List Row)
    (h0 : membership none head) (hlinks : links head rs = true)
    (hlast : ∃ p, membership p (last head rs))
    (hprimes : (((2::smallPrimes).map (fun p => 1/(p:ℚ))).sum:ℝ) ≤ primeMass primes head.u) :
    ((head::rs).map (primeRowSum primes)).sum <
      (budgets (head::rs):ℝ) + leftEndpoint head + rightEndpoint (last head rs) := by
  have hfirst := step_bound primes B hM h0
  have htail := tail_bound primes B hM head rs hlinks
  obtain ⟨p,hp⟩ := hlast
  obtain ⟨hu,hw,-,-,-,-⟩ := certificate_sound p _ (List.all_eq_true.mp all_rows_certified _ hp)
  obtain ⟨hl,hh⟩ := in_range hp
  have hδ := (le_abs_self _).trans (hM _ ⟨hl.trans hw,hh⟩)
  have hnonneg := weight_nonneg hp (show 0 < ((last head rs).w:ℝ) by linarith)
  have hr := mul_le_mul_of_nonneg_left hδ hnonneg
  have hnonneg₀ := weight_nonneg h0 (show 0 < (head.u:ℝ) by linarith [(in_range h0).1])
  have he : (((2::smallPrimes).map (fun p => 1/(p:ℚ))).sum:ℝ) - log (head.u:ℝ) - 0.26157 ≤
      discrepancy primes B head.u := by unfold discrepancy; linarith
  have hleft := mul_le_mul_of_nonneg_left he hnonneg₀
  simp only [List.map_cons,List.sum_cons,budgets,Rat.cast_add,Option.getD_none,carry,leftEndpoint,rightEndpoint]
    at hfirst htail ⊢
  linarith only [hfirst,htail,hr,hleft]

private theorem initial_mass (primes : Finset ℕ) (hin : (2::smallPrimes).toFinset ⊆ primes) :
    (((2::smallPrimes).map (fun p => 1/(p:ℚ))).sum:ℝ) ≤ primeMass primes (65/16) := by
  let s := (2::smallPrimes).toFinset
  have hrange : ∀ p ∈ s, 2 ≤ p ∧ p ≤ 53 := by decide +kernel
  have hsum : (((2::smallPrimes).map (fun p => 1/(p:ℚ))).sum:ℝ) =
      ∑ p ∈ s, 1/(p:ℝ) := by norm_num [s,smallPrimes,Finset.sum_insert]
  rw [hsum]
  calc
    _ = ∑ p ∈ s, (if log (p:ℝ) ≤ 65/16 then 1/(p:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨ha,hb⟩ := hrange p hp
      have ha' : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hb' : (p:ℝ) ≤ 53 := by exact_mod_cast hb
      have he := (Real.log_le_iff_le_exp ha').mpr
        (hb'.trans ChenSections.LowerOrdinary.first_cell_cutoff.1.le)
      simp [he]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hin (fun p _ _ => by split <;> positivity)

/-- The manuscript's two ordinary-sieve prime sums. Both cost bounds use
only the indicated reciprocal-prime estimate and its Mertens constant. -/
theorem prime_columns_lt (primes : Finset ℕ) (B : ℝ)
    (hM : ∀ t ∈ Icc (65/16:ℝ) (43/2), |discrepancy primes B t| ≤ rho t)
    (hB : B ≤ 0.26157) (hin : (2::smallPrimes).toFinset ⊆ primes) :
    (firstRows.map (primeRowSum primes)).sum/2 < 0.80630 ∧
    (squareRows.map (primeRowSum primes)).sum < 0.00586 := by
  have hp := initial_mass primes hin
  have h₁ := column_bound primes B hM hB firstRows[0]! firstRows.tail
    (by decide +kernel) (by decide +kernel) ⟨some firstRows[12]!,by decide +kernel⟩
    (by convert hp using 2 <;> norm_num [firstRows])
  have h₂ := column_bound primes B hM hB squareRows[0]! squareRows.tail
    (by decide +kernel) (by decide +kernel) ⟨some squareRows[6]!,by decide +kernel⟩
    (by convert hp using 2 <;> norm_num [squareRows])
  change (firstRows.map (primeRowSum primes)).sum < (budgets firstRows:ℝ) +
    leftEndpoint firstRows[0]! + rightEndpoint firstRows[13]! at h₁
  change (squareRows.map (primeRowSum primes)).sum < (budgets squareRows:ℝ) +
    leftEndpoint squareRows[0]! + rightEndpoint squareRows[7]! at h₂
  have b₁ : budgets firstRows = 1.6279018 := by decide +kernel
  have b₂ : budgets squareRows = 0.0061788 := by decide +kernel
  rw [b₁] at h₁
  rw [b₂] at h₂
  norm_num only [Rat.cast_ofScientific] at h₁ h₂
  obtain ⟨a,b,c,d⟩ := column_endpoints
  constructor <;> linarith only [h₁,h₂,a,b,c,d]

end
end ChenSections.LowerRowProof
