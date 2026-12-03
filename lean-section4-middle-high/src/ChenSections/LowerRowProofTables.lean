import ChenSections.LowerRowProofNumbers
import ChenSections.LowerRowProofVariation
namespace ChenSections.LowerRowProof
open Real intervalIntegral
noncomputable section
private instance : Inhabited Row := ⟨⟨0,0,0,0,0,false,0⟩⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
/-- The Lean kernel checks the directional enclosures, derivative tests and
printed decimal bound for all fourteen first-power rows and eight square rows. -/
theorem all_rows_certified :
    ((withPrevious firstRows) ++ (withPrevious squareRows)).all certified = true := by
  decide +kernel

theorem row_integral_variation_jump_lt (p : Option Row) (r : Row)
    (h : (p,r) ∈ withPrevious firstRows ++ withPrevious squareRows) :
    (∫ t in (r.u:ℝ)..r.w, weight r.j r.coeff t / t) +
      (∫ t in (r.u:ℝ)..r.w, rho t * |deriv (weight r.j r.coeff) t|) +
      leftJump r p < (r.budget:ℝ) := by
  obtain ⟨hu,hw,hA,hC,hD,hbound⟩ := certificate_sound p r (List.all_eq_true.mp all_rows_certified (p,r) h)
  have hi := integral_le r.j r.coeff (by linarith : 0 < (r.u:ℝ)) hw hA hC
  have hv := variation_le r.j r.coeff (payPositive r) (payNegative r) hu hw hA hC hD
    (left_sign r) (right_sign r)
  unfold rowEnvelope at hbound
  linarith

private def endPass (e : Bound x) (limit : ℚ) : Bool := e.valid && decide (e.hi < limit)

private theorem endPass_sound {x : ℝ} (e : Bound x) (v : ℚ) (h : endPass e v = true) : x < (v:ℝ) := by
  obtain ⟨hv,hhi⟩ := Bool.and_eq_true_iff.mp h
  exact (e.sound hv).2.trans_lt (Rat.cast_lt.mpr (of_decide_eq_true hhi))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem endpoint_tests :
    endPass (leftEndpointBox firstRows[0]!) (-0.01754702) = true ∧
    endPass (rightEndpointBox firstRows[13]!) 0.00223075 = true ∧
    endPass (leftEndpointBox squareRows[0]!) (-0.00031979) = true ∧
    endPass (rightEndpointBox squareRows[7]!) 0.00000001 = true := by
  decide +kernel

theorem column_endpoints :
    leftEndpoint firstRows[0]! < -0.01754702 ∧ rightEndpoint firstRows[13]! < 0.00223075 ∧
    leftEndpoint squareRows[0]! < -0.00031979 ∧ rightEndpoint squareRows[7]! < 0.00000001 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := endpoint_tests
  refine ⟨?_,?_,?_,?_⟩
  · simpa using endPass_sound _ _ h₁
  · simpa using endPass_sound _ _ h₂
  · simpa using endPass_sound _ _ h₃
  · simpa using endPass_sound _ _ h₄
end
end ChenSections.LowerRowProof

