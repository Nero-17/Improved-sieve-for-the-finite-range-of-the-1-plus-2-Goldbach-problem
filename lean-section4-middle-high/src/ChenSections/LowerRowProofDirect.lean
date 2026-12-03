import ChenSections.LowerRowProofBinData
import ChenSections.LowerRowProofFinite

namespace ChenSections.LowerRowProof
open DirectData
noncomputable section
private instance : Inhabited Row := ⟨⟨0,0,0,0,0,false,0⟩⟩

private def direct1_0 : RowPlan :=
  ⟨59,169,⟨200671460589603/200000000000000,15709028711/500000000000000,2735189597/1000000000000000⟩,rowBlocks1_0,false,235544242376⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_0_pass : planCheck firstRows[0]! direct1_0 = true := by decide +kernel
private theorem direct1_0_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[0]! ≤ (235544242376:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_0 direct1_0_pass rowBlocks1_0_ok

private def direct1_1 : RowPlan :=
  ⟨169,587,⟨1006588685207307/1000000000000000,550756293/31250000000000,1752413781/1000000000000000⟩,rowBlocks1_1,false,210040488088⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_1_pass : planCheck firstRows[1]! direct1_1 = true := by decide +kernel
private theorem direct1_1_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[1]! ≤ (210040488088:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_1 direct1_1_pass rowBlocks1_1_ok

private def direct1_2 : RowPlan :=
  ⟨587,1809,⟨506813576248439/500000000000000,1225053777/125000000000000,1122567823/1000000000000000⟩,rowBlocks1_2,false,169205571536⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_2_pass : planCheck firstRows[2]! direct1_2 = true := by decide +kernel
private theorem direct1_2_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[2]! ≤ (169205571536:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_2 direct1_2_pass rowBlocks1_2_ok

private def direct1_3 : RowPlan :=
  ⟨1809,8104,⟨1028068983020123/1000000000000000,5381396643/1000000000000000,359876109/500000000000000⟩,rowBlocks1_3,false,194684175513⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_3_pass : planCheck firstRows[3]! direct1_3 = true := by decide +kernel
private theorem direct1_3_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[3]! ≤ (194684175513:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_3 direct1_3_pass rowBlocks1_3_ok

private def direct1_4 : RowPlan :=
  ⟨8104,13360,⟨542369477714183/500000000000000,1288646379/500000000000000,41090657/100000000000000⟩,rowBlocks1_4,false,62474725417⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_4_pass : planCheck firstRows[4]! direct1_4 = true := by decide +kernel
private theorem direct1_4_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[4]! ≤ (62474725417:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_4 direct1_4_pass rowBlocks1_4_ok

private def direct1_5 : RowPlan :=
  ⟨13360,22027,⟨279550985829461/250000000000000,1683977957/1000000000000000,142384459/500000000000000⟩,rowBlocks1_5,false,61218349870⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_5_pass : planCheck firstRows[5]! direct1_5 = true := by decide +kernel
private theorem direct1_5_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[5]! ≤ (61218349870:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_5 direct1_5_pass rowBlocks1_5_ok

private def direct1_6 : RowPlan :=
  ⟨22027,46631,⟨290644011116011/250000000000000,995477553/1000000000000000,182866159/1000000000000000⟩,rowBlocks1_6,false,91149219807⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_6_pass : planCheck firstRows[6]! direct1_6 = true := by decide +kernel
private theorem direct1_6_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[6]! ≤ (91149219807:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_6 direct1_6_pass rowBlocks1_6_ok

private def direct1_7 : RowPlan :=
  ⟨46631,98716,⟨1229955068431577/1000000000000000,508240891/1000000000000000,10525559/100000000000000⟩,rowBlocks1_7,false,91308034327⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_7_pass : planCheck firstRows[7]! direct1_7 = true := by decide +kernel
private theorem direct1_7_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[7]! ≤ (91308034327:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_7 direct1_7_pass rowBlocks1_7_ok

private def direct1_8 : RowPlan :=
  ⟨98716,162755,⟨32005940377491/25000000000000,335040703/1000000000000000,9431459/125000000000000⟩,rowBlocks1_8,false,61445962079⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_8_pass : planCheck firstRows[8]! direct1_8 = true := by decide +kernel
private theorem direct1_8_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[8]! ≤ (61445962079:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_8 direct1_8_pass rowBlocks1_8_ok

private def direct1_9 : RowPlan :=
  ⟨162755,268338,⟨269622505391411/200000000000000,101834889/500000000000000,5142543/100000000000000⟩,rowBlocks1_9,false,62523370773⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_9_pass : planCheck firstRows[9]! direct1_9 = true := by decide +kernel
private theorem direct1_9_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[9]! ≤ (62523370773:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_9 direct1_9_pass rowBlocks1_9_ok

private def direct1_10 : RowPlan :=
  ⟨268338,344552,⟨1432595156410887/1000000000000000,26951187/250000000000000,204571/6250000000000⟩,rowBlocks1_10,false,31655014720⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_10_pass : planCheck firstRows[10]! direct1_10 = true := by decide +kernel
private theorem direct1_10_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[10]! ≤ (31655014720:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_10 direct1_10_pass rowBlocks1_10_ok

private def direct1_11 : RowPlan :=
  ⟨344552,568071,⟨364888145440059/250000000000000,80674633/1000000000000000,2894279/100000000000000⟩,rowBlocks1_11,false,64249452921⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_11_pass : planCheck firstRows[11]! direct1_11 = true := by decide +kernel
private theorem direct1_11_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[11]! ≤ (64249452921:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_11 direct1_11_pass rowBlocks1_11_ok

private def direct1_12 : RowPlan :=
  ⟨568071,1202605,⟨62849334230163/40000000000000,38715403/1000000000000000,9136227/500000000000000⟩,rowBlocks1_12,false,100650769150⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_12_pass : planCheck firstRows[12]! direct1_12 = true := by decide +kernel
private theorem direct1_12_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[12]! ≤ (100650769150:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_12 direct1_12_pass rowBlocks1_12_ok

private def direct1_13 : RowPlan :=
  ⟨1202605,3943188,⟨346595588751653/200000000000000,13031483/1000000000000000,10791229/1000000000000000⟩,rowBlocks1_13,false,174674097465⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct1_13_pass : planCheck firstRows[13]! direct1_13 = true := by decide +kernel
private theorem direct1_13_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P firstRows[13]! ≤ (174674097465:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct1_13 direct1_13_pass rowBlocks1_13_ok

private def direct2_0 : RowPlan :=
  ⟨59,116,⟨1028068983020123/1000000000000000,5381396643/1000000000000000,287900687/200000000000000⟩,rowBlocks2_0,false,2445114756⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct2_0_pass : planCheck squareRows[0]! direct2_0 = true := by decide +kernel
private theorem direct2_0_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P squareRows[0]! ≤ (2445114756:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct2_0 direct2_0_pass rowBlocks2_0_ok

private def direct2_1 : RowPlan :=
  ⟨116,245,⟨290644011116011/250000000000000,995477553/1000000000000000,182865659/500000000000000⟩,rowBlocks2_1,false,1004380038⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct2_1_pass : planCheck squareRows[1]! direct2_1 = true := by decide +kernel
private theorem direct2_1_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P squareRows[1]! ≤ (1004380038:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct2_1 direct2_1_pass rowBlocks2_1_ok

private def direct2_2 : RowPlan :=
  ⟨245,519,⟨32005940377491/25000000000000,335040703/1000000000000000,150902343/1000000000000000⟩,rowBlocks2_2,false,522256241⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct2_2_pass : planCheck squareRows[2]! direct2_2 = true := by decide +kernel
private theorem direct2_2_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P squareRows[2]! ≤ (522256241:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct2_2 direct2_2_pass rowBlocks2_2_ok

private def direct2_3 : RowPlan :=
  ⟨519,1809,⟨62849334230163/40000000000000,38715403/1000000000000000,36543907/1000000000000000⟩,rowBlocks2_3,false,386800465⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct2_3_pass : planCheck squareRows[3]! direct2_3 = true := by decide +kernel
private theorem direct2_3_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P squareRows[3]! ≤ (386800465:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct2_3 direct2_3_pass rowBlocks2_3_ok

private def direct2_4 : RowPlan :=
  ⟨1809,4915,⟨1039786758532957/500000000000000,304049/200000000000000,6474637/500000000000000⟩,rowBlocks2_4,false,136553672⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct2_4_pass : planCheck squareRows[4]! direct2_4 = true := by decide +kernel
private theorem direct2_4_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P squareRows[4]! ≤ (136553672:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct2_4 direct2_4_pass rowBlocks2_4_ok

private def direct2_5 : RowPlan :=
  ⟨4915,28283,⟨2772764678925217/1000000000000000,0,8633183/1000000000000000⟩,rowBlocks2_5,false,268117827⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct2_5_pass : planCheck squareRows[5]! direct2_5 = true := by decide +kernel
private theorem direct2_5_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P squareRows[5]! ≤ (268117827:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct2_5 direct2_5_pass rowBlocks2_5_ok

private def direct2_6 : RowPlan :=
  ⟨28283,1202605,⟨29807220178697393/250000000000000,0,0⟩,rowBlocks2_6,false,388825476⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct2_6_pass : planCheck squareRows[6]! direct2_6 = true := by decide +kernel
private theorem direct2_6_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P squareRows[6]! ≤ (388825476:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct2_6 direct2_6_pass rowBlocks2_6_ok

private def direct2_7 : RowPlan :=
  ⟨1202605,1202605,⟨29807220178697393/250000000000000,0,0⟩,rowBlocks2_7,true,99783470⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private theorem direct2_7_pass : planCheck squareRows[7]! direct2_7 = true := by decide +kernel
private theorem direct2_7_cost (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeRowSum P squareRows[7]! ≤ (99783470:ℝ)/10^12 :=
  primeRowSum_of_plan P hP divisors _ direct2_7 direct2_7_pass rowBlocks2_7_ok

/-- The ordinary prime sums of Section 2, directly bounded for every finite set of
primes by a checked segmented sieve and the telescoping square tail. -/
theorem prime_columns_direct_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (firstRows.map (primeRowSum P)).sum/2 ≤ 0.805411737021 ∧
    (squareRows.map (primeRowSum P)).sum ≤ 0.005251831945 := by
  constructor
  · change (primeRowSum P firstRows[0]! + (primeRowSum P firstRows[1]! + (primeRowSum P firstRows[2]! + (primeRowSum P firstRows[3]! + (primeRowSum P firstRows[4]! + (primeRowSum P firstRows[5]! + (primeRowSum P firstRows[6]! + (primeRowSum P firstRows[7]! + (primeRowSum P firstRows[8]! + (primeRowSum P firstRows[9]! + (primeRowSum P firstRows[10]! + (primeRowSum P firstRows[11]! + (primeRowSum P firstRows[12]! + (primeRowSum P firstRows[13]! + (0)))))))))))))))/2 ≤ 0.805411737021
    linarith only [direct1_0_cost P hP, direct1_1_cost P hP, direct1_2_cost P hP, direct1_3_cost P hP, direct1_4_cost P hP, direct1_5_cost P hP, direct1_6_cost P hP, direct1_7_cost P hP, direct1_8_cost P hP, direct1_9_cost P hP, direct1_10_cost P hP, direct1_11_cost P hP, direct1_12_cost P hP, direct1_13_cost P hP]
  · change (primeRowSum P squareRows[0]! + (primeRowSum P squareRows[1]! + (primeRowSum P squareRows[2]! + (primeRowSum P squareRows[3]! + (primeRowSum P squareRows[4]! + (primeRowSum P squareRows[5]! + (primeRowSum P squareRows[6]! + (primeRowSum P squareRows[7]! + (0))))))))) ≤ 0.005251831945
    linarith only [direct2_0_cost P hP, direct2_1_cost P hP, direct2_2_cost P hP, direct2_3_cost P hP, direct2_4_cost P hP, direct2_5_cost P hP, direct2_6_cost P hP, direct2_7_cost P hP]

theorem prime_columns_unconditional (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (firstRows.map (primeRowSum P)).sum/2 < 0.80630 ∧
    (squareRows.map (primeRowSum P)).sum < 0.00586 := by
  obtain ⟨hfirst,hsquare⟩ := prime_columns_direct_bounds P hP
  exact ⟨hfirst.trans_lt (by norm_num),hsquare.trans_lt (by norm_num)⟩

end
end ChenSections.LowerRowProof
