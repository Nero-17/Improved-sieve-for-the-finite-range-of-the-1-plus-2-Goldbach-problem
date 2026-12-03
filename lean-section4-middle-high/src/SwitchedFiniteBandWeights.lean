import SwitchedRoundedCoordinates
import SwitchedSpectralMasses

namespace UnifiedSievePilot

open Finset

structure SwitchedFiniteBand where
  key : ℕ
  least : ℕ
  radial : ℕ
  selected : ℕ
  selectedSpaced : ℕ
  count : ℕ
  countSpaced : ℕ
deriving DecidableEq

/-- All nonempty eighth-dyadic bands of the certified cutoff at 730. -/
def switchedFiniteBands : List SwitchedFiniteBand := [
  ⟨0, 1, 1000000000000, 1000000000000, 1000000000000000000000000, 1, 1000000000000⟩,
  ⟨28, 11, 111111111112, 888888888889, 170594837262243546576880, 1, 191919191920⟩,
  ⟨30, 13, 90909090910, 909090909091, 146217418945469167196440, 1, 160839160840⟩,
  ⟨33, 17, 66666666667, 933333333334, 113464052287681045751634, 1, 121568627451⟩,
  ⟨34, 19, 58823529412, 941176470589, 101985066472553451101803, 1, 108359133127⟩,
  ⟨37, 23, 47619047620, 952380952381, 84787538203813763186434, 1, 89026915114⟩,
  ⟨39, 29, 37037037038, 962962962963, 67641076581484083061350, 1, 70242656450⟩,
  ⟨40, 31, 34482758621, 965517241380, 63365425185562502397300, 1, 65628476085⟩,
  ⟨42, 37, 28571428572, 971428571429, 53259790403394925537783, 1, 54826254827⟩,
  ⟨43, 41, 25641025642, 974358974359, 48139061273078189894325, 1, 49405878675⟩,
  ⟨44, 43, 24390243903, 975609756098, 45930578421484083394436, 1, 47078842882⟩,
  ⟨45, 47, 22222222223, 977777777778, 42069871290587339112162, 1, 43026004729⟩,
  ⟨46, 53, 19607843138, 980392156863, 37358635649029321088406, 1, 38105808362⟩,
  ⟨48, 59, 34493012193, 1965506987809, 66100055683719175138637, 2, 67260398845⟩,
  ⟨49, 67, 15384615385, 984615384616, 29617592511033895610704, 1, 30080367394⟩,
  ⟨50, 71, 28577260667, 1971422739335, 55163536864251981104841, 2, 55963336102⟩,
  ⟨51, 79, 12987012988, 987012987013, 25149928158649681569458, 1, 25480848266⟩,
  ⟨52, 83, 23839931887, 1976160068115, 46287082821325495208838, 2, 46846187685⟩,
  ⟨53, 97, 10526315790, 989473684211, 20508895679736133877831, 1, 20727075421⟩,
  ⟨54, 101, 29525809726, 2970474190277, 57623091391911450016473, 3, 58196188397⟩,
  ⟨55, 109, 18354803403, 1981645196599, 35880752352321166148804, 2, 36213205875⟩,
  ⟨56, 127, 8000000000, 992000000000, 15684535434016000000000, 1, 15811023623⟩,
  ⟨57, 131, 22458615466, 2977541384537, 44087205892716688439558, 3, 44419961429⟩,
  ⟨58, 143, 23615140587, 2794566677598, 51521077548066599588251, 3, 57626075950⟩,
  ⟨59, 157, 12662793029, 1987337206973, 24929091883176144816060, 2, 25087990630⟩,
  ⟨60, 167, 23144868972, 3976855131032, 45626359216793132696032, 4, 45892171733⟩,
  ⟨61, 187, 23062219924, 3813974817118, 50261281629004982613121, 4, 54398396067⟩,
  ⟨62, 199, 16396778841, 2826740476065, 36878627575696717326503, 3, 40373306013⟩,
  ⟨63, 221, 23764228058, 4830781226493, 51608888358486461185985, 5, 54727180519⟩,
  ⟨64, 239, 23058172835, 4689756245867, 53960165496370522950497, 5, 59200465266⟩,
  ⟨65, 257, 18852140362, 4981147859643, 37351036477518284460764, 5, 37492494096⟩,
  ⟨66, 281, 14908378700, 3855221491434, 33370739663583508704388, 4, 35366587080⟩,
  ⟨67, 307, 23981280383, 6718453965328, 54746886789970717446997, 7, 58391287795⟩,
  ⟨68, 337, 18247010657, 5843821954867, 39434172221464869007050, 6, 41302524796⟩,
  ⟨69, 367, 19837921501, 6751013449357, 45927248582174426715629, 7, 48607722318⟩,
  ⟨70, 397, 18589029487, 6728955380135, 42760027357334495246670, 7, 45547019791⟩,
  ⟨71, 431, 25790537397, 10742314995426, 56915536952770668191147, 11, 59274926672⟩,
  ⟨72, 473, 19960314016, 8636907238797, 47542051861449049684207, 9, 50686390048⟩,
  ⟨73, 517, 18615757777, 8553046076504, 46893022876335038094835, 9, 50417792499⟩,
  ⟨74, 559, 21865973620, 11651658132709, 50302484557714164005748, 12, 52800804949⟩,
  ⟨75, 611, 21598544038, 12653125640174, 49250840579012292441091, 13, 51522752633⟩,
  ⟨76, 667, 20592893405, 12415292465522, 53198552088951393006553, 13, 56736785552⟩,
  ⟨77, 727, 1379310345, 998620689656, 2749131757690554148056, 1, 2752928901⟩]

def switchedLegalCoordinates : Finset ℕ :=
  (Icc 1 730).filter fun n =>
    n.primeFactorsList.all (fun p => decide (11 ≤ p)) && decide n.primeFactorsList.Nodup

def switchedCoordinateBand (key : ℕ) : Finset ℕ :=
  switchedLegalCoordinates.filter fun n => switchedDyadicBand n = key

def switchedRadialTicks (n : ℕ) : ℕ :=
  switchedRoundedRatioProduct (10 ^ 12) (fun _ => 1) (· - 2) n.primeFactorsList

def switchedSelectedTicks (n : ℕ) : ℕ :=
  switchedRoundedRatioProduct (10 ^ 12) (· - 3) (· - 2) n.primeFactorsList

def switchedSpacingTicks (n : ℕ) : ℕ :=
  switchedRoundedRatioProduct (10 ^ 12) (fun p => 2 * p - 3) (fun p => p * (p - 2)) n.primeFactorsList

private def switchedBandCheck (band : SwitchedFiniteBand) : Bool :=
  let points := switchedCoordinateBand band.key
  decide (∀ n ∈ points, band.least ≤ n) &&
    ((∑ n ∈ points, switchedRadialTicks n) == band.radial) &&
    ((∑ n ∈ points, switchedSelectedTicks n) == band.selected) &&
    ((∑ n ∈ points, switchedSelectedTicks n * switchedSpacingTicks n) == band.selectedSpaced) &&
    (points.card == band.count) &&
    ((∑ n ∈ points, switchedSpacingTicks n) == band.countSpaced)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem switchedFiniteBands_checked :
    switchedFiniteBands.all switchedBandCheck = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem switchedFiniteBands_coverage :
    (List.range 731).all (fun n => if n ∈ switchedLegalCoordinates then
      switchedFiniteBands.any (fun band => decide (switchedDyadicBand n = band.key)) else true) = true := by
  decide +kernel

theorem switchedFiniteBand_exact (band : SwitchedFiniteBand) (member : band ∈ switchedFiniteBands) :
    let points := switchedCoordinateBand band.key
    (∀ n ∈ points, band.least ≤ n) ∧
    (∑ n ∈ points, switchedRadialTicks n) = band.radial ∧
    (∑ n ∈ points, switchedSelectedTicks n) = band.selected ∧
    (∑ n ∈ points, switchedSelectedTicks n * switchedSpacingTicks n) = band.selectedSpaced ∧
    points.card = band.count ∧
    (∑ n ∈ points, switchedSpacingTicks n) = band.countSpaced := by
  have exactCheck := List.all_eq_true.mp switchedFiniteBands_checked band member
  simpa [switchedBandCheck, and_assoc] using exactCheck

theorem switchedFiniteBand_exists {n : ℕ} (legal : n ∈ switchedLegalCoordinates) :
    ∃ band ∈ switchedFiniteBands, switchedDyadicBand n = band.key := by
  have below : n < 731 := Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp legal).1).2
  have entry := List.all_eq_true.mp switchedFiniteBands_coverage n (List.mem_range.mpr below)
  simpa only [ite_eq_left legal, List.any_eq_true, decide_eq_true_eq] using entry

#print axioms switchedFiniteBand_exact
#print axioms switchedFiniteBand_exists

end UnifiedSievePilot
