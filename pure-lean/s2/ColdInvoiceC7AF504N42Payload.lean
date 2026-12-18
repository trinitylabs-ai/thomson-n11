import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF504N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v504 : Nat := laneScratch% 2447337428993
def v505 : Nat := laneScratch% 2447337428994
def v506 : Nat := laneScratch% 2447337428995
def v507 : Nat := laneScratch% 2447337428996
def v508 : Nat := laneScratch% 2447337428997
def v509 : Nat := laneScratch% 2447337428998
def v510 : Nat := laneScratch% 2447337428999
def v511 : Nat := laneScratch% 2447337429000
def v512 : Nat := laneScratch% 2447337429001
def v513 : Nat := laneScratch% 2447337429002
def v514 : Nat := laneScratch% 2447337429003
def v515 : Nat := laneScratch% 2447337429004
def v516 : Nat := laneScratch% 2447337429005
def v517 : Nat := laneScratch% 2447337429006
def v518 : Nat := laneScratch% 2447337429007
def v519 : Nat := laneScratch% 2447337429008
def v520 : Nat := laneScratch% 2447337429009
def v521 : Nat := laneScratch% 2447337429010
def v522 : Nat := laneScratch% 2447337429011
def v523 : Nat := laneScratch% 2447337429012
def v524 : Nat := laneScratch% 2447337429013
def v525 : Nat := laneScratch% 2447337429014
def v526 : Nat := laneScratch% 2447337429015
def v527 : Nat := laneScratch% 2447337429016
def v528 : Nat := laneScratch% 2447337429017
def v529 : Nat := laneScratch% 2447337429018
def v530 : Nat := laneScratch% 2447337429019
def v531 : Nat := laneScratch% 2447337429020
def v532 : Nat := laneScratch% 2447337429021
def v533 : Nat := laneScratch% 2447337429022
def v534 : Nat := laneScratch% 2447337429023
def v535 : Nat := laneScratch% 2447337429024
def v536 : Nat := laneScratch% 2447337429025
def v537 : Nat := laneScratch% 2447337429026
def v538 : Nat := laneScratch% 2447337429027
def v539 : Nat := laneScratch% 2447337429028
def v540 : Nat := laneScratch% 2447337429029
def v541 : Nat := laneScratch% 2447337429030
def v542 : Nat := laneScratch% 2447337429031
def v543 : Nat := laneScratch% 2447337429032
def v544 : Nat := laneScratch% 2447337429033
def v545 : Nat := laneScratch% 2447337429034
def r : Triple := ⟨(Int.ofNat (laneScratch% 2447337429035)),(Int.ofNat (laneScratch% 2447337429036)),(Int.ofNat (laneScratch% 2447337429037))⟩
def cols : List Nat := [v504,v505,v506,v507,v508,v509,v510,v511,v512,v513,v514,v515,v516,v517,v518,v519,v520,v521,v522,v523,v524,v525,v526,v527,v528,v529,v530,v531,v532,v533,v534,v535,v536,v537,v538,v539,v540,v541,v542,v543,v544,v545]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF504N42
