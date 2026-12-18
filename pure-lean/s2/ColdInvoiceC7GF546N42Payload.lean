import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF546N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v546 : Nat := laneScratch% 2585128747009
def v547 : Nat := laneScratch% 2585128747010
def v548 : Nat := laneScratch% 2585128747011
def v549 : Nat := laneScratch% 2585128747012
def v550 : Nat := laneScratch% 2585128747013
def v551 : Nat := laneScratch% 2585128747014
def v552 : Nat := laneScratch% 2585128747015
def v553 : Nat := laneScratch% 2585128747016
def v554 : Nat := laneScratch% 2585128747017
def v555 : Nat := laneScratch% 2585128747018
def v556 : Nat := laneScratch% 2585128747019
def v557 : Nat := laneScratch% 2585128747020
def v558 : Nat := laneScratch% 2585128747021
def v559 : Nat := laneScratch% 2585128747022
def v560 : Nat := laneScratch% 2585128747023
def v561 : Nat := laneScratch% 2585128747024
def v562 : Nat := laneScratch% 2585128747025
def v563 : Nat := laneScratch% 2585128747026
def v564 : Nat := laneScratch% 2585128747027
def v565 : Nat := laneScratch% 2585128747028
def v566 : Nat := laneScratch% 2585128747029
def v567 : Nat := laneScratch% 2585128747030
def v568 : Nat := laneScratch% 2585128747031
def v569 : Nat := laneScratch% 2585128747032
def v570 : Nat := laneScratch% 2585128747033
def v571 : Nat := laneScratch% 2585128747034
def v572 : Nat := laneScratch% 2585128747035
def v573 : Nat := laneScratch% 2585128747036
def v574 : Nat := laneScratch% 2585128747037
def v575 : Nat := laneScratch% 2585128747038
def v576 : Nat := laneScratch% 2585128747039
def v577 : Nat := laneScratch% 2585128747040
def v578 : Nat := laneScratch% 2585128747041
def v579 : Nat := laneScratch% 2585128747042
def v580 : Nat := laneScratch% 2585128747043
def v581 : Nat := laneScratch% 2585128747044
def v582 : Nat := laneScratch% 2585128747045
def v583 : Nat := laneScratch% 2585128747046
def v584 : Nat := laneScratch% 2585128747047
def v585 : Nat := laneScratch% 2585128747048
def v586 : Nat := laneScratch% 2585128747049
def v587 : Nat := laneScratch% 2585128747050
def r : Triple := ⟨(Int.ofNat (laneScratch% 2585128747051)),(Int.ofNat (laneScratch% 2585128747052)),(Int.ofNat (laneScratch% 2585128747053))⟩
def cols : List Nat := [v546,v547,v548,v549,v550,v551,v552,v553,v554,v555,v556,v557,v558,v559,v560,v561,v562,v563,v564,v565,v566,v567,v568,v569,v570,v571,v572,v573,v574,v575,v576,v577,v578,v579,v580,v581,v582,v583,v584,v585,v586,v587]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF546N42
