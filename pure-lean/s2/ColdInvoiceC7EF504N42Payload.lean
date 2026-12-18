import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF504N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v504 : Nat := laneScratch% 2516056905729
def v505 : Nat := laneScratch% 2516056905730
def v506 : Nat := laneScratch% 2516056905731
def v507 : Nat := laneScratch% 2516056905732
def v508 : Nat := laneScratch% 2516056905733
def v509 : Nat := laneScratch% 2516056905734
def v510 : Nat := laneScratch% 2516056905735
def v511 : Nat := laneScratch% 2516056905736
def v512 : Nat := laneScratch% 2516056905737
def v513 : Nat := laneScratch% 2516056905738
def v514 : Nat := laneScratch% 2516056905739
def v515 : Nat := laneScratch% 2516056905740
def v516 : Nat := laneScratch% 2516056905741
def v517 : Nat := laneScratch% 2516056905742
def v518 : Nat := laneScratch% 2516056905743
def v519 : Nat := laneScratch% 2516056905744
def v520 : Nat := laneScratch% 2516056905745
def v521 : Nat := laneScratch% 2516056905746
def v522 : Nat := laneScratch% 2516056905747
def v523 : Nat := laneScratch% 2516056905748
def v524 : Nat := laneScratch% 2516056905749
def v525 : Nat := laneScratch% 2516056905750
def v526 : Nat := laneScratch% 2516056905751
def v527 : Nat := laneScratch% 2516056905752
def v528 : Nat := laneScratch% 2516056905753
def v529 : Nat := laneScratch% 2516056905754
def v530 : Nat := laneScratch% 2516056905755
def v531 : Nat := laneScratch% 2516056905756
def v532 : Nat := laneScratch% 2516056905757
def v533 : Nat := laneScratch% 2516056905758
def v534 : Nat := laneScratch% 2516056905759
def v535 : Nat := laneScratch% 2516056905760
def v536 : Nat := laneScratch% 2516056905761
def v537 : Nat := laneScratch% 2516056905762
def v538 : Nat := laneScratch% 2516056905763
def v539 : Nat := laneScratch% 2516056905764
def v540 : Nat := laneScratch% 2516056905765
def v541 : Nat := laneScratch% 2516056905766
def v542 : Nat := laneScratch% 2516056905767
def v543 : Nat := laneScratch% 2516056905768
def v544 : Nat := laneScratch% 2516056905769
def v545 : Nat := laneScratch% 2516056905770
def r : Triple := ⟨(Int.ofNat (laneScratch% 2516056905771)),(Int.ofNat (laneScratch% 2516056905772)),(Int.ofNat (laneScratch% 2516056905773))⟩
def cols : List Nat := [v504,v505,v506,v507,v508,v509,v510,v511,v512,v513,v514,v515,v516,v517,v518,v519,v520,v521,v522,v523,v524,v525,v526,v527,v528,v529,v530,v531,v532,v533,v534,v535,v536,v537,v538,v539,v540,v541,v542,v543,v544,v545]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF504N42
