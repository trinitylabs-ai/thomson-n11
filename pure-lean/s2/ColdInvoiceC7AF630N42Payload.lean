import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF630N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v630 : Nat := laneScratch% 2448394522625
def v631 : Nat := laneScratch% 2448394522626
def v632 : Nat := laneScratch% 2448394522627
def v633 : Nat := laneScratch% 2448394522628
def v634 : Nat := laneScratch% 2448394522629
def v635 : Nat := laneScratch% 2448394522630
def v636 : Nat := laneScratch% 2448394522631
def v637 : Nat := laneScratch% 2448394522632
def v638 : Nat := laneScratch% 2448394522633
def v639 : Nat := laneScratch% 2448394522634
def v640 : Nat := laneScratch% 2448394522635
def v641 : Nat := laneScratch% 2448394522636
def v642 : Nat := laneScratch% 2448394522637
def v643 : Nat := laneScratch% 2448394522638
def v644 : Nat := laneScratch% 2448394522639
def v645 : Nat := laneScratch% 2448394522640
def v646 : Nat := laneScratch% 2448394522641
def v647 : Nat := laneScratch% 2448394522642
def v648 : Nat := laneScratch% 2448394522643
def v649 : Nat := laneScratch% 2448394522644
def v650 : Nat := laneScratch% 2448394522645
def v651 : Nat := laneScratch% 2448394522646
def v652 : Nat := laneScratch% 2448394522647
def v653 : Nat := laneScratch% 2448394522648
def v654 : Nat := laneScratch% 2448394522649
def v655 : Nat := laneScratch% 2448394522650
def v656 : Nat := laneScratch% 2448394522651
def v657 : Nat := laneScratch% 2448394522652
def v658 : Nat := laneScratch% 2448394522653
def v659 : Nat := laneScratch% 2448394522654
def v660 : Nat := laneScratch% 2448394522655
def v661 : Nat := laneScratch% 2448394522656
def v662 : Nat := laneScratch% 2448394522657
def v663 : Nat := laneScratch% 2448394522658
def v664 : Nat := laneScratch% 2448394522659
def v665 : Nat := laneScratch% 2448394522660
def v666 : Nat := laneScratch% 2448394522661
def v667 : Nat := laneScratch% 2448394522662
def v668 : Nat := laneScratch% 2448394522663
def v669 : Nat := laneScratch% 2448394522664
def v670 : Nat := laneScratch% 2448394522665
def v671 : Nat := laneScratch% 2448394522666
def r : Triple := ⟨(Int.ofNat (laneScratch% 2448394522667)),(Int.ofNat (laneScratch% 2448394522668)),(Int.ofNat (laneScratch% 2448394522669))⟩
def cols : List Nat := [v630,v631,v632,v633,v634,v635,v636,v637,v638,v639,v640,v641,v642,v643,v644,v645,v646,v647,v648,v649,v650,v651,v652,v653,v654,v655,v656,v657,v658,v659,v660,v661,v662,v663,v664,v665,v666,v667,v668,v669,v670,v671]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF630N42
