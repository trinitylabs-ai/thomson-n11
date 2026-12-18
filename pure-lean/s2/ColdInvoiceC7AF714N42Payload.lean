import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF714N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v714 : Nat := laneScratch% 2449099251713
def v715 : Nat := laneScratch% 2449099251714
def v716 : Nat := laneScratch% 2449099251715
def v717 : Nat := laneScratch% 2449099251716
def v718 : Nat := laneScratch% 2449099251717
def v719 : Nat := laneScratch% 2449099251718
def v720 : Nat := laneScratch% 2449099251719
def v721 : Nat := laneScratch% 2449099251720
def v722 : Nat := laneScratch% 2449099251721
def v723 : Nat := laneScratch% 2449099251722
def v724 : Nat := laneScratch% 2449099251723
def v725 : Nat := laneScratch% 2449099251724
def v726 : Nat := laneScratch% 2449099251725
def v727 : Nat := laneScratch% 2449099251726
def v728 : Nat := laneScratch% 2449099251727
def v729 : Nat := laneScratch% 2449099251728
def v730 : Nat := laneScratch% 2449099251729
def v731 : Nat := laneScratch% 2449099251730
def v732 : Nat := laneScratch% 2449099251731
def v733 : Nat := laneScratch% 2449099251732
def v734 : Nat := laneScratch% 2449099251733
def v735 : Nat := laneScratch% 2449099251734
def v736 : Nat := laneScratch% 2449099251735
def v737 : Nat := laneScratch% 2449099251736
def v738 : Nat := laneScratch% 2449099251737
def v739 : Nat := laneScratch% 2449099251738
def v740 : Nat := laneScratch% 2449099251739
def v741 : Nat := laneScratch% 2449099251740
def v742 : Nat := laneScratch% 2449099251741
def v743 : Nat := laneScratch% 2449099251742
def v744 : Nat := laneScratch% 2449099251743
def v745 : Nat := laneScratch% 2449099251744
def v746 : Nat := laneScratch% 2449099251745
def v747 : Nat := laneScratch% 2449099251746
def v748 : Nat := laneScratch% 2449099251747
def v749 : Nat := laneScratch% 2449099251748
def v750 : Nat := laneScratch% 2449099251749
def v751 : Nat := laneScratch% 2449099251750
def v752 : Nat := laneScratch% 2449099251751
def v753 : Nat := laneScratch% 2449099251752
def v754 : Nat := laneScratch% 2449099251753
def v755 : Nat := laneScratch% 2449099251754
def r : Triple := ⟨(Int.ofNat (laneScratch% 2449099251755)),(Int.ofNat (laneScratch% 2449099251756)),(Int.ofNat (laneScratch% 2449099251757))⟩
def cols : List Nat := [v714,v715,v716,v717,v718,v719,v720,v721,v722,v723,v724,v725,v726,v727,v728,v729,v730,v731,v732,v733,v734,v735,v736,v737,v738,v739,v740,v741,v742,v743,v744,v745,v746,v747,v748,v749,v750,v751,v752,v753,v754,v755]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF714N42
