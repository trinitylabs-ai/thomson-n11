import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF798N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v798 : Nat := laneScratch% 2518523457537
def v799 : Nat := laneScratch% 2518523457538
def v800 : Nat := laneScratch% 2518523457539
def v801 : Nat := laneScratch% 2518523457540
def v802 : Nat := laneScratch% 2518523457541
def v803 : Nat := laneScratch% 2518523457542
def v804 : Nat := laneScratch% 2518523457543
def v805 : Nat := laneScratch% 2518523457544
def v806 : Nat := laneScratch% 2518523457545
def v807 : Nat := laneScratch% 2518523457546
def v808 : Nat := laneScratch% 2518523457547
def v809 : Nat := laneScratch% 2518523457548
def v810 : Nat := laneScratch% 2518523457549
def v811 : Nat := laneScratch% 2518523457550
def v812 : Nat := laneScratch% 2518523457551
def v813 : Nat := laneScratch% 2518523457552
def v814 : Nat := laneScratch% 2518523457553
def v815 : Nat := laneScratch% 2518523457554
def v816 : Nat := laneScratch% 2518523457555
def v817 : Nat := laneScratch% 2518523457556
def v818 : Nat := laneScratch% 2518523457557
def v819 : Nat := laneScratch% 2518523457558
def v820 : Nat := laneScratch% 2518523457559
def v821 : Nat := laneScratch% 2518523457560
def v822 : Nat := laneScratch% 2518523457561
def v823 : Nat := laneScratch% 2518523457562
def v824 : Nat := laneScratch% 2518523457563
def v825 : Nat := laneScratch% 2518523457564
def v826 : Nat := laneScratch% 2518523457565
def v827 : Nat := laneScratch% 2518523457566
def v828 : Nat := laneScratch% 2518523457567
def v829 : Nat := laneScratch% 2518523457568
def v830 : Nat := laneScratch% 2518523457569
def v831 : Nat := laneScratch% 2518523457570
def v832 : Nat := laneScratch% 2518523457571
def v833 : Nat := laneScratch% 2518523457572
def v834 : Nat := laneScratch% 2518523457573
def v835 : Nat := laneScratch% 2518523457574
def v836 : Nat := laneScratch% 2518523457575
def v837 : Nat := laneScratch% 2518523457576
def v838 : Nat := laneScratch% 2518523457577
def v839 : Nat := laneScratch% 2518523457578
def r : Triple := ⟨(Int.ofNat (laneScratch% 2518523457579)),(Int.ofNat (laneScratch% 2518523457580)),(Int.ofNat (laneScratch% 2518523457581))⟩
def cols : List Nat := [v798,v799,v800,v801,v802,v803,v804,v805,v806,v807,v808,v809,v810,v811,v812,v813,v814,v815,v816,v817,v818,v819,v820,v821,v822,v823,v824,v825,v826,v827,v828,v829,v830,v831,v832,v833,v834,v835,v836,v837,v838,v839]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF798N42
