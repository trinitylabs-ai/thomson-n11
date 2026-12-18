import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF798N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v798 : Nat := laneScratch% 2449803980801
def v799 : Nat := laneScratch% 2449803980802
def v800 : Nat := laneScratch% 2449803980803
def v801 : Nat := laneScratch% 2449803980804
def v802 : Nat := laneScratch% 2449803980805
def v803 : Nat := laneScratch% 2449803980806
def v804 : Nat := laneScratch% 2449803980807
def v805 : Nat := laneScratch% 2449803980808
def v806 : Nat := laneScratch% 2449803980809
def v807 : Nat := laneScratch% 2449803980810
def v808 : Nat := laneScratch% 2449803980811
def v809 : Nat := laneScratch% 2449803980812
def v810 : Nat := laneScratch% 2449803980813
def v811 : Nat := laneScratch% 2449803980814
def v812 : Nat := laneScratch% 2449803980815
def v813 : Nat := laneScratch% 2449803980816
def v814 : Nat := laneScratch% 2449803980817
def v815 : Nat := laneScratch% 2449803980818
def v816 : Nat := laneScratch% 2449803980819
def v817 : Nat := laneScratch% 2449803980820
def v818 : Nat := laneScratch% 2449803980821
def v819 : Nat := laneScratch% 2449803980822
def v820 : Nat := laneScratch% 2449803980823
def v821 : Nat := laneScratch% 2449803980824
def v822 : Nat := laneScratch% 2449803980825
def v823 : Nat := laneScratch% 2449803980826
def v824 : Nat := laneScratch% 2449803980827
def v825 : Nat := laneScratch% 2449803980828
def v826 : Nat := laneScratch% 2449803980829
def v827 : Nat := laneScratch% 2449803980830
def v828 : Nat := laneScratch% 2449803980831
def v829 : Nat := laneScratch% 2449803980832
def v830 : Nat := laneScratch% 2449803980833
def v831 : Nat := laneScratch% 2449803980834
def v832 : Nat := laneScratch% 2449803980835
def v833 : Nat := laneScratch% 2449803980836
def v834 : Nat := laneScratch% 2449803980837
def v835 : Nat := laneScratch% 2449803980838
def v836 : Nat := laneScratch% 2449803980839
def v837 : Nat := laneScratch% 2449803980840
def v838 : Nat := laneScratch% 2449803980841
def v839 : Nat := laneScratch% 2449803980842
def r : Triple := ⟨(Int.ofNat (laneScratch% 2449803980843)),(Int.ofNat (laneScratch% 2449803980844)),(Int.ofNat (laneScratch% 2449803980845))⟩
def cols : List Nat := [v798,v799,v800,v801,v802,v803,v804,v805,v806,v807,v808,v809,v810,v811,v812,v813,v814,v815,v816,v817,v818,v819,v820,v821,v822,v823,v824,v825,v826,v827,v828,v829,v830,v831,v832,v833,v834,v835,v836,v837,v838,v839]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF798N42
