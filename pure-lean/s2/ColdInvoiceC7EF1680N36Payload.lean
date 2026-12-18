import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1680N36
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1680 : Nat := laneScratch% 2525923106817
def v1681 : Nat := laneScratch% 2525923106818
def v1682 : Nat := laneScratch% 2525923106819
def v1683 : Nat := laneScratch% 2525923106820
def v1684 : Nat := laneScratch% 2525923106821
def v1685 : Nat := laneScratch% 2525923106822
def v1686 : Nat := laneScratch% 2525923106823
def v1687 : Nat := laneScratch% 2525923106824
def v1688 : Nat := laneScratch% 2525923106825
def v1689 : Nat := laneScratch% 2525923106826
def v1690 : Nat := laneScratch% 2525923106827
def v1691 : Nat := laneScratch% 2525923106828
def v1692 : Nat := laneScratch% 2525923106829
def v1693 : Nat := laneScratch% 2525923106830
def v1694 : Nat := laneScratch% 2525923106831
def v1695 : Nat := laneScratch% 2525923106832
def v1696 : Nat := laneScratch% 2525923106833
def v1697 : Nat := laneScratch% 2525923106834
def v1698 : Nat := laneScratch% 2525923106835
def v1699 : Nat := laneScratch% 2525923106836
def v1700 : Nat := laneScratch% 2525923106837
def v1701 : Nat := laneScratch% 2525923106838
def v1702 : Nat := laneScratch% 2525923106839
def v1703 : Nat := laneScratch% 2525923106840
def v1704 : Nat := laneScratch% 2525923106841
def v1705 : Nat := laneScratch% 2525923106842
def v1706 : Nat := laneScratch% 2525923106843
def v1707 : Nat := laneScratch% 2525923106844
def v1708 : Nat := laneScratch% 2525923106845
def v1709 : Nat := laneScratch% 2525923106846
def v1710 : Nat := laneScratch% 2525923106847
def v1711 : Nat := laneScratch% 2525923106848
def v1712 : Nat := laneScratch% 2525923106849
def v1713 : Nat := laneScratch% 2525923106850
def v1714 : Nat := laneScratch% 2525923106851
def v1715 : Nat := laneScratch% 2525923106852
def r : Triple := ⟨(Int.ofNat (laneScratch% 2525923106853)),(Int.ofNat (laneScratch% 2525923106854)),(Int.ofNat (laneScratch% 2525923106855))⟩
def cols : List Nat := [v1680,v1681,v1682,v1683,v1684,v1685,v1686,v1687,v1688,v1689,v1690,v1691,v1692,v1693,v1694,v1695,v1696,v1697,v1698,v1699,v1700,v1701,v1702,v1703,v1704,v1705,v1706,v1707,v1708,v1709,v1710,v1711,v1712,v1713,v1714,v1715]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1680N36
