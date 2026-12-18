import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1596N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1596 : Nat := laneScratch% 2525218383873
def v1597 : Nat := laneScratch% 2525218383874
def v1598 : Nat := laneScratch% 2525218383875
def v1599 : Nat := laneScratch% 2525218383876
def v1600 : Nat := laneScratch% 2525218383877
def v1601 : Nat := laneScratch% 2525218383878
def v1602 : Nat := laneScratch% 2525218383879
def v1603 : Nat := laneScratch% 2525218383880
def v1604 : Nat := laneScratch% 2525218383881
def v1605 : Nat := laneScratch% 2525218383882
def v1606 : Nat := laneScratch% 2525218383883
def v1607 : Nat := laneScratch% 2525218383884
def v1608 : Nat := laneScratch% 2525218383885
def v1609 : Nat := laneScratch% 2525218383886
def v1610 : Nat := laneScratch% 2525218383887
def v1611 : Nat := laneScratch% 2525218383888
def v1612 : Nat := laneScratch% 2525218383889
def v1613 : Nat := laneScratch% 2525218383890
def v1614 : Nat := laneScratch% 2525218383891
def v1615 : Nat := laneScratch% 2525218383892
def v1616 : Nat := laneScratch% 2525218383893
def v1617 : Nat := laneScratch% 2525218383894
def v1618 : Nat := laneScratch% 2525218383895
def v1619 : Nat := laneScratch% 2525218383896
def v1620 : Nat := laneScratch% 2525218383897
def v1621 : Nat := laneScratch% 2525218383898
def v1622 : Nat := laneScratch% 2525218383899
def v1623 : Nat := laneScratch% 2525218383900
def v1624 : Nat := laneScratch% 2525218383901
def v1625 : Nat := laneScratch% 2525218383902
def v1626 : Nat := laneScratch% 2525218383903
def v1627 : Nat := laneScratch% 2525218383904
def v1628 : Nat := laneScratch% 2525218383905
def v1629 : Nat := laneScratch% 2525218383906
def v1630 : Nat := laneScratch% 2525218383907
def v1631 : Nat := laneScratch% 2525218383908
def v1632 : Nat := laneScratch% 2525218383909
def v1633 : Nat := laneScratch% 2525218383910
def v1634 : Nat := laneScratch% 2525218383911
def v1635 : Nat := laneScratch% 2525218383912
def v1636 : Nat := laneScratch% 2525218383913
def v1637 : Nat := laneScratch% 2525218383914
def r : Triple := ⟨(Int.ofNat (laneScratch% 2525218383915)),(Int.ofNat (laneScratch% 2525218383916)),(Int.ofNat (laneScratch% 2525218383917))⟩
def cols : List Nat := [v1596,v1597,v1598,v1599,v1600,v1601,v1602,v1603,v1604,v1605,v1606,v1607,v1608,v1609,v1610,v1611,v1612,v1613,v1614,v1615,v1616,v1617,v1618,v1619,v1620,v1621,v1622,v1623,v1624,v1625,v1626,v1627,v1628,v1629,v1630,v1631,v1632,v1633,v1634,v1635,v1636,v1637]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1596N42
