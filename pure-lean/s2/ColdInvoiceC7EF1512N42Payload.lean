import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1512N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1512 : Nat := laneScratch% 2524513654785
def v1513 : Nat := laneScratch% 2524513654786
def v1514 : Nat := laneScratch% 2524513654787
def v1515 : Nat := laneScratch% 2524513654788
def v1516 : Nat := laneScratch% 2524513654789
def v1517 : Nat := laneScratch% 2524513654790
def v1518 : Nat := laneScratch% 2524513654791
def v1519 : Nat := laneScratch% 2524513654792
def v1520 : Nat := laneScratch% 2524513654793
def v1521 : Nat := laneScratch% 2524513654794
def v1522 : Nat := laneScratch% 2524513654795
def v1523 : Nat := laneScratch% 2524513654796
def v1524 : Nat := laneScratch% 2524513654797
def v1525 : Nat := laneScratch% 2524513654798
def v1526 : Nat := laneScratch% 2524513654799
def v1527 : Nat := laneScratch% 2524513654800
def v1528 : Nat := laneScratch% 2524513654801
def v1529 : Nat := laneScratch% 2524513654802
def v1530 : Nat := laneScratch% 2524513654803
def v1531 : Nat := laneScratch% 2524513654804
def v1532 : Nat := laneScratch% 2524513654805
def v1533 : Nat := laneScratch% 2524513654806
def v1534 : Nat := laneScratch% 2524513654807
def v1535 : Nat := laneScratch% 2524513654808
def v1536 : Nat := laneScratch% 2524513654809
def v1537 : Nat := laneScratch% 2524513654810
def v1538 : Nat := laneScratch% 2524513654811
def v1539 : Nat := laneScratch% 2524513654812
def v1540 : Nat := laneScratch% 2524513654813
def v1541 : Nat := laneScratch% 2524513654814
def v1542 : Nat := laneScratch% 2524513654815
def v1543 : Nat := laneScratch% 2524513654816
def v1544 : Nat := laneScratch% 2524513654817
def v1545 : Nat := laneScratch% 2524513654818
def v1546 : Nat := laneScratch% 2524513654819
def v1547 : Nat := laneScratch% 2524513654820
def v1548 : Nat := laneScratch% 2524513654821
def v1549 : Nat := laneScratch% 2524513654822
def v1550 : Nat := laneScratch% 2524513654823
def v1551 : Nat := laneScratch% 2524513654824
def v1552 : Nat := laneScratch% 2524513654825
def v1553 : Nat := laneScratch% 2524513654826
def r : Triple := ⟨(Int.ofNat (laneScratch% 2524513654827)),(Int.ofNat (laneScratch% 2524513654828)),(Int.ofNat (laneScratch% 2524513654829))⟩
def cols : List Nat := [v1512,v1513,v1514,v1515,v1516,v1517,v1518,v1519,v1520,v1521,v1522,v1523,v1524,v1525,v1526,v1527,v1528,v1529,v1530,v1531,v1532,v1533,v1534,v1535,v1536,v1537,v1538,v1539,v1540,v1541,v1542,v1543,v1544,v1545,v1546,v1547,v1548,v1549,v1550,v1551,v1552,v1553]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1512N42
