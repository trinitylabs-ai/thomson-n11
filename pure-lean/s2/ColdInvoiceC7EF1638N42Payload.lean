import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1638N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1638 : Nat := laneScratch% 2525570748417
def v1639 : Nat := laneScratch% 2525570748418
def v1640 : Nat := laneScratch% 2525570748419
def v1641 : Nat := laneScratch% 2525570748420
def v1642 : Nat := laneScratch% 2525570748421
def v1643 : Nat := laneScratch% 2525570748422
def v1644 : Nat := laneScratch% 2525570748423
def v1645 : Nat := laneScratch% 2525570748424
def v1646 : Nat := laneScratch% 2525570748425
def v1647 : Nat := laneScratch% 2525570748426
def v1648 : Nat := laneScratch% 2525570748427
def v1649 : Nat := laneScratch% 2525570748428
def v1650 : Nat := laneScratch% 2525570748429
def v1651 : Nat := laneScratch% 2525570748430
def v1652 : Nat := laneScratch% 2525570748431
def v1653 : Nat := laneScratch% 2525570748432
def v1654 : Nat := laneScratch% 2525570748433
def v1655 : Nat := laneScratch% 2525570748434
def v1656 : Nat := laneScratch% 2525570748435
def v1657 : Nat := laneScratch% 2525570748436
def v1658 : Nat := laneScratch% 2525570748437
def v1659 : Nat := laneScratch% 2525570748438
def v1660 : Nat := laneScratch% 2525570748439
def v1661 : Nat := laneScratch% 2525570748440
def v1662 : Nat := laneScratch% 2525570748441
def v1663 : Nat := laneScratch% 2525570748442
def v1664 : Nat := laneScratch% 2525570748443
def v1665 : Nat := laneScratch% 2525570748444
def v1666 : Nat := laneScratch% 2525570748445
def v1667 : Nat := laneScratch% 2525570748446
def v1668 : Nat := laneScratch% 2525570748447
def v1669 : Nat := laneScratch% 2525570748448
def v1670 : Nat := laneScratch% 2525570748449
def v1671 : Nat := laneScratch% 2525570748450
def v1672 : Nat := laneScratch% 2525570748451
def v1673 : Nat := laneScratch% 2525570748452
def v1674 : Nat := laneScratch% 2525570748453
def v1675 : Nat := laneScratch% 2525570748454
def v1676 : Nat := laneScratch% 2525570748455
def v1677 : Nat := laneScratch% 2525570748456
def v1678 : Nat := laneScratch% 2525570748457
def v1679 : Nat := laneScratch% 2525570748458
def r : Triple := ⟨(Int.ofNat (laneScratch% 2525570748459)),(Int.ofNat (laneScratch% 2525570748460)),(Int.ofNat (laneScratch% 2525570748461))⟩
def cols : List Nat := [v1638,v1639,v1640,v1641,v1642,v1643,v1644,v1645,v1646,v1647,v1648,v1649,v1650,v1651,v1652,v1653,v1654,v1655,v1656,v1657,v1658,v1659,v1660,v1661,v1662,v1663,v1664,v1665,v1666,v1667,v1668,v1669,v1670,v1671,v1672,v1673,v1674,v1675,v1676,v1677,v1678,v1679]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1638N42
