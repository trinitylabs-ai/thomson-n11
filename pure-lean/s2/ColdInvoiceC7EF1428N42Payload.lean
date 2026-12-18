import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1428N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1428 : Nat := laneScratch% 2523808925697
def v1429 : Nat := laneScratch% 2523808925698
def v1430 : Nat := laneScratch% 2523808925699
def v1431 : Nat := laneScratch% 2523808925700
def v1432 : Nat := laneScratch% 2523808925701
def v1433 : Nat := laneScratch% 2523808925702
def v1434 : Nat := laneScratch% 2523808925703
def v1435 : Nat := laneScratch% 2523808925704
def v1436 : Nat := laneScratch% 2523808925705
def v1437 : Nat := laneScratch% 2523808925706
def v1438 : Nat := laneScratch% 2523808925707
def v1439 : Nat := laneScratch% 2523808925708
def v1440 : Nat := laneScratch% 2523808925709
def v1441 : Nat := laneScratch% 2523808925710
def v1442 : Nat := laneScratch% 2523808925711
def v1443 : Nat := laneScratch% 2523808925712
def v1444 : Nat := laneScratch% 2523808925713
def v1445 : Nat := laneScratch% 2523808925714
def v1446 : Nat := laneScratch% 2523808925715
def v1447 : Nat := laneScratch% 2523808925716
def v1448 : Nat := laneScratch% 2523808925717
def v1449 : Nat := laneScratch% 2523808925718
def v1450 : Nat := laneScratch% 2523808925719
def v1451 : Nat := laneScratch% 2523808925720
def v1452 : Nat := laneScratch% 2523808925721
def v1453 : Nat := laneScratch% 2523808925722
def v1454 : Nat := laneScratch% 2523808925723
def v1455 : Nat := laneScratch% 2523808925724
def v1456 : Nat := laneScratch% 2523808925725
def v1457 : Nat := laneScratch% 2523808925726
def v1458 : Nat := laneScratch% 2523808925727
def v1459 : Nat := laneScratch% 2523808925728
def v1460 : Nat := laneScratch% 2523808925729
def v1461 : Nat := laneScratch% 2523808925730
def v1462 : Nat := laneScratch% 2523808925731
def v1463 : Nat := laneScratch% 2523808925732
def v1464 : Nat := laneScratch% 2523808925733
def v1465 : Nat := laneScratch% 2523808925734
def v1466 : Nat := laneScratch% 2523808925735
def v1467 : Nat := laneScratch% 2523808925736
def v1468 : Nat := laneScratch% 2523808925737
def v1469 : Nat := laneScratch% 2523808925738
def r : Triple := ⟨(Int.ofNat (laneScratch% 2523808925739)),(Int.ofNat (laneScratch% 2523808925740)),(Int.ofNat (laneScratch% 2523808925741))⟩
def cols : List Nat := [v1428,v1429,v1430,v1431,v1432,v1433,v1434,v1435,v1436,v1437,v1438,v1439,v1440,v1441,v1442,v1443,v1444,v1445,v1446,v1447,v1448,v1449,v1450,v1451,v1452,v1453,v1454,v1455,v1456,v1457,v1458,v1459,v1460,v1461,v1462,v1463,v1464,v1465,v1466,v1467,v1468,v1469]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1428N42
