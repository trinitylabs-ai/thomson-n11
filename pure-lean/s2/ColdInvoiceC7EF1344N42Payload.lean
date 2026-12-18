import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1344N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1344 : Nat := laneScratch% 2523104196609
def v1345 : Nat := laneScratch% 2523104196610
def v1346 : Nat := laneScratch% 2523104196611
def v1347 : Nat := laneScratch% 2523104196612
def v1348 : Nat := laneScratch% 2523104196613
def v1349 : Nat := laneScratch% 2523104196614
def v1350 : Nat := laneScratch% 2523104196615
def v1351 : Nat := laneScratch% 2523104196616
def v1352 : Nat := laneScratch% 2523104196617
def v1353 : Nat := laneScratch% 2523104196618
def v1354 : Nat := laneScratch% 2523104196619
def v1355 : Nat := laneScratch% 2523104196620
def v1356 : Nat := laneScratch% 2523104196621
def v1357 : Nat := laneScratch% 2523104196622
def v1358 : Nat := laneScratch% 2523104196623
def v1359 : Nat := laneScratch% 2523104196624
def v1360 : Nat := laneScratch% 2523104196625
def v1361 : Nat := laneScratch% 2523104196626
def v1362 : Nat := laneScratch% 2523104196627
def v1363 : Nat := laneScratch% 2523104196628
def v1364 : Nat := laneScratch% 2523104196629
def v1365 : Nat := laneScratch% 2523104196630
def v1366 : Nat := laneScratch% 2523104196631
def v1367 : Nat := laneScratch% 2523104196632
def v1368 : Nat := laneScratch% 2523104196633
def v1369 : Nat := laneScratch% 2523104196634
def v1370 : Nat := laneScratch% 2523104196635
def v1371 : Nat := laneScratch% 2523104196636
def v1372 : Nat := laneScratch% 2523104196637
def v1373 : Nat := laneScratch% 2523104196638
def v1374 : Nat := laneScratch% 2523104196639
def v1375 : Nat := laneScratch% 2523104196640
def v1376 : Nat := laneScratch% 2523104196641
def v1377 : Nat := laneScratch% 2523104196642
def v1378 : Nat := laneScratch% 2523104196643
def v1379 : Nat := laneScratch% 2523104196644
def v1380 : Nat := laneScratch% 2523104196645
def v1381 : Nat := laneScratch% 2523104196646
def v1382 : Nat := laneScratch% 2523104196647
def v1383 : Nat := laneScratch% 2523104196648
def v1384 : Nat := laneScratch% 2523104196649
def v1385 : Nat := laneScratch% 2523104196650
def r : Triple := ⟨(Int.ofNat (laneScratch% 2523104196651)),(Int.ofNat (laneScratch% 2523104196652)),(Int.ofNat (laneScratch% 2523104196653))⟩
def cols : List Nat := [v1344,v1345,v1346,v1347,v1348,v1349,v1350,v1351,v1352,v1353,v1354,v1355,v1356,v1357,v1358,v1359,v1360,v1361,v1362,v1363,v1364,v1365,v1366,v1367,v1368,v1369,v1370,v1371,v1372,v1373,v1374,v1375,v1376,v1377,v1378,v1379,v1380,v1381,v1382,v1383,v1384,v1385]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1344N42
