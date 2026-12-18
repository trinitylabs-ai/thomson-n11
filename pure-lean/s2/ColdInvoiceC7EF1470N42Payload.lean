import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1470N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1470 : Nat := laneScratch% 2524161290241
def v1471 : Nat := laneScratch% 2524161290242
def v1472 : Nat := laneScratch% 2524161290243
def v1473 : Nat := laneScratch% 2524161290244
def v1474 : Nat := laneScratch% 2524161290245
def v1475 : Nat := laneScratch% 2524161290246
def v1476 : Nat := laneScratch% 2524161290247
def v1477 : Nat := laneScratch% 2524161290248
def v1478 : Nat := laneScratch% 2524161290249
def v1479 : Nat := laneScratch% 2524161290250
def v1480 : Nat := laneScratch% 2524161290251
def v1481 : Nat := laneScratch% 2524161290252
def v1482 : Nat := laneScratch% 2524161290253
def v1483 : Nat := laneScratch% 2524161290254
def v1484 : Nat := laneScratch% 2524161290255
def v1485 : Nat := laneScratch% 2524161290256
def v1486 : Nat := laneScratch% 2524161290257
def v1487 : Nat := laneScratch% 2524161290258
def v1488 : Nat := laneScratch% 2524161290259
def v1489 : Nat := laneScratch% 2524161290260
def v1490 : Nat := laneScratch% 2524161290261
def v1491 : Nat := laneScratch% 2524161290262
def v1492 : Nat := laneScratch% 2524161290263
def v1493 : Nat := laneScratch% 2524161290264
def v1494 : Nat := laneScratch% 2524161290265
def v1495 : Nat := laneScratch% 2524161290266
def v1496 : Nat := laneScratch% 2524161290267
def v1497 : Nat := laneScratch% 2524161290268
def v1498 : Nat := laneScratch% 2524161290269
def v1499 : Nat := laneScratch% 2524161290270
def v1500 : Nat := laneScratch% 2524161290271
def v1501 : Nat := laneScratch% 2524161290272
def v1502 : Nat := laneScratch% 2524161290273
def v1503 : Nat := laneScratch% 2524161290274
def v1504 : Nat := laneScratch% 2524161290275
def v1505 : Nat := laneScratch% 2524161290276
def v1506 : Nat := laneScratch% 2524161290277
def v1507 : Nat := laneScratch% 2524161290278
def v1508 : Nat := laneScratch% 2524161290279
def v1509 : Nat := laneScratch% 2524161290280
def v1510 : Nat := laneScratch% 2524161290281
def v1511 : Nat := laneScratch% 2524161290282
def r : Triple := ⟨(Int.ofNat (laneScratch% 2524161290283)),(Int.ofNat (laneScratch% 2524161290284)),(Int.ofNat (laneScratch% 2524161290285))⟩
def cols : List Nat := [v1470,v1471,v1472,v1473,v1474,v1475,v1476,v1477,v1478,v1479,v1480,v1481,v1482,v1483,v1484,v1485,v1486,v1487,v1488,v1489,v1490,v1491,v1492,v1493,v1494,v1495,v1496,v1497,v1498,v1499,v1500,v1501,v1502,v1503,v1504,v1505,v1506,v1507,v1508,v1509,v1510,v1511]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1470N42
