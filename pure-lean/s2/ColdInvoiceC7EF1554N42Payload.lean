import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1554N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1554 : Nat := laneScratch% 2524866019329
def v1555 : Nat := laneScratch% 2524866019330
def v1556 : Nat := laneScratch% 2524866019331
def v1557 : Nat := laneScratch% 2524866019332
def v1558 : Nat := laneScratch% 2524866019333
def v1559 : Nat := laneScratch% 2524866019334
def v1560 : Nat := laneScratch% 2524866019335
def v1561 : Nat := laneScratch% 2524866019336
def v1562 : Nat := laneScratch% 2524866019337
def v1563 : Nat := laneScratch% 2524866019338
def v1564 : Nat := laneScratch% 2524866019339
def v1565 : Nat := laneScratch% 2524866019340
def v1566 : Nat := laneScratch% 2524866019341
def v1567 : Nat := laneScratch% 2524866019342
def v1568 : Nat := laneScratch% 2524866019343
def v1569 : Nat := laneScratch% 2524866019344
def v1570 : Nat := laneScratch% 2524866019345
def v1571 : Nat := laneScratch% 2524866019346
def v1572 : Nat := laneScratch% 2524866019347
def v1573 : Nat := laneScratch% 2524866019348
def v1574 : Nat := laneScratch% 2524866019349
def v1575 : Nat := laneScratch% 2524866019350
def v1576 : Nat := laneScratch% 2524866019351
def v1577 : Nat := laneScratch% 2524866019352
def v1578 : Nat := laneScratch% 2524866019353
def v1579 : Nat := laneScratch% 2524866019354
def v1580 : Nat := laneScratch% 2524866019355
def v1581 : Nat := laneScratch% 2524866019356
def v1582 : Nat := laneScratch% 2524866019357
def v1583 : Nat := laneScratch% 2524866019358
def v1584 : Nat := laneScratch% 2524866019359
def v1585 : Nat := laneScratch% 2524866019360
def v1586 : Nat := laneScratch% 2524866019361
def v1587 : Nat := laneScratch% 2524866019362
def v1588 : Nat := laneScratch% 2524866019363
def v1589 : Nat := laneScratch% 2524866019364
def v1590 : Nat := laneScratch% 2524866019365
def v1591 : Nat := laneScratch% 2524866019366
def v1592 : Nat := laneScratch% 2524866019367
def v1593 : Nat := laneScratch% 2524866019368
def v1594 : Nat := laneScratch% 2524866019369
def v1595 : Nat := laneScratch% 2524866019370
def r : Triple := ⟨(Int.ofNat (laneScratch% 2524866019371)),(Int.ofNat (laneScratch% 2524866019372)),(Int.ofNat (laneScratch% 2524866019373))⟩
def cols : List Nat := [v1554,v1555,v1556,v1557,v1558,v1559,v1560,v1561,v1562,v1563,v1564,v1565,v1566,v1567,v1568,v1569,v1570,v1571,v1572,v1573,v1574,v1575,v1576,v1577,v1578,v1579,v1580,v1581,v1582,v1583,v1584,v1585,v1586,v1587,v1588,v1589,v1590,v1591,v1592,v1593,v1594,v1595]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1554N42
