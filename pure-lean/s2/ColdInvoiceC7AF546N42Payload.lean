import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF546N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v546 : Nat := laneScratch% 2447689793537
def v547 : Nat := laneScratch% 2447689793538
def v548 : Nat := laneScratch% 2447689793539
def v549 : Nat := laneScratch% 2447689793540
def v550 : Nat := laneScratch% 2447689793541
def v551 : Nat := laneScratch% 2447689793542
def v552 : Nat := laneScratch% 2447689793543
def v553 : Nat := laneScratch% 2447689793544
def v554 : Nat := laneScratch% 2447689793545
def v555 : Nat := laneScratch% 2447689793546
def v556 : Nat := laneScratch% 2447689793547
def v557 : Nat := laneScratch% 2447689793548
def v558 : Nat := laneScratch% 2447689793549
def v559 : Nat := laneScratch% 2447689793550
def v560 : Nat := laneScratch% 2447689793551
def v561 : Nat := laneScratch% 2447689793552
def v562 : Nat := laneScratch% 2447689793553
def v563 : Nat := laneScratch% 2447689793554
def v564 : Nat := laneScratch% 2447689793555
def v565 : Nat := laneScratch% 2447689793556
def v566 : Nat := laneScratch% 2447689793557
def v567 : Nat := laneScratch% 2447689793558
def v568 : Nat := laneScratch% 2447689793559
def v569 : Nat := laneScratch% 2447689793560
def v570 : Nat := laneScratch% 2447689793561
def v571 : Nat := laneScratch% 2447689793562
def v572 : Nat := laneScratch% 2447689793563
def v573 : Nat := laneScratch% 2447689793564
def v574 : Nat := laneScratch% 2447689793565
def v575 : Nat := laneScratch% 2447689793566
def v576 : Nat := laneScratch% 2447689793567
def v577 : Nat := laneScratch% 2447689793568
def v578 : Nat := laneScratch% 2447689793569
def v579 : Nat := laneScratch% 2447689793570
def v580 : Nat := laneScratch% 2447689793571
def v581 : Nat := laneScratch% 2447689793572
def v582 : Nat := laneScratch% 2447689793573
def v583 : Nat := laneScratch% 2447689793574
def v584 : Nat := laneScratch% 2447689793575
def v585 : Nat := laneScratch% 2447689793576
def v586 : Nat := laneScratch% 2447689793577
def v587 : Nat := laneScratch% 2447689793578
def r : Triple := ⟨(Int.ofNat (laneScratch% 2447689793579)),(Int.ofNat (laneScratch% 2447689793580)),(Int.ofNat (laneScratch% 2447689793581))⟩
def cols : List Nat := [v546,v547,v548,v549,v550,v551,v552,v553,v554,v555,v556,v557,v558,v559,v560,v561,v562,v563,v564,v565,v566,v567,v568,v569,v570,v571,v572,v573,v574,v575,v576,v577,v578,v579,v580,v581,v582,v583,v584,v585,v586,v587]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF546N42
