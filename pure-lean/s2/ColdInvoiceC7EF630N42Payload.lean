import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF630N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v630 : Nat := laneScratch% 2517113999361
def v631 : Nat := laneScratch% 2517113999362
def v632 : Nat := laneScratch% 2517113999363
def v633 : Nat := laneScratch% 2517113999364
def v634 : Nat := laneScratch% 2517113999365
def v635 : Nat := laneScratch% 2517113999366
def v636 : Nat := laneScratch% 2517113999367
def v637 : Nat := laneScratch% 2517113999368
def v638 : Nat := laneScratch% 2517113999369
def v639 : Nat := laneScratch% 2517113999370
def v640 : Nat := laneScratch% 2517113999371
def v641 : Nat := laneScratch% 2517113999372
def v642 : Nat := laneScratch% 2517113999373
def v643 : Nat := laneScratch% 2517113999374
def v644 : Nat := laneScratch% 2517113999375
def v645 : Nat := laneScratch% 2517113999376
def v646 : Nat := laneScratch% 2517113999377
def v647 : Nat := laneScratch% 2517113999378
def v648 : Nat := laneScratch% 2517113999379
def v649 : Nat := laneScratch% 2517113999380
def v650 : Nat := laneScratch% 2517113999381
def v651 : Nat := laneScratch% 2517113999382
def v652 : Nat := laneScratch% 2517113999383
def v653 : Nat := laneScratch% 2517113999384
def v654 : Nat := laneScratch% 2517113999385
def v655 : Nat := laneScratch% 2517113999386
def v656 : Nat := laneScratch% 2517113999387
def v657 : Nat := laneScratch% 2517113999388
def v658 : Nat := laneScratch% 2517113999389
def v659 : Nat := laneScratch% 2517113999390
def v660 : Nat := laneScratch% 2517113999391
def v661 : Nat := laneScratch% 2517113999392
def v662 : Nat := laneScratch% 2517113999393
def v663 : Nat := laneScratch% 2517113999394
def v664 : Nat := laneScratch% 2517113999395
def v665 : Nat := laneScratch% 2517113999396
def v666 : Nat := laneScratch% 2517113999397
def v667 : Nat := laneScratch% 2517113999398
def v668 : Nat := laneScratch% 2517113999399
def v669 : Nat := laneScratch% 2517113999400
def v670 : Nat := laneScratch% 2517113999401
def v671 : Nat := laneScratch% 2517113999402
def r : Triple := ⟨(Int.ofNat (laneScratch% 2517113999403)),(Int.ofNat (laneScratch% 2517113999404)),(Int.ofNat (laneScratch% 2517113999405))⟩
def cols : List Nat := [v630,v631,v632,v633,v634,v635,v636,v637,v638,v639,v640,v641,v642,v643,v644,v645,v646,v647,v648,v649,v650,v651,v652,v653,v654,v655,v656,v657,v658,v659,v660,v661,v662,v663,v664,v665,v666,v667,v668,v669,v670,v671]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF630N42
