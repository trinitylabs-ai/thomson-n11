import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF546N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v546 : Nat := laneScratch% 2516409270273
def v547 : Nat := laneScratch% 2516409270274
def v548 : Nat := laneScratch% 2516409270275
def v549 : Nat := laneScratch% 2516409270276
def v550 : Nat := laneScratch% 2516409270277
def v551 : Nat := laneScratch% 2516409270278
def v552 : Nat := laneScratch% 2516409270279
def v553 : Nat := laneScratch% 2516409270280
def v554 : Nat := laneScratch% 2516409270281
def v555 : Nat := laneScratch% 2516409270282
def v556 : Nat := laneScratch% 2516409270283
def v557 : Nat := laneScratch% 2516409270284
def v558 : Nat := laneScratch% 2516409270285
def v559 : Nat := laneScratch% 2516409270286
def v560 : Nat := laneScratch% 2516409270287
def v561 : Nat := laneScratch% 2516409270288
def v562 : Nat := laneScratch% 2516409270289
def v563 : Nat := laneScratch% 2516409270290
def v564 : Nat := laneScratch% 2516409270291
def v565 : Nat := laneScratch% 2516409270292
def v566 : Nat := laneScratch% 2516409270293
def v567 : Nat := laneScratch% 2516409270294
def v568 : Nat := laneScratch% 2516409270295
def v569 : Nat := laneScratch% 2516409270296
def v570 : Nat := laneScratch% 2516409270297
def v571 : Nat := laneScratch% 2516409270298
def v572 : Nat := laneScratch% 2516409270299
def v573 : Nat := laneScratch% 2516409270300
def v574 : Nat := laneScratch% 2516409270301
def v575 : Nat := laneScratch% 2516409270302
def v576 : Nat := laneScratch% 2516409270303
def v577 : Nat := laneScratch% 2516409270304
def v578 : Nat := laneScratch% 2516409270305
def v579 : Nat := laneScratch% 2516409270306
def v580 : Nat := laneScratch% 2516409270307
def v581 : Nat := laneScratch% 2516409270308
def v582 : Nat := laneScratch% 2516409270309
def v583 : Nat := laneScratch% 2516409270310
def v584 : Nat := laneScratch% 2516409270311
def v585 : Nat := laneScratch% 2516409270312
def v586 : Nat := laneScratch% 2516409270313
def v587 : Nat := laneScratch% 2516409270314
def r : Triple := ⟨(Int.ofNat (laneScratch% 2516409270315)),(Int.ofNat (laneScratch% 2516409270316)),(Int.ofNat (laneScratch% 2516409270317))⟩
def cols : List Nat := [v546,v547,v548,v549,v550,v551,v552,v553,v554,v555,v556,v557,v558,v559,v560,v561,v562,v563,v564,v565,v566,v567,v568,v569,v570,v571,v572,v573,v574,v575,v576,v577,v578,v579,v580,v581,v582,v583,v584,v585,v586,v587]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF546N42
