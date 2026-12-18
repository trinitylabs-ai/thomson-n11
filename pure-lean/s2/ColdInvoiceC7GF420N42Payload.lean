import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF420N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v420 : Nat := laneScratch% 2584071653377
def v421 : Nat := laneScratch% 2584071653378
def v422 : Nat := laneScratch% 2584071653379
def v423 : Nat := laneScratch% 2584071653380
def v424 : Nat := laneScratch% 2584071653381
def v425 : Nat := laneScratch% 2584071653382
def v426 : Nat := laneScratch% 2584071653383
def v427 : Nat := laneScratch% 2584071653384
def v428 : Nat := laneScratch% 2584071653385
def v429 : Nat := laneScratch% 2584071653386
def v430 : Nat := laneScratch% 2584071653387
def v431 : Nat := laneScratch% 2584071653388
def v432 : Nat := laneScratch% 2584071653389
def v433 : Nat := laneScratch% 2584071653390
def v434 : Nat := laneScratch% 2584071653391
def v435 : Nat := laneScratch% 2584071653392
def v436 : Nat := laneScratch% 2584071653393
def v437 : Nat := laneScratch% 2584071653394
def v438 : Nat := laneScratch% 2584071653395
def v439 : Nat := laneScratch% 2584071653396
def v440 : Nat := laneScratch% 2584071653397
def v441 : Nat := laneScratch% 2584071653398
def v442 : Nat := laneScratch% 2584071653399
def v443 : Nat := laneScratch% 2584071653400
def v444 : Nat := laneScratch% 2584071653401
def v445 : Nat := laneScratch% 2584071653402
def v446 : Nat := laneScratch% 2584071653403
def v447 : Nat := laneScratch% 2584071653404
def v448 : Nat := laneScratch% 2584071653405
def v449 : Nat := laneScratch% 2584071653406
def v450 : Nat := laneScratch% 2584071653407
def v451 : Nat := laneScratch% 2584071653408
def v452 : Nat := laneScratch% 2584071653409
def v453 : Nat := laneScratch% 2584071653410
def v454 : Nat := laneScratch% 2584071653411
def v455 : Nat := laneScratch% 2584071653412
def v456 : Nat := laneScratch% 2584071653413
def v457 : Nat := laneScratch% 2584071653414
def v458 : Nat := laneScratch% 2584071653415
def v459 : Nat := laneScratch% 2584071653416
def v460 : Nat := laneScratch% 2584071653417
def v461 : Nat := laneScratch% 2584071653418
def r : Triple := ⟨(Int.ofNat (laneScratch% 2584071653419)),(Int.ofNat (laneScratch% 2584071653420)),(Int.ofNat (laneScratch% 2584071653421))⟩
def cols : List Nat := [v420,v421,v422,v423,v424,v425,v426,v427,v428,v429,v430,v431,v432,v433,v434,v435,v436,v437,v438,v439,v440,v441,v442,v443,v444,v445,v446,v447,v448,v449,v450,v451,v452,v453,v454,v455,v456,v457,v458,v459,v460,v461]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF420N42
