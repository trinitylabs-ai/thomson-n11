import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF420N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v420 : Nat := laneScratch% 2515352176641
def v421 : Nat := laneScratch% 2515352176642
def v422 : Nat := laneScratch% 2515352176643
def v423 : Nat := laneScratch% 2515352176644
def v424 : Nat := laneScratch% 2515352176645
def v425 : Nat := laneScratch% 2515352176646
def v426 : Nat := laneScratch% 2515352176647
def v427 : Nat := laneScratch% 2515352176648
def v428 : Nat := laneScratch% 2515352176649
def v429 : Nat := laneScratch% 2515352176650
def v430 : Nat := laneScratch% 2515352176651
def v431 : Nat := laneScratch% 2515352176652
def v432 : Nat := laneScratch% 2515352176653
def v433 : Nat := laneScratch% 2515352176654
def v434 : Nat := laneScratch% 2515352176655
def v435 : Nat := laneScratch% 2515352176656
def v436 : Nat := laneScratch% 2515352176657
def v437 : Nat := laneScratch% 2515352176658
def v438 : Nat := laneScratch% 2515352176659
def v439 : Nat := laneScratch% 2515352176660
def v440 : Nat := laneScratch% 2515352176661
def v441 : Nat := laneScratch% 2515352176662
def v442 : Nat := laneScratch% 2515352176663
def v443 : Nat := laneScratch% 2515352176664
def v444 : Nat := laneScratch% 2515352176665
def v445 : Nat := laneScratch% 2515352176666
def v446 : Nat := laneScratch% 2515352176667
def v447 : Nat := laneScratch% 2515352176668
def v448 : Nat := laneScratch% 2515352176669
def v449 : Nat := laneScratch% 2515352176670
def v450 : Nat := laneScratch% 2515352176671
def v451 : Nat := laneScratch% 2515352176672
def v452 : Nat := laneScratch% 2515352176673
def v453 : Nat := laneScratch% 2515352176674
def v454 : Nat := laneScratch% 2515352176675
def v455 : Nat := laneScratch% 2515352176676
def v456 : Nat := laneScratch% 2515352176677
def v457 : Nat := laneScratch% 2515352176678
def v458 : Nat := laneScratch% 2515352176679
def v459 : Nat := laneScratch% 2515352176680
def v460 : Nat := laneScratch% 2515352176681
def v461 : Nat := laneScratch% 2515352176682
def r : Triple := ⟨(Int.ofNat (laneScratch% 2515352176683)),(Int.ofNat (laneScratch% 2515352176684)),(Int.ofNat (laneScratch% 2515352176685))⟩
def cols : List Nat := [v420,v421,v422,v423,v424,v425,v426,v427,v428,v429,v430,v431,v432,v433,v434,v435,v436,v437,v438,v439,v440,v441,v442,v443,v444,v445,v446,v447,v448,v449,v450,v451,v452,v453,v454,v455,v456,v457,v458,v459,v460,v461]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF420N42
