import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF420N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v420 : Nat := laneScratch% 2446632699905
def v421 : Nat := laneScratch% 2446632699906
def v422 : Nat := laneScratch% 2446632699907
def v423 : Nat := laneScratch% 2446632699908
def v424 : Nat := laneScratch% 2446632699909
def v425 : Nat := laneScratch% 2446632699910
def v426 : Nat := laneScratch% 2446632699911
def v427 : Nat := laneScratch% 2446632699912
def v428 : Nat := laneScratch% 2446632699913
def v429 : Nat := laneScratch% 2446632699914
def v430 : Nat := laneScratch% 2446632699915
def v431 : Nat := laneScratch% 2446632699916
def v432 : Nat := laneScratch% 2446632699917
def v433 : Nat := laneScratch% 2446632699918
def v434 : Nat := laneScratch% 2446632699919
def v435 : Nat := laneScratch% 2446632699920
def v436 : Nat := laneScratch% 2446632699921
def v437 : Nat := laneScratch% 2446632699922
def v438 : Nat := laneScratch% 2446632699923
def v439 : Nat := laneScratch% 2446632699924
def v440 : Nat := laneScratch% 2446632699925
def v441 : Nat := laneScratch% 2446632699926
def v442 : Nat := laneScratch% 2446632699927
def v443 : Nat := laneScratch% 2446632699928
def v444 : Nat := laneScratch% 2446632699929
def v445 : Nat := laneScratch% 2446632699930
def v446 : Nat := laneScratch% 2446632699931
def v447 : Nat := laneScratch% 2446632699932
def v448 : Nat := laneScratch% 2446632699933
def v449 : Nat := laneScratch% 2446632699934
def v450 : Nat := laneScratch% 2446632699935
def v451 : Nat := laneScratch% 2446632699936
def v452 : Nat := laneScratch% 2446632699937
def v453 : Nat := laneScratch% 2446632699938
def v454 : Nat := laneScratch% 2446632699939
def v455 : Nat := laneScratch% 2446632699940
def v456 : Nat := laneScratch% 2446632699941
def v457 : Nat := laneScratch% 2446632699942
def v458 : Nat := laneScratch% 2446632699943
def v459 : Nat := laneScratch% 2446632699944
def v460 : Nat := laneScratch% 2446632699945
def v461 : Nat := laneScratch% 2446632699946
def r : Triple := ⟨(Int.ofNat (laneScratch% 2446632699947)),(Int.ofNat (laneScratch% 2446632699948)),(Int.ofNat (laneScratch% 2446632699949))⟩
def cols : List Nat := [v420,v421,v422,v423,v424,v425,v426,v427,v428,v429,v430,v431,v432,v433,v434,v435,v436,v437,v438,v439,v440,v441,v442,v443,v444,v445,v446,v447,v448,v449,v450,v451,v452,v453,v454,v455,v456,v457,v458,v459,v460,v461]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF420N42
