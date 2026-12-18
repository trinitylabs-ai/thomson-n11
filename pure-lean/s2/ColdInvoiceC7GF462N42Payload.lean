import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF462N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v462 : Nat := laneScratch% 2584424017921
def v463 : Nat := laneScratch% 2584424017922
def v464 : Nat := laneScratch% 2584424017923
def v465 : Nat := laneScratch% 2584424017924
def v466 : Nat := laneScratch% 2584424017925
def v467 : Nat := laneScratch% 2584424017926
def v468 : Nat := laneScratch% 2584424017927
def v469 : Nat := laneScratch% 2584424017928
def v470 : Nat := laneScratch% 2584424017929
def v471 : Nat := laneScratch% 2584424017930
def v472 : Nat := laneScratch% 2584424017931
def v473 : Nat := laneScratch% 2584424017932
def v474 : Nat := laneScratch% 2584424017933
def v475 : Nat := laneScratch% 2584424017934
def v476 : Nat := laneScratch% 2584424017935
def v477 : Nat := laneScratch% 2584424017936
def v478 : Nat := laneScratch% 2584424017937
def v479 : Nat := laneScratch% 2584424017938
def v480 : Nat := laneScratch% 2584424017939
def v481 : Nat := laneScratch% 2584424017940
def v482 : Nat := laneScratch% 2584424017941
def v483 : Nat := laneScratch% 2584424017942
def v484 : Nat := laneScratch% 2584424017943
def v485 : Nat := laneScratch% 2584424017944
def v486 : Nat := laneScratch% 2584424017945
def v487 : Nat := laneScratch% 2584424017946
def v488 : Nat := laneScratch% 2584424017947
def v489 : Nat := laneScratch% 2584424017948
def v490 : Nat := laneScratch% 2584424017949
def v491 : Nat := laneScratch% 2584424017950
def v492 : Nat := laneScratch% 2584424017951
def v493 : Nat := laneScratch% 2584424017952
def v494 : Nat := laneScratch% 2584424017953
def v495 : Nat := laneScratch% 2584424017954
def v496 : Nat := laneScratch% 2584424017955
def v497 : Nat := laneScratch% 2584424017956
def v498 : Nat := laneScratch% 2584424017957
def v499 : Nat := laneScratch% 2584424017958
def v500 : Nat := laneScratch% 2584424017959
def v501 : Nat := laneScratch% 2584424017960
def v502 : Nat := laneScratch% 2584424017961
def v503 : Nat := laneScratch% 2584424017962
def r : Triple := ⟨(Int.ofNat (laneScratch% 2584424017963)),(Int.ofNat (laneScratch% 2584424017964)),(Int.ofNat (laneScratch% 2584424017965))⟩
def cols : List Nat := [v462,v463,v464,v465,v466,v467,v468,v469,v470,v471,v472,v473,v474,v475,v476,v477,v478,v479,v480,v481,v482,v483,v484,v485,v486,v487,v488,v489,v490,v491,v492,v493,v494,v495,v496,v497,v498,v499,v500,v501,v502,v503]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF462N42
