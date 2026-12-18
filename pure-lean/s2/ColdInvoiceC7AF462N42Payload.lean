import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF462N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v462 : Nat := laneScratch% 2446985064449
def v463 : Nat := laneScratch% 2446985064450
def v464 : Nat := laneScratch% 2446985064451
def v465 : Nat := laneScratch% 2446985064452
def v466 : Nat := laneScratch% 2446985064453
def v467 : Nat := laneScratch% 2446985064454
def v468 : Nat := laneScratch% 2446985064455
def v469 : Nat := laneScratch% 2446985064456
def v470 : Nat := laneScratch% 2446985064457
def v471 : Nat := laneScratch% 2446985064458
def v472 : Nat := laneScratch% 2446985064459
def v473 : Nat := laneScratch% 2446985064460
def v474 : Nat := laneScratch% 2446985064461
def v475 : Nat := laneScratch% 2446985064462
def v476 : Nat := laneScratch% 2446985064463
def v477 : Nat := laneScratch% 2446985064464
def v478 : Nat := laneScratch% 2446985064465
def v479 : Nat := laneScratch% 2446985064466
def v480 : Nat := laneScratch% 2446985064467
def v481 : Nat := laneScratch% 2446985064468
def v482 : Nat := laneScratch% 2446985064469
def v483 : Nat := laneScratch% 2446985064470
def v484 : Nat := laneScratch% 2446985064471
def v485 : Nat := laneScratch% 2446985064472
def v486 : Nat := laneScratch% 2446985064473
def v487 : Nat := laneScratch% 2446985064474
def v488 : Nat := laneScratch% 2446985064475
def v489 : Nat := laneScratch% 2446985064476
def v490 : Nat := laneScratch% 2446985064477
def v491 : Nat := laneScratch% 2446985064478
def v492 : Nat := laneScratch% 2446985064479
def v493 : Nat := laneScratch% 2446985064480
def v494 : Nat := laneScratch% 2446985064481
def v495 : Nat := laneScratch% 2446985064482
def v496 : Nat := laneScratch% 2446985064483
def v497 : Nat := laneScratch% 2446985064484
def v498 : Nat := laneScratch% 2446985064485
def v499 : Nat := laneScratch% 2446985064486
def v500 : Nat := laneScratch% 2446985064487
def v501 : Nat := laneScratch% 2446985064488
def v502 : Nat := laneScratch% 2446985064489
def v503 : Nat := laneScratch% 2446985064490
def r : Triple := ⟨(Int.ofNat (laneScratch% 2446985064491)),(Int.ofNat (laneScratch% 2446985064492)),(Int.ofNat (laneScratch% 2446985064493))⟩
def cols : List Nat := [v462,v463,v464,v465,v466,v467,v468,v469,v470,v471,v472,v473,v474,v475,v476,v477,v478,v479,v480,v481,v482,v483,v484,v485,v486,v487,v488,v489,v490,v491,v492,v493,v494,v495,v496,v497,v498,v499,v500,v501,v502,v503]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF462N42
