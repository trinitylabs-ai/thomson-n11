import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF504N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v504 : Nat := laneScratch% 2584776382465
def v505 : Nat := laneScratch% 2584776382466
def v506 : Nat := laneScratch% 2584776382467
def v507 : Nat := laneScratch% 2584776382468
def v508 : Nat := laneScratch% 2584776382469
def v509 : Nat := laneScratch% 2584776382470
def v510 : Nat := laneScratch% 2584776382471
def v511 : Nat := laneScratch% 2584776382472
def v512 : Nat := laneScratch% 2584776382473
def v513 : Nat := laneScratch% 2584776382474
def v514 : Nat := laneScratch% 2584776382475
def v515 : Nat := laneScratch% 2584776382476
def v516 : Nat := laneScratch% 2584776382477
def v517 : Nat := laneScratch% 2584776382478
def v518 : Nat := laneScratch% 2584776382479
def v519 : Nat := laneScratch% 2584776382480
def v520 : Nat := laneScratch% 2584776382481
def v521 : Nat := laneScratch% 2584776382482
def v522 : Nat := laneScratch% 2584776382483
def v523 : Nat := laneScratch% 2584776382484
def v524 : Nat := laneScratch% 2584776382485
def v525 : Nat := laneScratch% 2584776382486
def v526 : Nat := laneScratch% 2584776382487
def v527 : Nat := laneScratch% 2584776382488
def v528 : Nat := laneScratch% 2584776382489
def v529 : Nat := laneScratch% 2584776382490
def v530 : Nat := laneScratch% 2584776382491
def v531 : Nat := laneScratch% 2584776382492
def v532 : Nat := laneScratch% 2584776382493
def v533 : Nat := laneScratch% 2584776382494
def v534 : Nat := laneScratch% 2584776382495
def v535 : Nat := laneScratch% 2584776382496
def v536 : Nat := laneScratch% 2584776382497
def v537 : Nat := laneScratch% 2584776382498
def v538 : Nat := laneScratch% 2584776382499
def v539 : Nat := laneScratch% 2584776382500
def v540 : Nat := laneScratch% 2584776382501
def v541 : Nat := laneScratch% 2584776382502
def v542 : Nat := laneScratch% 2584776382503
def v543 : Nat := laneScratch% 2584776382504
def v544 : Nat := laneScratch% 2584776382505
def v545 : Nat := laneScratch% 2584776382506
def r : Triple := ⟨(Int.ofNat (laneScratch% 2584776382507)),(Int.ofNat (laneScratch% 2584776382508)),(Int.ofNat (laneScratch% 2584776382509))⟩
def cols : List Nat := [v504,v505,v506,v507,v508,v509,v510,v511,v512,v513,v514,v515,v516,v517,v518,v519,v520,v521,v522,v523,v524,v525,v526,v527,v528,v529,v530,v531,v532,v533,v534,v535,v536,v537,v538,v539,v540,v541,v542,v543,v544,v545]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF504N42
