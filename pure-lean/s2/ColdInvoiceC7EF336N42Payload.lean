import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF336N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v336 : Nat := laneScratch% 2514647447553
def v337 : Nat := laneScratch% 2514647447554
def v338 : Nat := laneScratch% 2514647447555
def v339 : Nat := laneScratch% 2514647447556
def v340 : Nat := laneScratch% 2514647447557
def v341 : Nat := laneScratch% 2514647447558
def v342 : Nat := laneScratch% 2514647447559
def v343 : Nat := laneScratch% 2514647447560
def v344 : Nat := laneScratch% 2514647447561
def v345 : Nat := laneScratch% 2514647447562
def v346 : Nat := laneScratch% 2514647447563
def v347 : Nat := laneScratch% 2514647447564
def v348 : Nat := laneScratch% 2514647447565
def v349 : Nat := laneScratch% 2514647447566
def v350 : Nat := laneScratch% 2514647447567
def v351 : Nat := laneScratch% 2514647447568
def v352 : Nat := laneScratch% 2514647447569
def v353 : Nat := laneScratch% 2514647447570
def v354 : Nat := laneScratch% 2514647447571
def v355 : Nat := laneScratch% 2514647447572
def v356 : Nat := laneScratch% 2514647447573
def v357 : Nat := laneScratch% 2514647447574
def v358 : Nat := laneScratch% 2514647447575
def v359 : Nat := laneScratch% 2514647447576
def v360 : Nat := laneScratch% 2514647447577
def v361 : Nat := laneScratch% 2514647447578
def v362 : Nat := laneScratch% 2514647447579
def v363 : Nat := laneScratch% 2514647447580
def v364 : Nat := laneScratch% 2514647447581
def v365 : Nat := laneScratch% 2514647447582
def v366 : Nat := laneScratch% 2514647447583
def v367 : Nat := laneScratch% 2514647447584
def v368 : Nat := laneScratch% 2514647447585
def v369 : Nat := laneScratch% 2514647447586
def v370 : Nat := laneScratch% 2514647447587
def v371 : Nat := laneScratch% 2514647447588
def v372 : Nat := laneScratch% 2514647447589
def v373 : Nat := laneScratch% 2514647447590
def v374 : Nat := laneScratch% 2514647447591
def v375 : Nat := laneScratch% 2514647447592
def v376 : Nat := laneScratch% 2514647447593
def v377 : Nat := laneScratch% 2514647447594
def r : Triple := ⟨(Int.ofNat (laneScratch% 2514647447595)),(Int.ofNat (laneScratch% 2514647447596)),(Int.ofNat (laneScratch% 2514647447597))⟩
def cols : List Nat := [v336,v337,v338,v339,v340,v341,v342,v343,v344,v345,v346,v347,v348,v349,v350,v351,v352,v353,v354,v355,v356,v357,v358,v359,v360,v361,v362,v363,v364,v365,v366,v367,v368,v369,v370,v371,v372,v373,v374,v375,v376,v377]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF336N42
