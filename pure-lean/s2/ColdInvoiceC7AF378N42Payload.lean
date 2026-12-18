import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF378N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v378 : Nat := laneScratch% 2446280335361
def v379 : Nat := laneScratch% 2446280335362
def v380 : Nat := laneScratch% 2446280335363
def v381 : Nat := laneScratch% 2446280335364
def v382 : Nat := laneScratch% 2446280335365
def v383 : Nat := laneScratch% 2446280335366
def v384 : Nat := laneScratch% 2446280335367
def v385 : Nat := laneScratch% 2446280335368
def v386 : Nat := laneScratch% 2446280335369
def v387 : Nat := laneScratch% 2446280335370
def v388 : Nat := laneScratch% 2446280335371
def v389 : Nat := laneScratch% 2446280335372
def v390 : Nat := laneScratch% 2446280335373
def v391 : Nat := laneScratch% 2446280335374
def v392 : Nat := laneScratch% 2446280335375
def v393 : Nat := laneScratch% 2446280335376
def v394 : Nat := laneScratch% 2446280335377
def v395 : Nat := laneScratch% 2446280335378
def v396 : Nat := laneScratch% 2446280335379
def v397 : Nat := laneScratch% 2446280335380
def v398 : Nat := laneScratch% 2446280335381
def v399 : Nat := laneScratch% 2446280335382
def v400 : Nat := laneScratch% 2446280335383
def v401 : Nat := laneScratch% 2446280335384
def v402 : Nat := laneScratch% 2446280335385
def v403 : Nat := laneScratch% 2446280335386
def v404 : Nat := laneScratch% 2446280335387
def v405 : Nat := laneScratch% 2446280335388
def v406 : Nat := laneScratch% 2446280335389
def v407 : Nat := laneScratch% 2446280335390
def v408 : Nat := laneScratch% 2446280335391
def v409 : Nat := laneScratch% 2446280335392
def v410 : Nat := laneScratch% 2446280335393
def v411 : Nat := laneScratch% 2446280335394
def v412 : Nat := laneScratch% 2446280335395
def v413 : Nat := laneScratch% 2446280335396
def v414 : Nat := laneScratch% 2446280335397
def v415 : Nat := laneScratch% 2446280335398
def v416 : Nat := laneScratch% 2446280335399
def v417 : Nat := laneScratch% 2446280335400
def v418 : Nat := laneScratch% 2446280335401
def v419 : Nat := laneScratch% 2446280335402
def r : Triple := ⟨(Int.ofNat (laneScratch% 2446280335403)),(Int.ofNat (laneScratch% 2446280335404)),(Int.ofNat (laneScratch% 2446280335405))⟩
def cols : List Nat := [v378,v379,v380,v381,v382,v383,v384,v385,v386,v387,v388,v389,v390,v391,v392,v393,v394,v395,v396,v397,v398,v399,v400,v401,v402,v403,v404,v405,v406,v407,v408,v409,v410,v411,v412,v413,v414,v415,v416,v417,v418,v419]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF378N42
