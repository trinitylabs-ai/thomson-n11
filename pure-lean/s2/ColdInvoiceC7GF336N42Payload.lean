import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF336N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v336 : Nat := laneScratch% 2583366924289
def v337 : Nat := laneScratch% 2583366924290
def v338 : Nat := laneScratch% 2583366924291
def v339 : Nat := laneScratch% 2583366924292
def v340 : Nat := laneScratch% 2583366924293
def v341 : Nat := laneScratch% 2583366924294
def v342 : Nat := laneScratch% 2583366924295
def v343 : Nat := laneScratch% 2583366924296
def v344 : Nat := laneScratch% 2583366924297
def v345 : Nat := laneScratch% 2583366924298
def v346 : Nat := laneScratch% 2583366924299
def v347 : Nat := laneScratch% 2583366924300
def v348 : Nat := laneScratch% 2583366924301
def v349 : Nat := laneScratch% 2583366924302
def v350 : Nat := laneScratch% 2583366924303
def v351 : Nat := laneScratch% 2583366924304
def v352 : Nat := laneScratch% 2583366924305
def v353 : Nat := laneScratch% 2583366924306
def v354 : Nat := laneScratch% 2583366924307
def v355 : Nat := laneScratch% 2583366924308
def v356 : Nat := laneScratch% 2583366924309
def v357 : Nat := laneScratch% 2583366924310
def v358 : Nat := laneScratch% 2583366924311
def v359 : Nat := laneScratch% 2583366924312
def v360 : Nat := laneScratch% 2583366924313
def v361 : Nat := laneScratch% 2583366924314
def v362 : Nat := laneScratch% 2583366924315
def v363 : Nat := laneScratch% 2583366924316
def v364 : Nat := laneScratch% 2583366924317
def v365 : Nat := laneScratch% 2583366924318
def v366 : Nat := laneScratch% 2583366924319
def v367 : Nat := laneScratch% 2583366924320
def v368 : Nat := laneScratch% 2583366924321
def v369 : Nat := laneScratch% 2583366924322
def v370 : Nat := laneScratch% 2583366924323
def v371 : Nat := laneScratch% 2583366924324
def v372 : Nat := laneScratch% 2583366924325
def v373 : Nat := laneScratch% 2583366924326
def v374 : Nat := laneScratch% 2583366924327
def v375 : Nat := laneScratch% 2583366924328
def v376 : Nat := laneScratch% 2583366924329
def v377 : Nat := laneScratch% 2583366924330
def r : Triple := ⟨(Int.ofNat (laneScratch% 2583366924331)),(Int.ofNat (laneScratch% 2583366924332)),(Int.ofNat (laneScratch% 2583366924333))⟩
def cols : List Nat := [v336,v337,v338,v339,v340,v341,v342,v343,v344,v345,v346,v347,v348,v349,v350,v351,v352,v353,v354,v355,v356,v357,v358,v359,v360,v361,v362,v363,v364,v365,v366,v367,v368,v369,v370,v371,v372,v373,v374,v375,v376,v377]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF336N42
