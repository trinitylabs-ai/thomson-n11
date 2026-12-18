import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF252N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v252 : Nat := laneScratch% 2513942718465
def v253 : Nat := laneScratch% 2513942718466
def v254 : Nat := laneScratch% 2513942718467
def v255 : Nat := laneScratch% 2513942718468
def v256 : Nat := laneScratch% 2513942718469
def v257 : Nat := laneScratch% 2513942718470
def v258 : Nat := laneScratch% 2513942718471
def v259 : Nat := laneScratch% 2513942718472
def v260 : Nat := laneScratch% 2513942718473
def v261 : Nat := laneScratch% 2513942718474
def v262 : Nat := laneScratch% 2513942718475
def v263 : Nat := laneScratch% 2513942718476
def v264 : Nat := laneScratch% 2513942718477
def v265 : Nat := laneScratch% 2513942718478
def v266 : Nat := laneScratch% 2513942718479
def v267 : Nat := laneScratch% 2513942718480
def v268 : Nat := laneScratch% 2513942718481
def v269 : Nat := laneScratch% 2513942718482
def v270 : Nat := laneScratch% 2513942718483
def v271 : Nat := laneScratch% 2513942718484
def v272 : Nat := laneScratch% 2513942718485
def v273 : Nat := laneScratch% 2513942718486
def v274 : Nat := laneScratch% 2513942718487
def v275 : Nat := laneScratch% 2513942718488
def v276 : Nat := laneScratch% 2513942718489
def v277 : Nat := laneScratch% 2513942718490
def v278 : Nat := laneScratch% 2513942718491
def v279 : Nat := laneScratch% 2513942718492
def v280 : Nat := laneScratch% 2513942718493
def v281 : Nat := laneScratch% 2513942718494
def v282 : Nat := laneScratch% 2513942718495
def v283 : Nat := laneScratch% 2513942718496
def v284 : Nat := laneScratch% 2513942718497
def v285 : Nat := laneScratch% 2513942718498
def v286 : Nat := laneScratch% 2513942718499
def v287 : Nat := laneScratch% 2513942718500
def v288 : Nat := laneScratch% 2513942718501
def v289 : Nat := laneScratch% 2513942718502
def v290 : Nat := laneScratch% 2513942718503
def v291 : Nat := laneScratch% 2513942718504
def v292 : Nat := laneScratch% 2513942718505
def v293 : Nat := laneScratch% 2513942718506
def r : Triple := ⟨(Int.ofNat (laneScratch% 2513942718507)),(Int.ofNat (laneScratch% 2513942718508)),(Int.ofNat (laneScratch% 2513942718509))⟩
def cols : List Nat := [v252,v253,v254,v255,v256,v257,v258,v259,v260,v261,v262,v263,v264,v265,v266,v267,v268,v269,v270,v271,v272,v273,v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v285,v286,v287,v288,v289,v290,v291,v292,v293]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF252N42
