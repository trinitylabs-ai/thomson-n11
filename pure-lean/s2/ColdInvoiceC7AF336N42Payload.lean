import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF336N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v336 : Nat := laneScratch% 2445927970817
def v337 : Nat := laneScratch% 2445927970818
def v338 : Nat := laneScratch% 2445927970819
def v339 : Nat := laneScratch% 2445927970820
def v340 : Nat := laneScratch% 2445927970821
def v341 : Nat := laneScratch% 2445927970822
def v342 : Nat := laneScratch% 2445927970823
def v343 : Nat := laneScratch% 2445927970824
def v344 : Nat := laneScratch% 2445927970825
def v345 : Nat := laneScratch% 2445927970826
def v346 : Nat := laneScratch% 2445927970827
def v347 : Nat := laneScratch% 2445927970828
def v348 : Nat := laneScratch% 2445927970829
def v349 : Nat := laneScratch% 2445927970830
def v350 : Nat := laneScratch% 2445927970831
def v351 : Nat := laneScratch% 2445927970832
def v352 : Nat := laneScratch% 2445927970833
def v353 : Nat := laneScratch% 2445927970834
def v354 : Nat := laneScratch% 2445927970835
def v355 : Nat := laneScratch% 2445927970836
def v356 : Nat := laneScratch% 2445927970837
def v357 : Nat := laneScratch% 2445927970838
def v358 : Nat := laneScratch% 2445927970839
def v359 : Nat := laneScratch% 2445927970840
def v360 : Nat := laneScratch% 2445927970841
def v361 : Nat := laneScratch% 2445927970842
def v362 : Nat := laneScratch% 2445927970843
def v363 : Nat := laneScratch% 2445927970844
def v364 : Nat := laneScratch% 2445927970845
def v365 : Nat := laneScratch% 2445927970846
def v366 : Nat := laneScratch% 2445927970847
def v367 : Nat := laneScratch% 2445927970848
def v368 : Nat := laneScratch% 2445927970849
def v369 : Nat := laneScratch% 2445927970850
def v370 : Nat := laneScratch% 2445927970851
def v371 : Nat := laneScratch% 2445927970852
def v372 : Nat := laneScratch% 2445927970853
def v373 : Nat := laneScratch% 2445927970854
def v374 : Nat := laneScratch% 2445927970855
def v375 : Nat := laneScratch% 2445927970856
def v376 : Nat := laneScratch% 2445927970857
def v377 : Nat := laneScratch% 2445927970858
def r : Triple := ⟨(Int.ofNat (laneScratch% 2445927970859)),(Int.ofNat (laneScratch% 2445927970860)),(Int.ofNat (laneScratch% 2445927970861))⟩
def cols : List Nat := [v336,v337,v338,v339,v340,v341,v342,v343,v344,v345,v346,v347,v348,v349,v350,v351,v352,v353,v354,v355,v356,v357,v358,v359,v360,v361,v362,v363,v364,v365,v366,v367,v368,v369,v370,v371,v372,v373,v374,v375,v376,v377]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF336N42
