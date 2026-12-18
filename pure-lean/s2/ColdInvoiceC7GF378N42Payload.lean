import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF378N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v378 : Nat := laneScratch% 2583719288833
def v379 : Nat := laneScratch% 2583719288834
def v380 : Nat := laneScratch% 2583719288835
def v381 : Nat := laneScratch% 2583719288836
def v382 : Nat := laneScratch% 2583719288837
def v383 : Nat := laneScratch% 2583719288838
def v384 : Nat := laneScratch% 2583719288839
def v385 : Nat := laneScratch% 2583719288840
def v386 : Nat := laneScratch% 2583719288841
def v387 : Nat := laneScratch% 2583719288842
def v388 : Nat := laneScratch% 2583719288843
def v389 : Nat := laneScratch% 2583719288844
def v390 : Nat := laneScratch% 2583719288845
def v391 : Nat := laneScratch% 2583719288846
def v392 : Nat := laneScratch% 2583719288847
def v393 : Nat := laneScratch% 2583719288848
def v394 : Nat := laneScratch% 2583719288849
def v395 : Nat := laneScratch% 2583719288850
def v396 : Nat := laneScratch% 2583719288851
def v397 : Nat := laneScratch% 2583719288852
def v398 : Nat := laneScratch% 2583719288853
def v399 : Nat := laneScratch% 2583719288854
def v400 : Nat := laneScratch% 2583719288855
def v401 : Nat := laneScratch% 2583719288856
def v402 : Nat := laneScratch% 2583719288857
def v403 : Nat := laneScratch% 2583719288858
def v404 : Nat := laneScratch% 2583719288859
def v405 : Nat := laneScratch% 2583719288860
def v406 : Nat := laneScratch% 2583719288861
def v407 : Nat := laneScratch% 2583719288862
def v408 : Nat := laneScratch% 2583719288863
def v409 : Nat := laneScratch% 2583719288864
def v410 : Nat := laneScratch% 2583719288865
def v411 : Nat := laneScratch% 2583719288866
def v412 : Nat := laneScratch% 2583719288867
def v413 : Nat := laneScratch% 2583719288868
def v414 : Nat := laneScratch% 2583719288869
def v415 : Nat := laneScratch% 2583719288870
def v416 : Nat := laneScratch% 2583719288871
def v417 : Nat := laneScratch% 2583719288872
def v418 : Nat := laneScratch% 2583719288873
def v419 : Nat := laneScratch% 2583719288874
def r : Triple := ⟨(Int.ofNat (laneScratch% 2583719288875)),(Int.ofNat (laneScratch% 2583719288876)),(Int.ofNat (laneScratch% 2583719288877))⟩
def cols : List Nat := [v378,v379,v380,v381,v382,v383,v384,v385,v386,v387,v388,v389,v390,v391,v392,v393,v394,v395,v396,v397,v398,v399,v400,v401,v402,v403,v404,v405,v406,v407,v408,v409,v410,v411,v412,v413,v414,v415,v416,v417,v418,v419]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF378N42
