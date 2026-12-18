import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF378N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v378 : Nat := laneScratch% 2514999812097
def v379 : Nat := laneScratch% 2514999812098
def v380 : Nat := laneScratch% 2514999812099
def v381 : Nat := laneScratch% 2514999812100
def v382 : Nat := laneScratch% 2514999812101
def v383 : Nat := laneScratch% 2514999812102
def v384 : Nat := laneScratch% 2514999812103
def v385 : Nat := laneScratch% 2514999812104
def v386 : Nat := laneScratch% 2514999812105
def v387 : Nat := laneScratch% 2514999812106
def v388 : Nat := laneScratch% 2514999812107
def v389 : Nat := laneScratch% 2514999812108
def v390 : Nat := laneScratch% 2514999812109
def v391 : Nat := laneScratch% 2514999812110
def v392 : Nat := laneScratch% 2514999812111
def v393 : Nat := laneScratch% 2514999812112
def v394 : Nat := laneScratch% 2514999812113
def v395 : Nat := laneScratch% 2514999812114
def v396 : Nat := laneScratch% 2514999812115
def v397 : Nat := laneScratch% 2514999812116
def v398 : Nat := laneScratch% 2514999812117
def v399 : Nat := laneScratch% 2514999812118
def v400 : Nat := laneScratch% 2514999812119
def v401 : Nat := laneScratch% 2514999812120
def v402 : Nat := laneScratch% 2514999812121
def v403 : Nat := laneScratch% 2514999812122
def v404 : Nat := laneScratch% 2514999812123
def v405 : Nat := laneScratch% 2514999812124
def v406 : Nat := laneScratch% 2514999812125
def v407 : Nat := laneScratch% 2514999812126
def v408 : Nat := laneScratch% 2514999812127
def v409 : Nat := laneScratch% 2514999812128
def v410 : Nat := laneScratch% 2514999812129
def v411 : Nat := laneScratch% 2514999812130
def v412 : Nat := laneScratch% 2514999812131
def v413 : Nat := laneScratch% 2514999812132
def v414 : Nat := laneScratch% 2514999812133
def v415 : Nat := laneScratch% 2514999812134
def v416 : Nat := laneScratch% 2514999812135
def v417 : Nat := laneScratch% 2514999812136
def v418 : Nat := laneScratch% 2514999812137
def v419 : Nat := laneScratch% 2514999812138
def r : Triple := ⟨(Int.ofNat (laneScratch% 2514999812139)),(Int.ofNat (laneScratch% 2514999812140)),(Int.ofNat (laneScratch% 2514999812141))⟩
def cols : List Nat := [v378,v379,v380,v381,v382,v383,v384,v385,v386,v387,v388,v389,v390,v391,v392,v393,v394,v395,v396,v397,v398,v399,v400,v401,v402,v403,v404,v405,v406,v407,v408,v409,v410,v411,v412,v413,v414,v415,v416,v417,v418,v419]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF378N42
