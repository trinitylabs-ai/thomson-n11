import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF462N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v462 : Nat := laneScratch% 2515704541185
def v463 : Nat := laneScratch% 2515704541186
def v464 : Nat := laneScratch% 2515704541187
def v465 : Nat := laneScratch% 2515704541188
def v466 : Nat := laneScratch% 2515704541189
def v467 : Nat := laneScratch% 2515704541190
def v468 : Nat := laneScratch% 2515704541191
def v469 : Nat := laneScratch% 2515704541192
def v470 : Nat := laneScratch% 2515704541193
def v471 : Nat := laneScratch% 2515704541194
def v472 : Nat := laneScratch% 2515704541195
def v473 : Nat := laneScratch% 2515704541196
def v474 : Nat := laneScratch% 2515704541197
def v475 : Nat := laneScratch% 2515704541198
def v476 : Nat := laneScratch% 2515704541199
def v477 : Nat := laneScratch% 2515704541200
def v478 : Nat := laneScratch% 2515704541201
def v479 : Nat := laneScratch% 2515704541202
def v480 : Nat := laneScratch% 2515704541203
def v481 : Nat := laneScratch% 2515704541204
def v482 : Nat := laneScratch% 2515704541205
def v483 : Nat := laneScratch% 2515704541206
def v484 : Nat := laneScratch% 2515704541207
def v485 : Nat := laneScratch% 2515704541208
def v486 : Nat := laneScratch% 2515704541209
def v487 : Nat := laneScratch% 2515704541210
def v488 : Nat := laneScratch% 2515704541211
def v489 : Nat := laneScratch% 2515704541212
def v490 : Nat := laneScratch% 2515704541213
def v491 : Nat := laneScratch% 2515704541214
def v492 : Nat := laneScratch% 2515704541215
def v493 : Nat := laneScratch% 2515704541216
def v494 : Nat := laneScratch% 2515704541217
def v495 : Nat := laneScratch% 2515704541218
def v496 : Nat := laneScratch% 2515704541219
def v497 : Nat := laneScratch% 2515704541220
def v498 : Nat := laneScratch% 2515704541221
def v499 : Nat := laneScratch% 2515704541222
def v500 : Nat := laneScratch% 2515704541223
def v501 : Nat := laneScratch% 2515704541224
def v502 : Nat := laneScratch% 2515704541225
def v503 : Nat := laneScratch% 2515704541226
def r : Triple := ⟨(Int.ofNat (laneScratch% 2515704541227)),(Int.ofNat (laneScratch% 2515704541228)),(Int.ofNat (laneScratch% 2515704541229))⟩
def cols : List Nat := [v462,v463,v464,v465,v466,v467,v468,v469,v470,v471,v472,v473,v474,v475,v476,v477,v478,v479,v480,v481,v482,v483,v484,v485,v486,v487,v488,v489,v490,v491,v492,v493,v494,v495,v496,v497,v498,v499,v500,v501,v502,v503]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF462N42
