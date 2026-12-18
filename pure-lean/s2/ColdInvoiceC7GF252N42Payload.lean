import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF252N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v252 : Nat := laneScratch% 2582662195201
def v253 : Nat := laneScratch% 2582662195202
def v254 : Nat := laneScratch% 2582662195203
def v255 : Nat := laneScratch% 2582662195204
def v256 : Nat := laneScratch% 2582662195205
def v257 : Nat := laneScratch% 2582662195206
def v258 : Nat := laneScratch% 2582662195207
def v259 : Nat := laneScratch% 2582662195208
def v260 : Nat := laneScratch% 2582662195209
def v261 : Nat := laneScratch% 2582662195210
def v262 : Nat := laneScratch% 2582662195211
def v263 : Nat := laneScratch% 2582662195212
def v264 : Nat := laneScratch% 2582662195213
def v265 : Nat := laneScratch% 2582662195214
def v266 : Nat := laneScratch% 2582662195215
def v267 : Nat := laneScratch% 2582662195216
def v268 : Nat := laneScratch% 2582662195217
def v269 : Nat := laneScratch% 2582662195218
def v270 : Nat := laneScratch% 2582662195219
def v271 : Nat := laneScratch% 2582662195220
def v272 : Nat := laneScratch% 2582662195221
def v273 : Nat := laneScratch% 2582662195222
def v274 : Nat := laneScratch% 2582662195223
def v275 : Nat := laneScratch% 2582662195224
def v276 : Nat := laneScratch% 2582662195225
def v277 : Nat := laneScratch% 2582662195226
def v278 : Nat := laneScratch% 2582662195227
def v279 : Nat := laneScratch% 2582662195228
def v280 : Nat := laneScratch% 2582662195229
def v281 : Nat := laneScratch% 2582662195230
def v282 : Nat := laneScratch% 2582662195231
def v283 : Nat := laneScratch% 2582662195232
def v284 : Nat := laneScratch% 2582662195233
def v285 : Nat := laneScratch% 2582662195234
def v286 : Nat := laneScratch% 2582662195235
def v287 : Nat := laneScratch% 2582662195236
def v288 : Nat := laneScratch% 2582662195237
def v289 : Nat := laneScratch% 2582662195238
def v290 : Nat := laneScratch% 2582662195239
def v291 : Nat := laneScratch% 2582662195240
def v292 : Nat := laneScratch% 2582662195241
def v293 : Nat := laneScratch% 2582662195242
def r : Triple := ⟨(Int.ofNat (laneScratch% 2582662195243)),(Int.ofNat (laneScratch% 2582662195244)),(Int.ofNat (laneScratch% 2582662195245))⟩
def cols : List Nat := [v252,v253,v254,v255,v256,v257,v258,v259,v260,v261,v262,v263,v264,v265,v266,v267,v268,v269,v270,v271,v272,v273,v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v285,v286,v287,v288,v289,v290,v291,v292,v293]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF252N42
