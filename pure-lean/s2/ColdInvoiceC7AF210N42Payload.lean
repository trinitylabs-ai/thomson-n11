import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF210N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v210 : Nat := laneScratch% 2444870877185
def v211 : Nat := laneScratch% 2444870877186
def v212 : Nat := laneScratch% 2444870877187
def v213 : Nat := laneScratch% 2444870877188
def v214 : Nat := laneScratch% 2444870877189
def v215 : Nat := laneScratch% 2444870877190
def v216 : Nat := laneScratch% 2444870877191
def v217 : Nat := laneScratch% 2444870877192
def v218 : Nat := laneScratch% 2444870877193
def v219 : Nat := laneScratch% 2444870877194
def v220 : Nat := laneScratch% 2444870877195
def v221 : Nat := laneScratch% 2444870877196
def v222 : Nat := laneScratch% 2444870877197
def v223 : Nat := laneScratch% 2444870877198
def v224 : Nat := laneScratch% 2444870877199
def v225 : Nat := laneScratch% 2444870877200
def v226 : Nat := laneScratch% 2444870877201
def v227 : Nat := laneScratch% 2444870877202
def v228 : Nat := laneScratch% 2444870877203
def v229 : Nat := laneScratch% 2444870877204
def v230 : Nat := laneScratch% 2444870877205
def v231 : Nat := laneScratch% 2444870877206
def v232 : Nat := laneScratch% 2444870877207
def v233 : Nat := laneScratch% 2444870877208
def v234 : Nat := laneScratch% 2444870877209
def v235 : Nat := laneScratch% 2444870877210
def v236 : Nat := laneScratch% 2444870877211
def v237 : Nat := laneScratch% 2444870877212
def v238 : Nat := laneScratch% 2444870877213
def v239 : Nat := laneScratch% 2444870877214
def v240 : Nat := laneScratch% 2444870877215
def v241 : Nat := laneScratch% 2444870877216
def v242 : Nat := laneScratch% 2444870877217
def v243 : Nat := laneScratch% 2444870877218
def v244 : Nat := laneScratch% 2444870877219
def v245 : Nat := laneScratch% 2444870877220
def v246 : Nat := laneScratch% 2444870877221
def v247 : Nat := laneScratch% 2444870877222
def v248 : Nat := laneScratch% 2444870877223
def v249 : Nat := laneScratch% 2444870877224
def v250 : Nat := laneScratch% 2444870877225
def v251 : Nat := laneScratch% 2444870877226
def r : Triple := ⟨(Int.ofNat (laneScratch% 2444870877227)),(Int.ofNat (laneScratch% 2444870877228)),(Int.ofNat (laneScratch% 2444870877229))⟩
def cols : List Nat := [v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF210N42
