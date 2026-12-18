import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF294N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v294 : Nat := laneScratch% 2445575606273
def v295 : Nat := laneScratch% 2445575606274
def v296 : Nat := laneScratch% 2445575606275
def v297 : Nat := laneScratch% 2445575606276
def v298 : Nat := laneScratch% 2445575606277
def v299 : Nat := laneScratch% 2445575606278
def v300 : Nat := laneScratch% 2445575606279
def v301 : Nat := laneScratch% 2445575606280
def v302 : Nat := laneScratch% 2445575606281
def v303 : Nat := laneScratch% 2445575606282
def v304 : Nat := laneScratch% 2445575606283
def v305 : Nat := laneScratch% 2445575606284
def v306 : Nat := laneScratch% 2445575606285
def v307 : Nat := laneScratch% 2445575606286
def v308 : Nat := laneScratch% 2445575606287
def v309 : Nat := laneScratch% 2445575606288
def v310 : Nat := laneScratch% 2445575606289
def v311 : Nat := laneScratch% 2445575606290
def v312 : Nat := laneScratch% 2445575606291
def v313 : Nat := laneScratch% 2445575606292
def v314 : Nat := laneScratch% 2445575606293
def v315 : Nat := laneScratch% 2445575606294
def v316 : Nat := laneScratch% 2445575606295
def v317 : Nat := laneScratch% 2445575606296
def v318 : Nat := laneScratch% 2445575606297
def v319 : Nat := laneScratch% 2445575606298
def v320 : Nat := laneScratch% 2445575606299
def v321 : Nat := laneScratch% 2445575606300
def v322 : Nat := laneScratch% 2445575606301
def v323 : Nat := laneScratch% 2445575606302
def v324 : Nat := laneScratch% 2445575606303
def v325 : Nat := laneScratch% 2445575606304
def v326 : Nat := laneScratch% 2445575606305
def v327 : Nat := laneScratch% 2445575606306
def v328 : Nat := laneScratch% 2445575606307
def v329 : Nat := laneScratch% 2445575606308
def v330 : Nat := laneScratch% 2445575606309
def v331 : Nat := laneScratch% 2445575606310
def v332 : Nat := laneScratch% 2445575606311
def v333 : Nat := laneScratch% 2445575606312
def v334 : Nat := laneScratch% 2445575606313
def v335 : Nat := laneScratch% 2445575606314
def r : Triple := ⟨(Int.ofNat (laneScratch% 2445575606315)),(Int.ofNat (laneScratch% 2445575606316)),(Int.ofNat (laneScratch% 2445575606317))⟩
def cols : List Nat := [v294,v295,v296,v297,v298,v299,v300,v301,v302,v303,v304,v305,v306,v307,v308,v309,v310,v311,v312,v313,v314,v315,v316,v317,v318,v319,v320,v321,v322,v323,v324,v325,v326,v327,v328,v329,v330,v331,v332,v333,v334,v335]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF294N42
