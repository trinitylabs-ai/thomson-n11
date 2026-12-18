import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF168N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v168 : Nat := laneScratch% 2513237989377
def v169 : Nat := laneScratch% 2513237989378
def v170 : Nat := laneScratch% 2513237989379
def v171 : Nat := laneScratch% 2513237989380
def v172 : Nat := laneScratch% 2513237989381
def v173 : Nat := laneScratch% 2513237989382
def v174 : Nat := laneScratch% 2513237989383
def v175 : Nat := laneScratch% 2513237989384
def v176 : Nat := laneScratch% 2513237989385
def v177 : Nat := laneScratch% 2513237989386
def v178 : Nat := laneScratch% 2513237989387
def v179 : Nat := laneScratch% 2513237989388
def v180 : Nat := laneScratch% 2513237989389
def v181 : Nat := laneScratch% 2513237989390
def v182 : Nat := laneScratch% 2513237989391
def v183 : Nat := laneScratch% 2513237989392
def v184 : Nat := laneScratch% 2513237989393
def v185 : Nat := laneScratch% 2513237989394
def v186 : Nat := laneScratch% 2513237989395
def v187 : Nat := laneScratch% 2513237989396
def v188 : Nat := laneScratch% 2513237989397
def v189 : Nat := laneScratch% 2513237989398
def v190 : Nat := laneScratch% 2513237989399
def v191 : Nat := laneScratch% 2513237989400
def v192 : Nat := laneScratch% 2513237989401
def v193 : Nat := laneScratch% 2513237989402
def v194 : Nat := laneScratch% 2513237989403
def v195 : Nat := laneScratch% 2513237989404
def v196 : Nat := laneScratch% 2513237989405
def v197 : Nat := laneScratch% 2513237989406
def v198 : Nat := laneScratch% 2513237989407
def v199 : Nat := laneScratch% 2513237989408
def v200 : Nat := laneScratch% 2513237989409
def v201 : Nat := laneScratch% 2513237989410
def v202 : Nat := laneScratch% 2513237989411
def v203 : Nat := laneScratch% 2513237989412
def v204 : Nat := laneScratch% 2513237989413
def v205 : Nat := laneScratch% 2513237989414
def v206 : Nat := laneScratch% 2513237989415
def v207 : Nat := laneScratch% 2513237989416
def v208 : Nat := laneScratch% 2513237989417
def v209 : Nat := laneScratch% 2513237989418
def r : Triple := ⟨(Int.ofNat (laneScratch% 2513237989419)),(Int.ofNat (laneScratch% 2513237989420)),(Int.ofNat (laneScratch% 2513237989421))⟩
def cols : List Nat := [v168,v169,v170,v171,v172,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,v202,v203,v204,v205,v206,v207,v208,v209]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF168N42
