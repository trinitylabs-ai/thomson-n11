import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF210N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v210 : Nat := laneScratch% 2513590353921
def v211 : Nat := laneScratch% 2513590353922
def v212 : Nat := laneScratch% 2513590353923
def v213 : Nat := laneScratch% 2513590353924
def v214 : Nat := laneScratch% 2513590353925
def v215 : Nat := laneScratch% 2513590353926
def v216 : Nat := laneScratch% 2513590353927
def v217 : Nat := laneScratch% 2513590353928
def v218 : Nat := laneScratch% 2513590353929
def v219 : Nat := laneScratch% 2513590353930
def v220 : Nat := laneScratch% 2513590353931
def v221 : Nat := laneScratch% 2513590353932
def v222 : Nat := laneScratch% 2513590353933
def v223 : Nat := laneScratch% 2513590353934
def v224 : Nat := laneScratch% 2513590353935
def v225 : Nat := laneScratch% 2513590353936
def v226 : Nat := laneScratch% 2513590353937
def v227 : Nat := laneScratch% 2513590353938
def v228 : Nat := laneScratch% 2513590353939
def v229 : Nat := laneScratch% 2513590353940
def v230 : Nat := laneScratch% 2513590353941
def v231 : Nat := laneScratch% 2513590353942
def v232 : Nat := laneScratch% 2513590353943
def v233 : Nat := laneScratch% 2513590353944
def v234 : Nat := laneScratch% 2513590353945
def v235 : Nat := laneScratch% 2513590353946
def v236 : Nat := laneScratch% 2513590353947
def v237 : Nat := laneScratch% 2513590353948
def v238 : Nat := laneScratch% 2513590353949
def v239 : Nat := laneScratch% 2513590353950
def v240 : Nat := laneScratch% 2513590353951
def v241 : Nat := laneScratch% 2513590353952
def v242 : Nat := laneScratch% 2513590353953
def v243 : Nat := laneScratch% 2513590353954
def v244 : Nat := laneScratch% 2513590353955
def v245 : Nat := laneScratch% 2513590353956
def v246 : Nat := laneScratch% 2513590353957
def v247 : Nat := laneScratch% 2513590353958
def v248 : Nat := laneScratch% 2513590353959
def v249 : Nat := laneScratch% 2513590353960
def v250 : Nat := laneScratch% 2513590353961
def v251 : Nat := laneScratch% 2513590353962
def r : Triple := ⟨(Int.ofNat (laneScratch% 2513590353963)),(Int.ofNat (laneScratch% 2513590353964)),(Int.ofNat (laneScratch% 2513590353965))⟩
def cols : List Nat := [v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF210N42
