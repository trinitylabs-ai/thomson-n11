import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF294N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v294 : Nat := laneScratch% 2514295083009
def v295 : Nat := laneScratch% 2514295083010
def v296 : Nat := laneScratch% 2514295083011
def v297 : Nat := laneScratch% 2514295083012
def v298 : Nat := laneScratch% 2514295083013
def v299 : Nat := laneScratch% 2514295083014
def v300 : Nat := laneScratch% 2514295083015
def v301 : Nat := laneScratch% 2514295083016
def v302 : Nat := laneScratch% 2514295083017
def v303 : Nat := laneScratch% 2514295083018
def v304 : Nat := laneScratch% 2514295083019
def v305 : Nat := laneScratch% 2514295083020
def v306 : Nat := laneScratch% 2514295083021
def v307 : Nat := laneScratch% 2514295083022
def v308 : Nat := laneScratch% 2514295083023
def v309 : Nat := laneScratch% 2514295083024
def v310 : Nat := laneScratch% 2514295083025
def v311 : Nat := laneScratch% 2514295083026
def v312 : Nat := laneScratch% 2514295083027
def v313 : Nat := laneScratch% 2514295083028
def v314 : Nat := laneScratch% 2514295083029
def v315 : Nat := laneScratch% 2514295083030
def v316 : Nat := laneScratch% 2514295083031
def v317 : Nat := laneScratch% 2514295083032
def v318 : Nat := laneScratch% 2514295083033
def v319 : Nat := laneScratch% 2514295083034
def v320 : Nat := laneScratch% 2514295083035
def v321 : Nat := laneScratch% 2514295083036
def v322 : Nat := laneScratch% 2514295083037
def v323 : Nat := laneScratch% 2514295083038
def v324 : Nat := laneScratch% 2514295083039
def v325 : Nat := laneScratch% 2514295083040
def v326 : Nat := laneScratch% 2514295083041
def v327 : Nat := laneScratch% 2514295083042
def v328 : Nat := laneScratch% 2514295083043
def v329 : Nat := laneScratch% 2514295083044
def v330 : Nat := laneScratch% 2514295083045
def v331 : Nat := laneScratch% 2514295083046
def v332 : Nat := laneScratch% 2514295083047
def v333 : Nat := laneScratch% 2514295083048
def v334 : Nat := laneScratch% 2514295083049
def v335 : Nat := laneScratch% 2514295083050
def r : Triple := ⟨(Int.ofNat (laneScratch% 2514295083051)),(Int.ofNat (laneScratch% 2514295083052)),(Int.ofNat (laneScratch% 2514295083053))⟩
def cols : List Nat := [v294,v295,v296,v297,v298,v299,v300,v301,v302,v303,v304,v305,v306,v307,v308,v309,v310,v311,v312,v313,v314,v315,v316,v317,v318,v319,v320,v321,v322,v323,v324,v325,v326,v327,v328,v329,v330,v331,v332,v333,v334,v335]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF294N42
