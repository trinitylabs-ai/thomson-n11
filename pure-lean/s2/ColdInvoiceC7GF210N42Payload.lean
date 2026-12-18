import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF210N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v210 : Nat := laneScratch% 2582309830657
def v211 : Nat := laneScratch% 2582309830658
def v212 : Nat := laneScratch% 2582309830659
def v213 : Nat := laneScratch% 2582309830660
def v214 : Nat := laneScratch% 2582309830661
def v215 : Nat := laneScratch% 2582309830662
def v216 : Nat := laneScratch% 2582309830663
def v217 : Nat := laneScratch% 2582309830664
def v218 : Nat := laneScratch% 2582309830665
def v219 : Nat := laneScratch% 2582309830666
def v220 : Nat := laneScratch% 2582309830667
def v221 : Nat := laneScratch% 2582309830668
def v222 : Nat := laneScratch% 2582309830669
def v223 : Nat := laneScratch% 2582309830670
def v224 : Nat := laneScratch% 2582309830671
def v225 : Nat := laneScratch% 2582309830672
def v226 : Nat := laneScratch% 2582309830673
def v227 : Nat := laneScratch% 2582309830674
def v228 : Nat := laneScratch% 2582309830675
def v229 : Nat := laneScratch% 2582309830676
def v230 : Nat := laneScratch% 2582309830677
def v231 : Nat := laneScratch% 2582309830678
def v232 : Nat := laneScratch% 2582309830679
def v233 : Nat := laneScratch% 2582309830680
def v234 : Nat := laneScratch% 2582309830681
def v235 : Nat := laneScratch% 2582309830682
def v236 : Nat := laneScratch% 2582309830683
def v237 : Nat := laneScratch% 2582309830684
def v238 : Nat := laneScratch% 2582309830685
def v239 : Nat := laneScratch% 2582309830686
def v240 : Nat := laneScratch% 2582309830687
def v241 : Nat := laneScratch% 2582309830688
def v242 : Nat := laneScratch% 2582309830689
def v243 : Nat := laneScratch% 2582309830690
def v244 : Nat := laneScratch% 2582309830691
def v245 : Nat := laneScratch% 2582309830692
def v246 : Nat := laneScratch% 2582309830693
def v247 : Nat := laneScratch% 2582309830694
def v248 : Nat := laneScratch% 2582309830695
def v249 : Nat := laneScratch% 2582309830696
def v250 : Nat := laneScratch% 2582309830697
def v251 : Nat := laneScratch% 2582309830698
def r : Triple := ⟨(Int.ofNat (laneScratch% 2582309830699)),(Int.ofNat (laneScratch% 2582309830700)),(Int.ofNat (laneScratch% 2582309830701))⟩
def cols : List Nat := [v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF210N42
