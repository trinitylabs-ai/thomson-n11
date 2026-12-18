import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF168N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v168 : Nat := laneScratch% 2444518512641
def v169 : Nat := laneScratch% 2444518512642
def v170 : Nat := laneScratch% 2444518512643
def v171 : Nat := laneScratch% 2444518512644
def v172 : Nat := laneScratch% 2444518512645
def v173 : Nat := laneScratch% 2444518512646
def v174 : Nat := laneScratch% 2444518512647
def v175 : Nat := laneScratch% 2444518512648
def v176 : Nat := laneScratch% 2444518512649
def v177 : Nat := laneScratch% 2444518512650
def v178 : Nat := laneScratch% 2444518512651
def v179 : Nat := laneScratch% 2444518512652
def v180 : Nat := laneScratch% 2444518512653
def v181 : Nat := laneScratch% 2444518512654
def v182 : Nat := laneScratch% 2444518512655
def v183 : Nat := laneScratch% 2444518512656
def v184 : Nat := laneScratch% 2444518512657
def v185 : Nat := laneScratch% 2444518512658
def v186 : Nat := laneScratch% 2444518512659
def v187 : Nat := laneScratch% 2444518512660
def v188 : Nat := laneScratch% 2444518512661
def v189 : Nat := laneScratch% 2444518512662
def v190 : Nat := laneScratch% 2444518512663
def v191 : Nat := laneScratch% 2444518512664
def v192 : Nat := laneScratch% 2444518512665
def v193 : Nat := laneScratch% 2444518512666
def v194 : Nat := laneScratch% 2444518512667
def v195 : Nat := laneScratch% 2444518512668
def v196 : Nat := laneScratch% 2444518512669
def v197 : Nat := laneScratch% 2444518512670
def v198 : Nat := laneScratch% 2444518512671
def v199 : Nat := laneScratch% 2444518512672
def v200 : Nat := laneScratch% 2444518512673
def v201 : Nat := laneScratch% 2444518512674
def v202 : Nat := laneScratch% 2444518512675
def v203 : Nat := laneScratch% 2444518512676
def v204 : Nat := laneScratch% 2444518512677
def v205 : Nat := laneScratch% 2444518512678
def v206 : Nat := laneScratch% 2444518512679
def v207 : Nat := laneScratch% 2444518512680
def v208 : Nat := laneScratch% 2444518512681
def v209 : Nat := laneScratch% 2444518512682
def r : Triple := ⟨(Int.ofNat (laneScratch% 2444518512683)),(Int.ofNat (laneScratch% 2444518512684)),(Int.ofNat (laneScratch% 2444518512685))⟩
def cols : List Nat := [v168,v169,v170,v171,v172,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,v202,v203,v204,v205,v206,v207,v208,v209]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF168N42
