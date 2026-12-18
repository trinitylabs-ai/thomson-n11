import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF168N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v168 : Nat := laneScratch% 2581957466113
def v169 : Nat := laneScratch% 2581957466114
def v170 : Nat := laneScratch% 2581957466115
def v171 : Nat := laneScratch% 2581957466116
def v172 : Nat := laneScratch% 2581957466117
def v173 : Nat := laneScratch% 2581957466118
def v174 : Nat := laneScratch% 2581957466119
def v175 : Nat := laneScratch% 2581957466120
def v176 : Nat := laneScratch% 2581957466121
def v177 : Nat := laneScratch% 2581957466122
def v178 : Nat := laneScratch% 2581957466123
def v179 : Nat := laneScratch% 2581957466124
def v180 : Nat := laneScratch% 2581957466125
def v181 : Nat := laneScratch% 2581957466126
def v182 : Nat := laneScratch% 2581957466127
def v183 : Nat := laneScratch% 2581957466128
def v184 : Nat := laneScratch% 2581957466129
def v185 : Nat := laneScratch% 2581957466130
def v186 : Nat := laneScratch% 2581957466131
def v187 : Nat := laneScratch% 2581957466132
def v188 : Nat := laneScratch% 2581957466133
def v189 : Nat := laneScratch% 2581957466134
def v190 : Nat := laneScratch% 2581957466135
def v191 : Nat := laneScratch% 2581957466136
def v192 : Nat := laneScratch% 2581957466137
def v193 : Nat := laneScratch% 2581957466138
def v194 : Nat := laneScratch% 2581957466139
def v195 : Nat := laneScratch% 2581957466140
def v196 : Nat := laneScratch% 2581957466141
def v197 : Nat := laneScratch% 2581957466142
def v198 : Nat := laneScratch% 2581957466143
def v199 : Nat := laneScratch% 2581957466144
def v200 : Nat := laneScratch% 2581957466145
def v201 : Nat := laneScratch% 2581957466146
def v202 : Nat := laneScratch% 2581957466147
def v203 : Nat := laneScratch% 2581957466148
def v204 : Nat := laneScratch% 2581957466149
def v205 : Nat := laneScratch% 2581957466150
def v206 : Nat := laneScratch% 2581957466151
def v207 : Nat := laneScratch% 2581957466152
def v208 : Nat := laneScratch% 2581957466153
def v209 : Nat := laneScratch% 2581957466154
def r : Triple := ⟨(Int.ofNat (laneScratch% 2581957466155)),(Int.ofNat (laneScratch% 2581957466156)),(Int.ofNat (laneScratch% 2581957466157))⟩
def cols : List Nat := [v168,v169,v170,v171,v172,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,v202,v203,v204,v205,v206,v207,v208,v209]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF168N42
