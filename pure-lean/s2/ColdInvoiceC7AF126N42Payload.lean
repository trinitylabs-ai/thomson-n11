import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF126N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v126 : Nat := laneScratch% 2444166148097
def v127 : Nat := laneScratch% 2444166148098
def v128 : Nat := laneScratch% 2444166148099
def v129 : Nat := laneScratch% 2444166148100
def v130 : Nat := laneScratch% 2444166148101
def v131 : Nat := laneScratch% 2444166148102
def v132 : Nat := laneScratch% 2444166148103
def v133 : Nat := laneScratch% 2444166148104
def v134 : Nat := laneScratch% 2444166148105
def v135 : Nat := laneScratch% 2444166148106
def v136 : Nat := laneScratch% 2444166148107
def v137 : Nat := laneScratch% 2444166148108
def v138 : Nat := laneScratch% 2444166148109
def v139 : Nat := laneScratch% 2444166148110
def v140 : Nat := laneScratch% 2444166148111
def v141 : Nat := laneScratch% 2444166148112
def v142 : Nat := laneScratch% 2444166148113
def v143 : Nat := laneScratch% 2444166148114
def v144 : Nat := laneScratch% 2444166148115
def v145 : Nat := laneScratch% 2444166148116
def v146 : Nat := laneScratch% 2444166148117
def v147 : Nat := laneScratch% 2444166148118
def v148 : Nat := laneScratch% 2444166148119
def v149 : Nat := laneScratch% 2444166148120
def v150 : Nat := laneScratch% 2444166148121
def v151 : Nat := laneScratch% 2444166148122
def v152 : Nat := laneScratch% 2444166148123
def v153 : Nat := laneScratch% 2444166148124
def v154 : Nat := laneScratch% 2444166148125
def v155 : Nat := laneScratch% 2444166148126
def v156 : Nat := laneScratch% 2444166148127
def v157 : Nat := laneScratch% 2444166148128
def v158 : Nat := laneScratch% 2444166148129
def v159 : Nat := laneScratch% 2444166148130
def v160 : Nat := laneScratch% 2444166148131
def v161 : Nat := laneScratch% 2444166148132
def v162 : Nat := laneScratch% 2444166148133
def v163 : Nat := laneScratch% 2444166148134
def v164 : Nat := laneScratch% 2444166148135
def v165 : Nat := laneScratch% 2444166148136
def v166 : Nat := laneScratch% 2444166148137
def v167 : Nat := laneScratch% 2444166148138
def r : Triple := ⟨(Int.ofNat (laneScratch% 2444166148139)),(Int.ofNat (laneScratch% 2444166148140)),(Int.ofNat (laneScratch% 2444166148141))⟩
def cols : List Nat := [v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,v165,v166,v167]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF126N42
