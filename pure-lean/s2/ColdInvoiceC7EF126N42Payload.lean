import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF126N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v126 : Nat := laneScratch% 2512885624833
def v127 : Nat := laneScratch% 2512885624834
def v128 : Nat := laneScratch% 2512885624835
def v129 : Nat := laneScratch% 2512885624836
def v130 : Nat := laneScratch% 2512885624837
def v131 : Nat := laneScratch% 2512885624838
def v132 : Nat := laneScratch% 2512885624839
def v133 : Nat := laneScratch% 2512885624840
def v134 : Nat := laneScratch% 2512885624841
def v135 : Nat := laneScratch% 2512885624842
def v136 : Nat := laneScratch% 2512885624843
def v137 : Nat := laneScratch% 2512885624844
def v138 : Nat := laneScratch% 2512885624845
def v139 : Nat := laneScratch% 2512885624846
def v140 : Nat := laneScratch% 2512885624847
def v141 : Nat := laneScratch% 2512885624848
def v142 : Nat := laneScratch% 2512885624849
def v143 : Nat := laneScratch% 2512885624850
def v144 : Nat := laneScratch% 2512885624851
def v145 : Nat := laneScratch% 2512885624852
def v146 : Nat := laneScratch% 2512885624853
def v147 : Nat := laneScratch% 2512885624854
def v148 : Nat := laneScratch% 2512885624855
def v149 : Nat := laneScratch% 2512885624856
def v150 : Nat := laneScratch% 2512885624857
def v151 : Nat := laneScratch% 2512885624858
def v152 : Nat := laneScratch% 2512885624859
def v153 : Nat := laneScratch% 2512885624860
def v154 : Nat := laneScratch% 2512885624861
def v155 : Nat := laneScratch% 2512885624862
def v156 : Nat := laneScratch% 2512885624863
def v157 : Nat := laneScratch% 2512885624864
def v158 : Nat := laneScratch% 2512885624865
def v159 : Nat := laneScratch% 2512885624866
def v160 : Nat := laneScratch% 2512885624867
def v161 : Nat := laneScratch% 2512885624868
def v162 : Nat := laneScratch% 2512885624869
def v163 : Nat := laneScratch% 2512885624870
def v164 : Nat := laneScratch% 2512885624871
def v165 : Nat := laneScratch% 2512885624872
def v166 : Nat := laneScratch% 2512885624873
def v167 : Nat := laneScratch% 2512885624874
def r : Triple := ⟨(Int.ofNat (laneScratch% 2512885624875)),(Int.ofNat (laneScratch% 2512885624876)),(Int.ofNat (laneScratch% 2512885624877))⟩
def cols : List Nat := [v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,v165,v166,v167]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF126N42
