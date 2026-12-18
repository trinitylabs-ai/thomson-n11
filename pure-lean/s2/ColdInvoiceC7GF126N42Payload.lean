import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF126N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v126 : Nat := laneScratch% 2581605101569
def v127 : Nat := laneScratch% 2581605101570
def v128 : Nat := laneScratch% 2581605101571
def v129 : Nat := laneScratch% 2581605101572
def v130 : Nat := laneScratch% 2581605101573
def v131 : Nat := laneScratch% 2581605101574
def v132 : Nat := laneScratch% 2581605101575
def v133 : Nat := laneScratch% 2581605101576
def v134 : Nat := laneScratch% 2581605101577
def v135 : Nat := laneScratch% 2581605101578
def v136 : Nat := laneScratch% 2581605101579
def v137 : Nat := laneScratch% 2581605101580
def v138 : Nat := laneScratch% 2581605101581
def v139 : Nat := laneScratch% 2581605101582
def v140 : Nat := laneScratch% 2581605101583
def v141 : Nat := laneScratch% 2581605101584
def v142 : Nat := laneScratch% 2581605101585
def v143 : Nat := laneScratch% 2581605101586
def v144 : Nat := laneScratch% 2581605101587
def v145 : Nat := laneScratch% 2581605101588
def v146 : Nat := laneScratch% 2581605101589
def v147 : Nat := laneScratch% 2581605101590
def v148 : Nat := laneScratch% 2581605101591
def v149 : Nat := laneScratch% 2581605101592
def v150 : Nat := laneScratch% 2581605101593
def v151 : Nat := laneScratch% 2581605101594
def v152 : Nat := laneScratch% 2581605101595
def v153 : Nat := laneScratch% 2581605101596
def v154 : Nat := laneScratch% 2581605101597
def v155 : Nat := laneScratch% 2581605101598
def v156 : Nat := laneScratch% 2581605101599
def v157 : Nat := laneScratch% 2581605101600
def v158 : Nat := laneScratch% 2581605101601
def v159 : Nat := laneScratch% 2581605101602
def v160 : Nat := laneScratch% 2581605101603
def v161 : Nat := laneScratch% 2581605101604
def v162 : Nat := laneScratch% 2581605101605
def v163 : Nat := laneScratch% 2581605101606
def v164 : Nat := laneScratch% 2581605101607
def v165 : Nat := laneScratch% 2581605101608
def v166 : Nat := laneScratch% 2581605101609
def v167 : Nat := laneScratch% 2581605101610
def r : Triple := ⟨(Int.ofNat (laneScratch% 2581605101611)),(Int.ofNat (laneScratch% 2581605101612)),(Int.ofNat (laneScratch% 2581605101613))⟩
def cols : List Nat := [v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,v165,v166,v167]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF126N42
