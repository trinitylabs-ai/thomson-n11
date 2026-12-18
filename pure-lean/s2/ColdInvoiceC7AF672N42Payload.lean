import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF672N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v672 : Nat := laneScratch% 2448746887169
def v673 : Nat := laneScratch% 2448746887170
def v674 : Nat := laneScratch% 2448746887171
def v675 : Nat := laneScratch% 2448746887172
def v676 : Nat := laneScratch% 2448746887173
def v677 : Nat := laneScratch% 2448746887174
def v678 : Nat := laneScratch% 2448746887175
def v679 : Nat := laneScratch% 2448746887176
def v680 : Nat := laneScratch% 2448746887177
def v681 : Nat := laneScratch% 2448746887178
def v682 : Nat := laneScratch% 2448746887179
def v683 : Nat := laneScratch% 2448746887180
def v684 : Nat := laneScratch% 2448746887181
def v685 : Nat := laneScratch% 2448746887182
def v686 : Nat := laneScratch% 2448746887183
def v687 : Nat := laneScratch% 2448746887184
def v688 : Nat := laneScratch% 2448746887185
def v689 : Nat := laneScratch% 2448746887186
def v690 : Nat := laneScratch% 2448746887187
def v691 : Nat := laneScratch% 2448746887188
def v692 : Nat := laneScratch% 2448746887189
def v693 : Nat := laneScratch% 2448746887190
def v694 : Nat := laneScratch% 2448746887191
def v695 : Nat := laneScratch% 2448746887192
def v696 : Nat := laneScratch% 2448746887193
def v697 : Nat := laneScratch% 2448746887194
def v698 : Nat := laneScratch% 2448746887195
def v699 : Nat := laneScratch% 2448746887196
def v700 : Nat := laneScratch% 2448746887197
def v701 : Nat := laneScratch% 2448746887198
def v702 : Nat := laneScratch% 2448746887199
def v703 : Nat := laneScratch% 2448746887200
def v704 : Nat := laneScratch% 2448746887201
def v705 : Nat := laneScratch% 2448746887202
def v706 : Nat := laneScratch% 2448746887203
def v707 : Nat := laneScratch% 2448746887204
def v708 : Nat := laneScratch% 2448746887205
def v709 : Nat := laneScratch% 2448746887206
def v710 : Nat := laneScratch% 2448746887207
def v711 : Nat := laneScratch% 2448746887208
def v712 : Nat := laneScratch% 2448746887209
def v713 : Nat := laneScratch% 2448746887210
def r : Triple := ⟨(Int.ofNat (laneScratch% 2448746887211)),(Int.ofNat (laneScratch% 2448746887212)),(Int.ofNat (laneScratch% 2448746887213))⟩
def cols : List Nat := [v672,v673,v674,v675,v676,v677,v678,v679,v680,v681,v682,v683,v684,v685,v686,v687,v688,v689,v690,v691,v692,v693,v694,v695,v696,v697,v698,v699,v700,v701,v702,v703,v704,v705,v706,v707,v708,v709,v710,v711,v712,v713]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF672N42
