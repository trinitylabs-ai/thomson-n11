import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF588N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v588 : Nat := laneScratch% 2448042158081
def v589 : Nat := laneScratch% 2448042158082
def v590 : Nat := laneScratch% 2448042158083
def v591 : Nat := laneScratch% 2448042158084
def v592 : Nat := laneScratch% 2448042158085
def v593 : Nat := laneScratch% 2448042158086
def v594 : Nat := laneScratch% 2448042158087
def v595 : Nat := laneScratch% 2448042158088
def v596 : Nat := laneScratch% 2448042158089
def v597 : Nat := laneScratch% 2448042158090
def v598 : Nat := laneScratch% 2448042158091
def v599 : Nat := laneScratch% 2448042158092
def v600 : Nat := laneScratch% 2448042158093
def v601 : Nat := laneScratch% 2448042158094
def v602 : Nat := laneScratch% 2448042158095
def v603 : Nat := laneScratch% 2448042158096
def v604 : Nat := laneScratch% 2448042158097
def v605 : Nat := laneScratch% 2448042158098
def v606 : Nat := laneScratch% 2448042158099
def v607 : Nat := laneScratch% 2448042158100
def v608 : Nat := laneScratch% 2448042158101
def v609 : Nat := laneScratch% 2448042158102
def v610 : Nat := laneScratch% 2448042158103
def v611 : Nat := laneScratch% 2448042158104
def v612 : Nat := laneScratch% 2448042158105
def v613 : Nat := laneScratch% 2448042158106
def v614 : Nat := laneScratch% 2448042158107
def v615 : Nat := laneScratch% 2448042158108
def v616 : Nat := laneScratch% 2448042158109
def v617 : Nat := laneScratch% 2448042158110
def v618 : Nat := laneScratch% 2448042158111
def v619 : Nat := laneScratch% 2448042158112
def v620 : Nat := laneScratch% 2448042158113
def v621 : Nat := laneScratch% 2448042158114
def v622 : Nat := laneScratch% 2448042158115
def v623 : Nat := laneScratch% 2448042158116
def v624 : Nat := laneScratch% 2448042158117
def v625 : Nat := laneScratch% 2448042158118
def v626 : Nat := laneScratch% 2448042158119
def v627 : Nat := laneScratch% 2448042158120
def v628 : Nat := laneScratch% 2448042158121
def v629 : Nat := laneScratch% 2448042158122
def r : Triple := ⟨(Int.ofNat (laneScratch% 2448042158123)),(Int.ofNat (laneScratch% 2448042158124)),(Int.ofNat (laneScratch% 2448042158125))⟩
def cols : List Nat := [v588,v589,v590,v591,v592,v593,v594,v595,v596,v597,v598,v599,v600,v601,v602,v603,v604,v605,v606,v607,v608,v609,v610,v611,v612,v613,v614,v615,v616,v617,v618,v619,v620,v621,v622,v623,v624,v625,v626,v627,v628,v629]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF588N42
