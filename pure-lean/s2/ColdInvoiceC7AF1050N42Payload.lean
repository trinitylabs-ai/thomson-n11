import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF1050N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1050 : Nat := laneScratch% 2451918168065
def v1051 : Nat := laneScratch% 2451918168066
def v1052 : Nat := laneScratch% 2451918168067
def v1053 : Nat := laneScratch% 2451918168068
def v1054 : Nat := laneScratch% 2451918168069
def v1055 : Nat := laneScratch% 2451918168070
def v1056 : Nat := laneScratch% 2451918168071
def v1057 : Nat := laneScratch% 2451918168072
def v1058 : Nat := laneScratch% 2451918168073
def v1059 : Nat := laneScratch% 2451918168074
def v1060 : Nat := laneScratch% 2451918168075
def v1061 : Nat := laneScratch% 2451918168076
def v1062 : Nat := laneScratch% 2451918168077
def v1063 : Nat := laneScratch% 2451918168078
def v1064 : Nat := laneScratch% 2451918168079
def v1065 : Nat := laneScratch% 2451918168080
def v1066 : Nat := laneScratch% 2451918168081
def v1067 : Nat := laneScratch% 2451918168082
def v1068 : Nat := laneScratch% 2451918168083
def v1069 : Nat := laneScratch% 2451918168084
def v1070 : Nat := laneScratch% 2451918168085
def v1071 : Nat := laneScratch% 2451918168086
def v1072 : Nat := laneScratch% 2451918168087
def v1073 : Nat := laneScratch% 2451918168088
def v1074 : Nat := laneScratch% 2451918168089
def v1075 : Nat := laneScratch% 2451918168090
def v1076 : Nat := laneScratch% 2451918168091
def v1077 : Nat := laneScratch% 2451918168092
def v1078 : Nat := laneScratch% 2451918168093
def v1079 : Nat := laneScratch% 2451918168094
def v1080 : Nat := laneScratch% 2451918168095
def v1081 : Nat := laneScratch% 2451918168096
def v1082 : Nat := laneScratch% 2451918168097
def v1083 : Nat := laneScratch% 2451918168098
def v1084 : Nat := laneScratch% 2451918168099
def v1085 : Nat := laneScratch% 2451918168100
def v1086 : Nat := laneScratch% 2451918168101
def v1087 : Nat := laneScratch% 2451918168102
def v1088 : Nat := laneScratch% 2451918168103
def v1089 : Nat := laneScratch% 2451918168104
def v1090 : Nat := laneScratch% 2451918168105
def v1091 : Nat := laneScratch% 2451918168106
def r : Triple := ⟨(Int.ofNat (laneScratch% 2451918168107)),(Int.ofNat (laneScratch% 2451918168108)),(Int.ofNat (laneScratch% 2451918168109))⟩
def cols : List Nat := [v1050,v1051,v1052,v1053,v1054,v1055,v1056,v1057,v1058,v1059,v1060,v1061,v1062,v1063,v1064,v1065,v1066,v1067,v1068,v1069,v1070,v1071,v1072,v1073,v1074,v1075,v1076,v1077,v1078,v1079,v1080,v1081,v1082,v1083,v1084,v1085,v1086,v1087,v1088,v1089,v1090,v1091]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF1050N42
