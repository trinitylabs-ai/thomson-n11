import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1050N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1050 : Nat := laneScratch% 2520637644801
def v1051 : Nat := laneScratch% 2520637644802
def v1052 : Nat := laneScratch% 2520637644803
def v1053 : Nat := laneScratch% 2520637644804
def v1054 : Nat := laneScratch% 2520637644805
def v1055 : Nat := laneScratch% 2520637644806
def v1056 : Nat := laneScratch% 2520637644807
def v1057 : Nat := laneScratch% 2520637644808
def v1058 : Nat := laneScratch% 2520637644809
def v1059 : Nat := laneScratch% 2520637644810
def v1060 : Nat := laneScratch% 2520637644811
def v1061 : Nat := laneScratch% 2520637644812
def v1062 : Nat := laneScratch% 2520637644813
def v1063 : Nat := laneScratch% 2520637644814
def v1064 : Nat := laneScratch% 2520637644815
def v1065 : Nat := laneScratch% 2520637644816
def v1066 : Nat := laneScratch% 2520637644817
def v1067 : Nat := laneScratch% 2520637644818
def v1068 : Nat := laneScratch% 2520637644819
def v1069 : Nat := laneScratch% 2520637644820
def v1070 : Nat := laneScratch% 2520637644821
def v1071 : Nat := laneScratch% 2520637644822
def v1072 : Nat := laneScratch% 2520637644823
def v1073 : Nat := laneScratch% 2520637644824
def v1074 : Nat := laneScratch% 2520637644825
def v1075 : Nat := laneScratch% 2520637644826
def v1076 : Nat := laneScratch% 2520637644827
def v1077 : Nat := laneScratch% 2520637644828
def v1078 : Nat := laneScratch% 2520637644829
def v1079 : Nat := laneScratch% 2520637644830
def v1080 : Nat := laneScratch% 2520637644831
def v1081 : Nat := laneScratch% 2520637644832
def v1082 : Nat := laneScratch% 2520637644833
def v1083 : Nat := laneScratch% 2520637644834
def v1084 : Nat := laneScratch% 2520637644835
def v1085 : Nat := laneScratch% 2520637644836
def v1086 : Nat := laneScratch% 2520637644837
def v1087 : Nat := laneScratch% 2520637644838
def v1088 : Nat := laneScratch% 2520637644839
def v1089 : Nat := laneScratch% 2520637644840
def v1090 : Nat := laneScratch% 2520637644841
def v1091 : Nat := laneScratch% 2520637644842
def r : Triple := ⟨(Int.ofNat (laneScratch% 2520637644843)),(Int.ofNat (laneScratch% 2520637644844)),(Int.ofNat (laneScratch% 2520637644845))⟩
def cols : List Nat := [v1050,v1051,v1052,v1053,v1054,v1055,v1056,v1057,v1058,v1059,v1060,v1061,v1062,v1063,v1064,v1065,v1066,v1067,v1068,v1069,v1070,v1071,v1072,v1073,v1074,v1075,v1076,v1077,v1078,v1079,v1080,v1081,v1082,v1083,v1084,v1085,v1086,v1087,v1088,v1089,v1090,v1091]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1050N42
