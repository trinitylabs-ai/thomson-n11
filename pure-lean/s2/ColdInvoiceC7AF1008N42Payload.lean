import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF1008N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1008 : Nat := laneScratch% 2451565803521
def v1009 : Nat := laneScratch% 2451565803522
def v1010 : Nat := laneScratch% 2451565803523
def v1011 : Nat := laneScratch% 2451565803524
def v1012 : Nat := laneScratch% 2451565803525
def v1013 : Nat := laneScratch% 2451565803526
def v1014 : Nat := laneScratch% 2451565803527
def v1015 : Nat := laneScratch% 2451565803528
def v1016 : Nat := laneScratch% 2451565803529
def v1017 : Nat := laneScratch% 2451565803530
def v1018 : Nat := laneScratch% 2451565803531
def v1019 : Nat := laneScratch% 2451565803532
def v1020 : Nat := laneScratch% 2451565803533
def v1021 : Nat := laneScratch% 2451565803534
def v1022 : Nat := laneScratch% 2451565803535
def v1023 : Nat := laneScratch% 2451565803536
def v1024 : Nat := laneScratch% 2451565803537
def v1025 : Nat := laneScratch% 2451565803538
def v1026 : Nat := laneScratch% 2451565803539
def v1027 : Nat := laneScratch% 2451565803540
def v1028 : Nat := laneScratch% 2451565803541
def v1029 : Nat := laneScratch% 2451565803542
def v1030 : Nat := laneScratch% 2451565803543
def v1031 : Nat := laneScratch% 2451565803544
def v1032 : Nat := laneScratch% 2451565803545
def v1033 : Nat := laneScratch% 2451565803546
def v1034 : Nat := laneScratch% 2451565803547
def v1035 : Nat := laneScratch% 2451565803548
def v1036 : Nat := laneScratch% 2451565803549
def v1037 : Nat := laneScratch% 2451565803550
def v1038 : Nat := laneScratch% 2451565803551
def v1039 : Nat := laneScratch% 2451565803552
def v1040 : Nat := laneScratch% 2451565803553
def v1041 : Nat := laneScratch% 2451565803554
def v1042 : Nat := laneScratch% 2451565803555
def v1043 : Nat := laneScratch% 2451565803556
def v1044 : Nat := laneScratch% 2451565803557
def v1045 : Nat := laneScratch% 2451565803558
def v1046 : Nat := laneScratch% 2451565803559
def v1047 : Nat := laneScratch% 2451565803560
def v1048 : Nat := laneScratch% 2451565803561
def v1049 : Nat := laneScratch% 2451565803562
def r : Triple := ⟨(Int.ofNat (laneScratch% 2451565803563)),(Int.ofNat (laneScratch% 2451565803564)),(Int.ofNat (laneScratch% 2451565803565))⟩
def cols : List Nat := [v1008,v1009,v1010,v1011,v1012,v1013,v1014,v1015,v1016,v1017,v1018,v1019,v1020,v1021,v1022,v1023,v1024,v1025,v1026,v1027,v1028,v1029,v1030,v1031,v1032,v1033,v1034,v1035,v1036,v1037,v1038,v1039,v1040,v1041,v1042,v1043,v1044,v1045,v1046,v1047,v1048,v1049]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF1008N42
