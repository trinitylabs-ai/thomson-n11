import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF966N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v966 : Nat := laneScratch% 2519932915713
def v967 : Nat := laneScratch% 2519932915714
def v968 : Nat := laneScratch% 2519932915715
def v969 : Nat := laneScratch% 2519932915716
def v970 : Nat := laneScratch% 2519932915717
def v971 : Nat := laneScratch% 2519932915718
def v972 : Nat := laneScratch% 2519932915719
def v973 : Nat := laneScratch% 2519932915720
def v974 : Nat := laneScratch% 2519932915721
def v975 : Nat := laneScratch% 2519932915722
def v976 : Nat := laneScratch% 2519932915723
def v977 : Nat := laneScratch% 2519932915724
def v978 : Nat := laneScratch% 2519932915725
def v979 : Nat := laneScratch% 2519932915726
def v980 : Nat := laneScratch% 2519932915727
def v981 : Nat := laneScratch% 2519932915728
def v982 : Nat := laneScratch% 2519932915729
def v983 : Nat := laneScratch% 2519932915730
def v984 : Nat := laneScratch% 2519932915731
def v985 : Nat := laneScratch% 2519932915732
def v986 : Nat := laneScratch% 2519932915733
def v987 : Nat := laneScratch% 2519932915734
def v988 : Nat := laneScratch% 2519932915735
def v989 : Nat := laneScratch% 2519932915736
def v990 : Nat := laneScratch% 2519932915737
def v991 : Nat := laneScratch% 2519932915738
def v992 : Nat := laneScratch% 2519932915739
def v993 : Nat := laneScratch% 2519932915740
def v994 : Nat := laneScratch% 2519932915741
def v995 : Nat := laneScratch% 2519932915742
def v996 : Nat := laneScratch% 2519932915743
def v997 : Nat := laneScratch% 2519932915744
def v998 : Nat := laneScratch% 2519932915745
def v999 : Nat := laneScratch% 2519932915746
def v1000 : Nat := laneScratch% 2519932915747
def v1001 : Nat := laneScratch% 2519932915748
def v1002 : Nat := laneScratch% 2519932915749
def v1003 : Nat := laneScratch% 2519932915750
def v1004 : Nat := laneScratch% 2519932915751
def v1005 : Nat := laneScratch% 2519932915752
def v1006 : Nat := laneScratch% 2519932915753
def v1007 : Nat := laneScratch% 2519932915754
def r : Triple := ⟨(Int.ofNat (laneScratch% 2519932915755)),(Int.ofNat (laneScratch% 2519932915756)),(Int.ofNat (laneScratch% 2519932915757))⟩
def cols : List Nat := [v966,v967,v968,v969,v970,v971,v972,v973,v974,v975,v976,v977,v978,v979,v980,v981,v982,v983,v984,v985,v986,v987,v988,v989,v990,v991,v992,v993,v994,v995,v996,v997,v998,v999,v1000,v1001,v1002,v1003,v1004,v1005,v1006,v1007]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF966N42
