import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF840N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v840 : Nat := laneScratch% 2518875822081
def v841 : Nat := laneScratch% 2518875822082
def v842 : Nat := laneScratch% 2518875822083
def v843 : Nat := laneScratch% 2518875822084
def v844 : Nat := laneScratch% 2518875822085
def v845 : Nat := laneScratch% 2518875822086
def v846 : Nat := laneScratch% 2518875822087
def v847 : Nat := laneScratch% 2518875822088
def v848 : Nat := laneScratch% 2518875822089
def v849 : Nat := laneScratch% 2518875822090
def v850 : Nat := laneScratch% 2518875822091
def v851 : Nat := laneScratch% 2518875822092
def v852 : Nat := laneScratch% 2518875822093
def v853 : Nat := laneScratch% 2518875822094
def v854 : Nat := laneScratch% 2518875822095
def v855 : Nat := laneScratch% 2518875822096
def v856 : Nat := laneScratch% 2518875822097
def v857 : Nat := laneScratch% 2518875822098
def v858 : Nat := laneScratch% 2518875822099
def v859 : Nat := laneScratch% 2518875822100
def v860 : Nat := laneScratch% 2518875822101
def v861 : Nat := laneScratch% 2518875822102
def v862 : Nat := laneScratch% 2518875822103
def v863 : Nat := laneScratch% 2518875822104
def v864 : Nat := laneScratch% 2518875822105
def v865 : Nat := laneScratch% 2518875822106
def v866 : Nat := laneScratch% 2518875822107
def v867 : Nat := laneScratch% 2518875822108
def v868 : Nat := laneScratch% 2518875822109
def v869 : Nat := laneScratch% 2518875822110
def v870 : Nat := laneScratch% 2518875822111
def v871 : Nat := laneScratch% 2518875822112
def v872 : Nat := laneScratch% 2518875822113
def v873 : Nat := laneScratch% 2518875822114
def v874 : Nat := laneScratch% 2518875822115
def v875 : Nat := laneScratch% 2518875822116
def v876 : Nat := laneScratch% 2518875822117
def v877 : Nat := laneScratch% 2518875822118
def v878 : Nat := laneScratch% 2518875822119
def v879 : Nat := laneScratch% 2518875822120
def v880 : Nat := laneScratch% 2518875822121
def v881 : Nat := laneScratch% 2518875822122
def r : Triple := ⟨(Int.ofNat (laneScratch% 2518875822123)),(Int.ofNat (laneScratch% 2518875822124)),(Int.ofNat (laneScratch% 2518875822125))⟩
def cols : List Nat := [v840,v841,v842,v843,v844,v845,v846,v847,v848,v849,v850,v851,v852,v853,v854,v855,v856,v857,v858,v859,v860,v861,v862,v863,v864,v865,v866,v867,v868,v869,v870,v871,v872,v873,v874,v875,v876,v877,v878,v879,v880,v881]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF840N42
