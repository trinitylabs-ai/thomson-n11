import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF882N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v882 : Nat := laneScratch% 2450508709889
def v883 : Nat := laneScratch% 2450508709890
def v884 : Nat := laneScratch% 2450508709891
def v885 : Nat := laneScratch% 2450508709892
def v886 : Nat := laneScratch% 2450508709893
def v887 : Nat := laneScratch% 2450508709894
def v888 : Nat := laneScratch% 2450508709895
def v889 : Nat := laneScratch% 2450508709896
def v890 : Nat := laneScratch% 2450508709897
def v891 : Nat := laneScratch% 2450508709898
def v892 : Nat := laneScratch% 2450508709899
def v893 : Nat := laneScratch% 2450508709900
def v894 : Nat := laneScratch% 2450508709901
def v895 : Nat := laneScratch% 2450508709902
def v896 : Nat := laneScratch% 2450508709903
def v897 : Nat := laneScratch% 2450508709904
def v898 : Nat := laneScratch% 2450508709905
def v899 : Nat := laneScratch% 2450508709906
def v900 : Nat := laneScratch% 2450508709907
def v901 : Nat := laneScratch% 2450508709908
def v902 : Nat := laneScratch% 2450508709909
def v903 : Nat := laneScratch% 2450508709910
def v904 : Nat := laneScratch% 2450508709911
def v905 : Nat := laneScratch% 2450508709912
def v906 : Nat := laneScratch% 2450508709913
def v907 : Nat := laneScratch% 2450508709914
def v908 : Nat := laneScratch% 2450508709915
def v909 : Nat := laneScratch% 2450508709916
def v910 : Nat := laneScratch% 2450508709917
def v911 : Nat := laneScratch% 2450508709918
def v912 : Nat := laneScratch% 2450508709919
def v913 : Nat := laneScratch% 2450508709920
def v914 : Nat := laneScratch% 2450508709921
def v915 : Nat := laneScratch% 2450508709922
def v916 : Nat := laneScratch% 2450508709923
def v917 : Nat := laneScratch% 2450508709924
def v918 : Nat := laneScratch% 2450508709925
def v919 : Nat := laneScratch% 2450508709926
def v920 : Nat := laneScratch% 2450508709927
def v921 : Nat := laneScratch% 2450508709928
def v922 : Nat := laneScratch% 2450508709929
def v923 : Nat := laneScratch% 2450508709930
def r : Triple := ⟨(Int.ofNat (laneScratch% 2450508709931)),(Int.ofNat (laneScratch% 2450508709932)),(Int.ofNat (laneScratch% 2450508709933))⟩
def cols : List Nat := [v882,v883,v884,v885,v886,v887,v888,v889,v890,v891,v892,v893,v894,v895,v896,v897,v898,v899,v900,v901,v902,v903,v904,v905,v906,v907,v908,v909,v910,v911,v912,v913,v914,v915,v916,v917,v918,v919,v920,v921,v922,v923]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF882N42
