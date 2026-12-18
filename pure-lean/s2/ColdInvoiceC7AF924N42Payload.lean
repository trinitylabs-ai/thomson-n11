import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF924N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v924 : Nat := laneScratch% 2450861074433
def v925 : Nat := laneScratch% 2450861074434
def v926 : Nat := laneScratch% 2450861074435
def v927 : Nat := laneScratch% 2450861074436
def v928 : Nat := laneScratch% 2450861074437
def v929 : Nat := laneScratch% 2450861074438
def v930 : Nat := laneScratch% 2450861074439
def v931 : Nat := laneScratch% 2450861074440
def v932 : Nat := laneScratch% 2450861074441
def v933 : Nat := laneScratch% 2450861074442
def v934 : Nat := laneScratch% 2450861074443
def v935 : Nat := laneScratch% 2450861074444
def v936 : Nat := laneScratch% 2450861074445
def v937 : Nat := laneScratch% 2450861074446
def v938 : Nat := laneScratch% 2450861074447
def v939 : Nat := laneScratch% 2450861074448
def v940 : Nat := laneScratch% 2450861074449
def v941 : Nat := laneScratch% 2450861074450
def v942 : Nat := laneScratch% 2450861074451
def v943 : Nat := laneScratch% 2450861074452
def v944 : Nat := laneScratch% 2450861074453
def v945 : Nat := laneScratch% 2450861074454
def v946 : Nat := laneScratch% 2450861074455
def v947 : Nat := laneScratch% 2450861074456
def v948 : Nat := laneScratch% 2450861074457
def v949 : Nat := laneScratch% 2450861074458
def v950 : Nat := laneScratch% 2450861074459
def v951 : Nat := laneScratch% 2450861074460
def v952 : Nat := laneScratch% 2450861074461
def v953 : Nat := laneScratch% 2450861074462
def v954 : Nat := laneScratch% 2450861074463
def v955 : Nat := laneScratch% 2450861074464
def v956 : Nat := laneScratch% 2450861074465
def v957 : Nat := laneScratch% 2450861074466
def v958 : Nat := laneScratch% 2450861074467
def v959 : Nat := laneScratch% 2450861074468
def v960 : Nat := laneScratch% 2450861074469
def v961 : Nat := laneScratch% 2450861074470
def v962 : Nat := laneScratch% 2450861074471
def v963 : Nat := laneScratch% 2450861074472
def v964 : Nat := laneScratch% 2450861074473
def v965 : Nat := laneScratch% 2450861074474
def r : Triple := ⟨(Int.ofNat (laneScratch% 2450861074475)),(Int.ofNat (laneScratch% 2450861074476)),(Int.ofNat (laneScratch% 2450861074477))⟩
def cols : List Nat := [v924,v925,v926,v927,v928,v929,v930,v931,v932,v933,v934,v935,v936,v937,v938,v939,v940,v941,v942,v943,v944,v945,v946,v947,v948,v949,v950,v951,v952,v953,v954,v955,v956,v957,v958,v959,v960,v961,v962,v963,v964,v965]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF924N42
