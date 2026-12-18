import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF840N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v840 : Nat := laneScratch% 2450156345345
def v841 : Nat := laneScratch% 2450156345346
def v842 : Nat := laneScratch% 2450156345347
def v843 : Nat := laneScratch% 2450156345348
def v844 : Nat := laneScratch% 2450156345349
def v845 : Nat := laneScratch% 2450156345350
def v846 : Nat := laneScratch% 2450156345351
def v847 : Nat := laneScratch% 2450156345352
def v848 : Nat := laneScratch% 2450156345353
def v849 : Nat := laneScratch% 2450156345354
def v850 : Nat := laneScratch% 2450156345355
def v851 : Nat := laneScratch% 2450156345356
def v852 : Nat := laneScratch% 2450156345357
def v853 : Nat := laneScratch% 2450156345358
def v854 : Nat := laneScratch% 2450156345359
def v855 : Nat := laneScratch% 2450156345360
def v856 : Nat := laneScratch% 2450156345361
def v857 : Nat := laneScratch% 2450156345362
def v858 : Nat := laneScratch% 2450156345363
def v859 : Nat := laneScratch% 2450156345364
def v860 : Nat := laneScratch% 2450156345365
def v861 : Nat := laneScratch% 2450156345366
def v862 : Nat := laneScratch% 2450156345367
def v863 : Nat := laneScratch% 2450156345368
def v864 : Nat := laneScratch% 2450156345369
def v865 : Nat := laneScratch% 2450156345370
def v866 : Nat := laneScratch% 2450156345371
def v867 : Nat := laneScratch% 2450156345372
def v868 : Nat := laneScratch% 2450156345373
def v869 : Nat := laneScratch% 2450156345374
def v870 : Nat := laneScratch% 2450156345375
def v871 : Nat := laneScratch% 2450156345376
def v872 : Nat := laneScratch% 2450156345377
def v873 : Nat := laneScratch% 2450156345378
def v874 : Nat := laneScratch% 2450156345379
def v875 : Nat := laneScratch% 2450156345380
def v876 : Nat := laneScratch% 2450156345381
def v877 : Nat := laneScratch% 2450156345382
def v878 : Nat := laneScratch% 2450156345383
def v879 : Nat := laneScratch% 2450156345384
def v880 : Nat := laneScratch% 2450156345385
def v881 : Nat := laneScratch% 2450156345386
def r : Triple := ⟨(Int.ofNat (laneScratch% 2450156345387)),(Int.ofNat (laneScratch% 2450156345388)),(Int.ofNat (laneScratch% 2450156345389))⟩
def cols : List Nat := [v840,v841,v842,v843,v844,v845,v846,v847,v848,v849,v850,v851,v852,v853,v854,v855,v856,v857,v858,v859,v860,v861,v862,v863,v864,v865,v866,v867,v868,v869,v870,v871,v872,v873,v874,v875,v876,v877,v878,v879,v880,v881]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF840N42
