import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF294N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v294 : Nat := laneScratch% 2583014559745
def v295 : Nat := laneScratch% 2583014559746
def v296 : Nat := laneScratch% 2583014559747
def v297 : Nat := laneScratch% 2583014559748
def v298 : Nat := laneScratch% 2583014559749
def v299 : Nat := laneScratch% 2583014559750
def v300 : Nat := laneScratch% 2583014559751
def v301 : Nat := laneScratch% 2583014559752
def v302 : Nat := laneScratch% 2583014559753
def v303 : Nat := laneScratch% 2583014559754
def v304 : Nat := laneScratch% 2583014559755
def v305 : Nat := laneScratch% 2583014559756
def v306 : Nat := laneScratch% 2583014559757
def v307 : Nat := laneScratch% 2583014559758
def v308 : Nat := laneScratch% 2583014559759
def v309 : Nat := laneScratch% 2583014559760
def v310 : Nat := laneScratch% 2583014559761
def v311 : Nat := laneScratch% 2583014559762
def v312 : Nat := laneScratch% 2583014559763
def v313 : Nat := laneScratch% 2583014559764
def v314 : Nat := laneScratch% 2583014559765
def v315 : Nat := laneScratch% 2583014559766
def v316 : Nat := laneScratch% 2583014559767
def v317 : Nat := laneScratch% 2583014559768
def v318 : Nat := laneScratch% 2583014559769
def v319 : Nat := laneScratch% 2583014559770
def v320 : Nat := laneScratch% 2583014559771
def v321 : Nat := laneScratch% 2583014559772
def v322 : Nat := laneScratch% 2583014559773
def v323 : Nat := laneScratch% 2583014559774
def v324 : Nat := laneScratch% 2583014559775
def v325 : Nat := laneScratch% 2583014559776
def v326 : Nat := laneScratch% 2583014559777
def v327 : Nat := laneScratch% 2583014559778
def v328 : Nat := laneScratch% 2583014559779
def v329 : Nat := laneScratch% 2583014559780
def v330 : Nat := laneScratch% 2583014559781
def v331 : Nat := laneScratch% 2583014559782
def v332 : Nat := laneScratch% 2583014559783
def v333 : Nat := laneScratch% 2583014559784
def v334 : Nat := laneScratch% 2583014559785
def v335 : Nat := laneScratch% 2583014559786
def r : Triple := ⟨(Int.ofNat (laneScratch% 2583014559787)),(Int.ofNat (laneScratch% 2583014559788)),(Int.ofNat (laneScratch% 2583014559789))⟩
def cols : List Nat := [v294,v295,v296,v297,v298,v299,v300,v301,v302,v303,v304,v305,v306,v307,v308,v309,v310,v311,v312,v313,v314,v315,v316,v317,v318,v319,v320,v321,v322,v323,v324,v325,v326,v327,v328,v329,v330,v331,v332,v333,v334,v335]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF294N42
