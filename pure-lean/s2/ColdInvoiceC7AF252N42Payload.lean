import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF252N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v252 : Nat := laneScratch% 2445223241729
def v253 : Nat := laneScratch% 2445223241730
def v254 : Nat := laneScratch% 2445223241731
def v255 : Nat := laneScratch% 2445223241732
def v256 : Nat := laneScratch% 2445223241733
def v257 : Nat := laneScratch% 2445223241734
def v258 : Nat := laneScratch% 2445223241735
def v259 : Nat := laneScratch% 2445223241736
def v260 : Nat := laneScratch% 2445223241737
def v261 : Nat := laneScratch% 2445223241738
def v262 : Nat := laneScratch% 2445223241739
def v263 : Nat := laneScratch% 2445223241740
def v264 : Nat := laneScratch% 2445223241741
def v265 : Nat := laneScratch% 2445223241742
def v266 : Nat := laneScratch% 2445223241743
def v267 : Nat := laneScratch% 2445223241744
def v268 : Nat := laneScratch% 2445223241745
def v269 : Nat := laneScratch% 2445223241746
def v270 : Nat := laneScratch% 2445223241747
def v271 : Nat := laneScratch% 2445223241748
def v272 : Nat := laneScratch% 2445223241749
def v273 : Nat := laneScratch% 2445223241750
def v274 : Nat := laneScratch% 2445223241751
def v275 : Nat := laneScratch% 2445223241752
def v276 : Nat := laneScratch% 2445223241753
def v277 : Nat := laneScratch% 2445223241754
def v278 : Nat := laneScratch% 2445223241755
def v279 : Nat := laneScratch% 2445223241756
def v280 : Nat := laneScratch% 2445223241757
def v281 : Nat := laneScratch% 2445223241758
def v282 : Nat := laneScratch% 2445223241759
def v283 : Nat := laneScratch% 2445223241760
def v284 : Nat := laneScratch% 2445223241761
def v285 : Nat := laneScratch% 2445223241762
def v286 : Nat := laneScratch% 2445223241763
def v287 : Nat := laneScratch% 2445223241764
def v288 : Nat := laneScratch% 2445223241765
def v289 : Nat := laneScratch% 2445223241766
def v290 : Nat := laneScratch% 2445223241767
def v291 : Nat := laneScratch% 2445223241768
def v292 : Nat := laneScratch% 2445223241769
def v293 : Nat := laneScratch% 2445223241770
def r : Triple := ⟨(Int.ofNat (laneScratch% 2445223241771)),(Int.ofNat (laneScratch% 2445223241772)),(Int.ofNat (laneScratch% 2445223241773))⟩
def cols : List Nat := [v252,v253,v254,v255,v256,v257,v258,v259,v260,v261,v262,v263,v264,v265,v266,v267,v268,v269,v270,v271,v272,v273,v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v285,v286,v287,v288,v289,v290,v291,v292,v293]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF252N42
