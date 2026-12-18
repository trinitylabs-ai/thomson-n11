import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF588N30
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v588 : Nat := laneScratch% 2585481099265
def v589 : Nat := laneScratch% 2585481099266
def v590 : Nat := laneScratch% 2585481099267
def v591 : Nat := laneScratch% 2585481099268
def v592 : Nat := laneScratch% 2585481099269
def v593 : Nat := laneScratch% 2585481099270
def v594 : Nat := laneScratch% 2585481099271
def v595 : Nat := laneScratch% 2585481099272
def v596 : Nat := laneScratch% 2585481099273
def v597 : Nat := laneScratch% 2585481099274
def v598 : Nat := laneScratch% 2585481099275
def v599 : Nat := laneScratch% 2585481099276
def v600 : Nat := laneScratch% 2585481099277
def v601 : Nat := laneScratch% 2585481099278
def v602 : Nat := laneScratch% 2585481099279
def v603 : Nat := laneScratch% 2585481099280
def v604 : Nat := laneScratch% 2585481099281
def v605 : Nat := laneScratch% 2585481099282
def v606 : Nat := laneScratch% 2585481099283
def v607 : Nat := laneScratch% 2585481099284
def v608 : Nat := laneScratch% 2585481099285
def v609 : Nat := laneScratch% 2585481099286
def v610 : Nat := laneScratch% 2585481099287
def v611 : Nat := laneScratch% 2585481099288
def v612 : Nat := laneScratch% 2585481099289
def v613 : Nat := laneScratch% 2585481099290
def v614 : Nat := laneScratch% 2585481099291
def v615 : Nat := laneScratch% 2585481099292
def v616 : Nat := laneScratch% 2585481099293
def v617 : Nat := laneScratch% 2585481099294
def r : Triple := ⟨(Int.ofNat (laneScratch% 2585481099295)),(Int.ofNat (laneScratch% 2585481099296)),(Int.ofNat (laneScratch% 2585481099297))⟩
def cols : List Nat := [v588,v589,v590,v591,v592,v593,v594,v595,v596,v597,v598,v599,v600,v601,v602,v603,v604,v605,v606,v607,v608,v609,v610,v611,v612,v613,v614,v615,v616,v617]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF588N30
