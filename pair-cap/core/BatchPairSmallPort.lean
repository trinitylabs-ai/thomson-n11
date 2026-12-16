import BatchPairPort
import PairModelPort8
import PairModelPort9
import PairModelPort10
import PairModelPort11
import PairModelPort12

-- Begin PairModelSmallPort.lean
namespace Thomson.Radix.Port
open Collection Wire Four Thomson.PairModel Thomson.FixedRows.B6
open Thomson.PairEdge (Config)
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1700000

theorem pos8 {p : Config} {m : ℝ} {e : Edge} (h : Support w8 p m e) :
    0 ≤ price (tape w8 p e) U8.bv :=
  fourier h Win8.ok0 Win8.ready paid8 (by decide +kernel)

theorem pos9 {p : Config} {m : ℝ} {e : Edge} (h : Support w9 p m e) :
    0 ≤ price (tape w9 p e) U9.bv :=
  fourier h Win9.ok0 Win9.ready paid9 (by decide +kernel)

theorem pos10 {p : Config} {m : ℝ} {e : Edge} (h : Support w10 p m e) :
    0 ≤ price (tape w10 p e) U10.bv :=
  fourier h Win10.ok0 Win10.ready paid10 (by decide +kernel)

theorem pos11 {p : Config} {m : ℝ} {e : Edge} (h : Support w11 p m e) :
    0 ≤ price (tape w11 p e) U11.bv :=
  fourier h Win11.ok0 Win11.ready paid11 (by decide +kernel)

theorem pos12 {p : Config} {m : ℝ} {e : Edge} (h : Support w12 p m e) :
    0 ≤ price (tape w12 p e) U12.bv :=
  fourier h Win12.ok0 Win12.ready paid12 (by decide +kernel)

end
end Thomson.Radix.Port
#print axioms Thomson.Radix.Port.pos12
