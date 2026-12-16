import BankMap
import ThirdData
namespace Thomson.FixedRows.B6.Bank.Third
open Thomson.GridPoly PairModel PairEdge Finset MarkedChord Sem
open Radix (value value_append)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def indices (k : ℕ) : ℕ × ℕ × ℕ := (Layout.atSlot Layout.marked24 k 0,
    Layout.atSlot Layout.marked24 k 1,Layout.atSlot Layout.marked24 k 2)

def modal (m x y : ℝ) (q : ℕ × ℕ × ℕ) :=
  cheb q.1 m * (cheb q.2.1 y * cheb q.2.2 x + cheb q.2.1 x * cheb q.2.2 y) / 2

def fn (m x y : ℝ) (k : ℕ) := modal m x y (indices k)
def offset (m : ℝ) := val offsetP m / offsetD

theorem i0 : indices 0 = (0,0,1) := by decide +kernel
theorem i1 : indices 1 = (0,0,2) := by decide +kernel
theorem i2 : indices 2 = (0,0,3) := by decide +kernel
theorem i3 : indices 3 = (0,0,4) := by decide +kernel
theorem i4 : indices 4 = (0,1,1) := by decide +kernel
theorem i5 : indices 5 = (0,1,2) := by decide +kernel
theorem i6 : indices 6 = (0,1,3) := by decide +kernel
theorem i7 : indices 7 = (0,2,2) := by decide +kernel
theorem i8 : indices 8 = (1,0,1) := by decide +kernel
theorem i9 : indices 9 = (1,0,2) := by decide +kernel
theorem i10 : indices 10 = (1,0,3) := by decide +kernel
theorem i11 : indices 11 = (1,1,1) := by decide +kernel
theorem i12 : indices 12 = (1,1,2) := by decide +kernel
theorem i13 : indices 13 = (2,0,1) := by decide +kernel
theorem i14 : indices 14 = (2,0,2) := by decide +kernel
theorem i15 : indices 15 = (2,1,1) := by decide +kernel
theorem i16 : indices 16 = (3,0,1) := by decide +kernel

theorem polynomial (m x y : ℝ) :
    offset m + evalChunk (fn m x y) 0 coeff / jd = Joint.realPrice m x y := by
  simp only [offset,offsetP,offsetD,coeff,evalChunk,fn,Nat.reduceAdd,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,i13,i14,i15,i16,modal,cheb,
    Joint.realPrice,Joint.form,Joint.A,Joint.B,Joint.readR,Joint.a0,Joint.a1,Joint.a2,Joint.a3,
    Joint.a4,Joint.b0,Joint.b1,Joint.b2,Joint.c0,jd,GridPoly.val,Int.cast_neg,Int.cast_ofNat,Int.cast_zero,
    Nat.cast_ofNat]
  ring
end
end Thomson.FixedRows.B6.Bank.Third
#print axioms Thomson.FixedRows.B6.Bank.Third.polynomial
