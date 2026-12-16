import PairModelMerge
import PairModelLayout
import BankData

namespace Thomson.FixedRows.B6.Coin
open Radix Collection GridPoly PairModel.Layout
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Sort in three comparisons. The entries are the three Chebyshev indices. -/
def pack (a b c : Nat) := 1024*a + 32*b + c
def finalStep (a b c : Nat) := if a ≤ b then pack a b c else pack b a c
def nextStep (a b c : Nat) := if b ≤ c then finalStep a b c else finalStep a c b
def key (a b c : Nat) := if a ≤ b then nextStep a b c else nextStep b a c

def line (a k : Nat) : Nat → Poly → Vec
  | _,[] => []
  | b,y::ys => (key a b k,y) :: line a k (b+1) ys
def block (k : Nat) (ys : Poly) : Nat → Poly → Vec
  | _,[] => []
  | a,x::xs =>
    join 2048 (Radix.scale x (line a k 0 ys)) (block k ys (a+1) xs)

structure Part where
  w : Int
  d : Nat
  a : Poly
  b : Poly
  k : Nat

def fits (p : Part) := decide (p.a.length ≤ 32 ∧ p.b.length ≤ 32 ∧ p.k < 32)
def coin (p : Part) : Arm :=
  (p.d, Radix.scale p.w (block p.k p.b 0 p.a))

def fromT (i : Nat) := key (atSlot triple24 (i-1) 0)
    (atSlot triple24 (i-1) 1) (atSlot triple24 (i-1) 2)
def tripleRows (v : Vec) := v.map (fun e => (fromT e.1,e.2))
def inside (v : Vec) := v.all (fun e => decide (1 ≤ e.1 ∧ e.1 ≤ 550))
def sorted (v : Vec) := v.mergeSort fun a b => a.1 ≤ b.1
def singles (v : Poly) := consecutive 0 v

def trial : Part := ⟨1,2,[1,3],[5,7],0⟩
theorem demo : coin trial = (2,[(0,5),(1,22),(33,21)]) := by decide +kernel
end Thomson.FixedRows.B6.Coin
