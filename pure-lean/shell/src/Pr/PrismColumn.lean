import Scatter
import PrismRoute
import PrismCycle
namespace Thomson.Prism.Route

/-! A common basis with integer coefficients in centered 64-bit lanes.
    The three plans are data; correctness includes every matrix entry. -/
structure Basis where
  n : Nat
  data : Nat
  parity₁ : Nat
  parity₂ : Nat

def glyph (x : Nat) : Letter := ⟨x%20,Nat.mod_lt _ (by decide)⟩
def key (m : Basis) (i : Nat) : Word :=
  let v := (m.data >>> (16*i))%65536
  if v/400 = 0 then [glyph v,glyph (v/20)] else [glyph v,glyph (v/20),glyph (v/400)]
def homogeneous (m : Basis) (i : Nat) :=
  ev (key m i) fst % 2 == m.parity₁ && ev (key m i) snd % 2 == m.parity₂
def slim (m : Basis) (i : Nat) :=
  decide ((key m i).length ≤ 2)
def test (m : Basis) (short : Bool) :=
  decide (m.n ≤ 400) &&
   (List.range m.n).all fun i => homogeneous m i && (!short || slim m i)

def aim (a : Book) (m : Basis) (i : I) (g : Scatter.Plan) :=
  Scatter.good m.n g (fun j => hash a i (key m j))

def zeros (m : Basis) : Nat := 2^58 * Cycle.rep 64 m.n
def under (m : Basis) (x : Nat) := Cycle.narrow 64 58 m.n x

def trace (g : Scatter.Plan) (x : Nat) := Scatter.apply 64 384 g x
def sqtr (g : Scatter.Plan) (z : Nat) (l : List Nat) :=
  Scatter.sumSq 64 384 g z l

structure Run (g : Scatter.Plan) (z : Nat) (m : Basis) (l : List Nat) (t : Int) : Prop where
  fit : l.all (under m) = true
  sum : sqtr g z l % (Cycle.modulus 384 23557:Int) = t
end Thomson.Prism.Route
