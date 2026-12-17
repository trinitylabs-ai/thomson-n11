import ShellPhysicalKLBank

/-! Kronecker arithmetic for homogeneous local forms. At total degree at
most 8 the powers (0, 1, 9, 81) have no collisions. Width w is the payload
width, followed by one sign bit in every lane. -/
namespace Thomson.EarlyJet.Kro
open PackedShell

structure Word where
  val : Int
  mass : Int
deriving Inhabited, Repr
namespace Word
def zero : Word := ⟨0,0⟩
def sum (a b : Word) : Word := ⟨a.val + b.val,a.mass + b.mass⟩
def mul (a b : Word) : Word := ⟨a.val * b.val,a.mass * b.mass⟩
def scale (k : Int) (b : Word) : Word := ⟨k * b.val, (k.natAbs:Int) * b.mass⟩
def sub (a b : Word) : Word := a.sum (b.scale (-1))
def sq (a : Word) : Word := a.mul a
def one (k : Int) : Word := ⟨k,k.natAbs⟩
end Word

def base (w : Nat) : Int := 2^(w+1)
def mono (w : Nat) (c : Int) (slot : Nat) : Word :=
  ⟨c*base w ^ slot,c.natAbs⟩
def b00 (w : Nat) := mono w 1 0
def b01 (w : Nat) := mono w 1 1
def b02 (w : Nat) := mono w 1 9
def b03 (w : Nat) := mono w 1 81

/-- Signed word comparison. Offset all digits by the sign bit plus the
target tolerance. Require the high bit in the sum both ways. -/
def below (w n : Nat) (a : Int) (t : Nat) : Bool :=
  let mask := tile (w+1) n (2^w)
  let offset := (tile (w+1) n (2^w+t) : Int)
  (((offset+a).toNat &&& mask) == mask)
def bounded (w n : Nat) (a : Word) (tol : Nat) : Bool :=
  decide (a.mass+(tol:Int) < 2^w) && below w n a.val tol && below w n (-a.val) tol

end Thomson.EarlyJet.Kro
