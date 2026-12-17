import ShellPhysicalKLStencilData

/-! Homogeneous coefficient language used for a radius h/2^25.
The Taylor remainder alone carries one additional factor of h.
No assumption on the combinatorial origin of the polynomial. -/
namespace Thomson.PackedShell.Stencil.Horizon
def scaledRow (h : Nat) (jetMode : Bool) (p : Row) : Row :=
  { p with
    a := p.a * (h:Int)^deg p * top
    b := p.b * (h:Int)^deg p * top
    c := p.c * (h:Int)^deg p * top
    r := p.r * (h:Int)^deg p * (if jetMode then (h:Int) else top)
    d := p.d * top^deg p * top }

def lowerTree (h : Nat) (jetMode : Bool) : Tree → Tree
 | .tip p => .tip (scaledRow h jetMode p)
 | .fork l r => .fork (lowerTree h jetMode l) (lowerTree h jetMode r)

end Thomson.PackedShell.Stencil.Horizon
