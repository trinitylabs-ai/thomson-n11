import ShellPhysicalKLStencilData

/-! A single common packet language for both exact radii. Only the four
integer numerators and one denominator of each term change. -/
namespace Thomson.PackedShell.Stencil.Short
def numScale : Int := 24159193
def denScale : Int := 24830281

def scaledRow (jetMode : Bool) (p : Row) : Row :=
  { p with
    a := p.a * numScale^deg p * denScale
    b := p.b * numScale^deg p * denScale
    c := p.c * numScale^deg p * denScale
    r := p.r * numScale^deg p * (if jetMode then numScale else denScale)
    d := p.d * denScale^deg p * denScale }

def lowerTree (jetMode : Bool) : Tree → Tree
 | .tip p => .tip (scaledRow jetMode p)
 | .fork l r => .fork (lowerTree jetMode l) (lowerTree jetMode r)

end Thomson.PackedShell.Stencil.Short
