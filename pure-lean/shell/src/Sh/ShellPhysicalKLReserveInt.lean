import ShellPhysicalKLStencil
/-! Insert a signed polynomial square into the existing power-coordinate
enclosure. The order is b ≤ F ≤ −d, p ≤ F − R²/grid ≤ −q. The integer
code comparison takes place on the full doubled no-carry stencil. -/
namespace Thomson.PackedShell.Reserve
open Convolution

def lo (x : Ends) (b p : Bank) : Bool :=
  compareRaw (grid*join b + 2*(x.lp*x.ln))
    (grid*join p + x.hp*x.hp + x.hn*x.hn)

def hi (x : Ends) (d q : Bank) : Bool :=
  compareRaw (grid*join d + x.lp*x.lp + x.ln*x.ln)
    (grid*join q + 2*(x.hp*x.hn))

end Thomson.PackedShell.Reserve
