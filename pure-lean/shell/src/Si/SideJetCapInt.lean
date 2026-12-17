import ShellPhysicalKLHorizonInt
namespace Thomson.PackedShell.Stencil.Tilt
def minus : Tree → Tree
  | .tip p => .tip {p with a := -p.a, b := -p.b, c := -p.c, r := -p.r}
  | .fork l r => .fork (minus l) (minus r)
def tail : Tree := .fork (.fork jet1 (.fork jet2 jet3)) (.fork (.fork jet4 jet5) (.fork jet6 (.fork jet7 jet8)))
def base : Tree := .fork (.tip ⟨0,0,0,0,-10000,0,5669,0,10000⟩) (minus tail)
def bank (h : Nat) := Horizon.lowerTree h true base
end Thomson.PackedShell.Stencil.Tilt
#print axioms Thomson.PackedShell.Stencil.Tilt.bank
