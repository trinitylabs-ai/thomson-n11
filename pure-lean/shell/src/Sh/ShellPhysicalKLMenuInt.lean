import ShellPhysicalKLStencil

namespace Thomson.PackedShell.Stencil

def rows : Tree → List Row
  | .tip p => [p]
  | .fork l r => rows l ++ rows r

def rational6 (t : Row) :=
  decide (deg t ≤ 6 ∧ 0 < t.d ∧ t.a = 0 ∧ t.b = 0 ∧ t.r = 0)

structure Packet where
  source : Tree
  guard : Nat

def Packet.test (p : Packet) := (rows p.source).all rational6

end Thomson.PackedShell.Stencil
