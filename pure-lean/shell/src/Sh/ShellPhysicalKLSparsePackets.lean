import ShellPhysicalKLSignedRows

/-! Compact literal representation of triangular support. These decoding
functions need no trusted semantics. The decoded integers are checked by
the independent $Q^{2}$ and $(-1+d_-)Q^2$ comparison inequalities, and
their width and final Bernstein tests are done on exactly the same bytes. -/
namespace Thomson.PackedShell.Sparse

def strip (x : Nat) : Nat → Nat
| 0 => 0
| k+1 =>
   let d := k*(k+1)/2
   let head := (x >>> (166*d)) &&& (2^(166*(k+1))-1)
   (strip x k <<< (166*21)) ||| tailPad (k+1) 21 head

def chunk (x n : Nat) := tailPad (21*n) 441 (strip x n)
def nextRow (x row : Nat) := (x <<< (166*441)) ||| row

def slabBlock (v : Bank) (f n : Nat) :=
  foldAnd (fun i => trial v (f+i) n) 3
end Thomson.PackedShell.Sparse
