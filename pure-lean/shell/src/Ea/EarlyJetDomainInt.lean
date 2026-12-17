import ShellPhysicalKLTable
/-! Q40 projection pruning. The midpoint is rational even when either
endpoint sum is odd. No interval rounding or discarded low bits. -/
namespace Thomson.PackedShell.Gate
open Frame33 Frame33.KL

abbrev Axis := Fin 4
abbrev BoxEnd := Axis → Int

def four (f : BoxEnd) := f 0 + f 1 + f 2 + f 3
def ctr (lo hi : BoxEnd) (i : Axis) := lo i + hi i
def wid (lo hi : BoxEnd) (i : Axis) := hi i - lo i
def near (l h : Int) := max 0 (max l (-h))
def raw (lo hi : BoxEnd) := 4 * four (fun i => near (lo i) (hi i) ^ 2)

def rowLo (p : Entry) (c : BoxEnd) (i : Axis) : Int :=
  four fun j => let b := kBin p i j
                min (loZ b * c j) (hiZ b * c j)
def rowHi (p : Entry) (c : BoxEnd) (i : Axis) : Int :=
  four fun j => let b := kBin p i j
                max (loZ b * c j) (hiZ b * c j)
def projCost (p : Entry) (c w : BoxEnd) : Int :=
  four fun i =>
    let l := rowLo p c i
    let h := rowHi p c i
    min (l * c i) (h * c i) - 2 * max (-l) h * w i

def tooFar (R : Nat) (raw cost : Int) :=
  decide (4 * G^3 * L * ((R : Int)^2) < ((L-1)*G*raw + L*cost) * 10^24)

def checked (n : Fin 55) (R : Nat) (lo hi : BoxEnd) : Bool :=
  let s := raw lo hi
  tooFar R s 0 || tooFar R s (projCost (pick n) (ctr lo hi) (wid lo hi))

end Thomson.PackedShell.Gate
