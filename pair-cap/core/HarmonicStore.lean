import HarmonicStack
namespace Thomson.Radix.Fan
/-! Witnesses are untrusted intermediate sparse polynomial matrices.
Check every coefficient before using the result as a step. -/
abbrev Archive := List Raw
def Archive.cell (x : Archive) (k : Nat) := raw (x.getD k [])
def Archive.next (x : Archive) (k : Nat) :=
  heightY (heightX (x.cell k))
def safe (t : Input) (x : Archive) :=
  gridEq t.l t.initial (x.cell 0) &&
  (List.range (t.l/2)).all (fun k =>
    gridEq (t.l-2*(k+1)) (x.next k) (x.cell (k+1)))
def staged (t : Input) (x : Archive) :=
  (List.range (t.l/2+1)).flatMap fun k =>
    family t.odd (t.l-2*k) (Thomson.Solid.signed t.l k) (x.cell k)
end Thomson.Radix.Fan
