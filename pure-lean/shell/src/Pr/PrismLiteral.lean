import Lean.Elab.Term
import Lean.Elab.Syntax
import Lean.Elab.Do
/-! Candidate data only. No parser result is trusted for any proof.
Coordinates, size limits, and all residues are checked over kernel Nat. -/
open Lean Elab Term
elab "prismNat%" n:num : term => do
  let s ← IO.FS.readBinFile ("build/prism_hints/" ++ toString n.getNat ++ ".bin")
  if s.size % 8 != 0 then throwError "incomplete word"
  let mut v : Array Nat := #[]
  for i in [:s.size/8] do
    v := v.push (s.extract (8*i) (8*i+8)).toUInt64LE!.toNat
  let mut count := 64
  while v.size > 1 do
    let mut cs : Array Nat := #[]
    for i in [:((v.size+1)/2)] do
      cs := cs.push ((v[2*i]?.getD 0) ||| ((v[2*i+1]?.getD 0) <<< count))
    v := cs
    count := count*2
  return mkNatLit (v[0]?.getD 0)
