import Lean.Elab.Term
import Lean.Elab.Syntax
import Lean.Elab.Do

open Lean Elab Term

/-- Only supplies numeral literals. The kernel checks each payment identity. -/
elab "laneScratch%" n:num : term => do
  let some base ← IO.getEnv "PAIR_INVOICE_TMP" | throwError "run pair_lane_stream.py to materialize hints"
  let p := base ++ "/" ++ toString n.getNat ++ ".bin"
  let s ← IO.FS.readBinFile p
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
