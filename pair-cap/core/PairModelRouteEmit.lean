import Lean.Elab.Term
import Lean.Elab.Syntax
import Lean.Elab.Do

/-! Literal readers provide data only. All relevant arithmetic properties
of the generated literals must be proved separately. -/
open Lean Elab Term

private def nibble (z : Char) : Nat :=
  if z ≤ '9' then z.toNat - 48 else z.toNat - 87

private def denseNat (b : Nat) (str : String) : Nat := Id.run do
  let mut chunks : Array Nat := #[]
  let mut chunk := 0
  let mut j := 0
  for s in str.toList do
    chunk := chunk <<< 4 ||| nibble s
    j := j + 1
    if j == 2 then
      let mut cell := 0
      for i in [:8] do
        if chunk.testBit i then cell := cell ||| (((1 <<< b) - 1) <<< (i*b))
      chunks := chunks.push cell
      j := 0
      chunk := 0
  let mut count := 8*b
  while chunks.size > 1 do
    let mut cs : Array Nat := #[]
    for i in [:((chunks.size+1)/2)] do
      cs := cs.push ((chunks[2*i]?.getD 0) ||| ((chunks[2*i+1]?.getD 0) <<< count))
    chunks := cs
    count := count*2
  return chunks[0]?.getD 0

elab "laneMask%" b:num s:str : term => do
  return mkNatLit (denseNat b.getNat s.getString)

elab "laneNat%" s:str : term => do
  let mut v : Array Nat := #[]
  let mut t := 0
  let mut j := 0
  let s := s.getString.toUTF8
  for i in [:s.size] do
    let digit := (s.get! (s.size - 1 - i)).toNat
    t := t ||| ((if digit ≤ 57 then digit - 48 else digit - 87) <<< j)
    j := j+4
    if j == 256 then
      v := v.push t
      t := 0
      j := 0
  if j != 0 then v := v.push t
  let mut count := 256
  while v.size > 1 do
    let mut cs : Array Nat := #[]
    for i in [:((v.size+1)/2)] do
      cs := cs.push ((v[2*i]?.getD 0) ||| ((v[2*i+1]?.getD 0) <<< count))
    v := cs
    count := count*2
  return mkNatLit (v[0]?.getD 0)

/-- This literal channel is only for short-lived generated hints. Any
byte string would be sound because the resulting natural's properties
are checked by the kernel. -/
elab "laneBytes%" n:num : term => do
  let p := "pair_model/hints/" ++ toString n.getNat ++ ".bin"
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
