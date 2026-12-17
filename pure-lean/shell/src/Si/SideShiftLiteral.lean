import SideRowLiteral

/- Untrusted proposal data only. Each term is a Nat literal; no proof
   enters through this reader. Its sign is supplied by the proposal.
   The original coefficient, range and price checks still run in full. -/
open Lean Elab Term
elab "sideShift%" h:str : term => do
  let s := h.getString.toUTF8
  if s.size == 0 || s.size % 17 != 0 then throwError "invalid shift length"
  let mut last := 9261
  let mut pos := 0
  let mut acc : Int := 0
  for _ in [:s.size/17] do
    let mut v : Nat := 0
    for _ in [:17] do
      let c := (s[pos]!).toNat
      let d := if 48 ≤ c && c ≤ 57 then c-48 else if 97 ≤ c && c ≤ 102 then c-87 else 16
      if d > 15 then throwError "invalid shift digit"
      v := v*16+d
      pos := pos+1
    let atIndex := v / 2^52
    if atIndex >= last then throwError "invalid shift offset"
    if acc != 0 then acc := acc * (Int.ofNat (1 <<< (166*(last-atIndex))))
    acc := acc + Int.ofNat (v % 2^52) - 2^51
    last := atIndex
  return mkNatLit (acc.natAbs <<< (166*last))

namespace Thomson.PackedShell
theorem sideShiftTest :
    (sideShift% "0001800000000000100007ffffffffffff") = 2^166 - 1 ∧
    (sideShift% "00027ffffffffffff00008000000000002") = 2^332 - 2 := by decide +kernel
#print axioms sideShiftTest
end Thomson.PackedShell
