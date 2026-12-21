import Lean.Elab.Term
open Lean Elab Term

/- This reader only builds a literal. No proof or external code is loaded.
An incorrect hint is rejected by the direct account check. -/
elab "widePacked!" text:str : term => do
  let mut value : Int := 0
  let mut off := 0
  for token in (text.getString.splitOn " ") do
    let [k,s] := token.splitOn "=" | throwError "bad packed entry"
    let some j := k.toNat? | throwError "bad slot"
    let some v := s.toInt? | throwError "bad multiplier"
    if j < off || j > 3023 then throwError "slot outside range"
    value := value * (Int.ofNat (1 <<< (1056*(j-off)))) + v
    off := j
  value := value * (Int.ofNat (1 <<< (1056*(3023-off))))
  match value with
  | .ofNat k => return mkApp (Lean.mkConst ``Int.ofNat) (Lean.mkRawNatLit k)
  | .negSucc k => return mkApp (Lean.mkConst ``Int.negSucc) (Lean.mkRawNatLit k)
#print axioms Nat.add_comm
