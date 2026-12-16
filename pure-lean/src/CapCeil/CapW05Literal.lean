import Lean
/-! Construct only lists of data. The proof terms use the ordinary kernel checker. -/
open Lean Elab
open Lean.Elab.Term (TermElabM)
namespace CapW05Literal

private def num (v : Int) : Expr :=
  match v with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

private def pro (a b : Expr) := mkApp2 (mkConst ``Prod [0,0]) a b
private def pair (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) a b x y
private def lt (a : Expr) := mkApp (mkConst ``List [0]) a
private def ls (a : Expr) (xs : Array Expr) :=
  let cons := mkApp (mkConst ``List.cons [0]) a
  xs.foldr (fun x acc => mkApp2 cons x acc) (mkApp (mkConst ``List.nil [0]) a)

private def read (s : String) : TermElabM (Array Int) := do
  let mut vals := #[]
  for token in s.splitOn " " do
    let some v := token.toInt? | throwError "invalid signed coefficient"
    vals := vals.push v
  return vals

elab "wDataLiteral% " n:num s:str : term => do
  let z ← read s.getString
  let nat := mkConst ``Nat
  let rat := mkConst ``Rat
  let nat2 := pro nat nat
  let key := pro nat nat2
  let mut ix := 0
  let mut rows := #[]
  for _ in [:n.getNat] do
    if ix >= z.size || z[ix]! < 0 then throwError "invalid term count"
    let len := z[ix]!.toNat
    ix := ix + 1
    let mut row := #[]
    for _ in [:len] do
      if ix+5 > z.size || z[ix]! < 0 || z[ix+1]! < 0 || z[ix+2]! < 0 || z[ix+4]! <= 0 then
        throwError "invalid monomial"
      let xy := pair nat nat (mkRawNatLit z[ix+1]!.toNat) (mkRawNatLit z[ix+2]!.toNat)
      let k := pair nat nat2 (mkRawNatLit z[ix]!.toNat) xy
      let v := mkApp2 (mkConst ``mkRat) (num z[ix+3]!) (mkRawNatLit z[ix+4]!.toNat)
      row := row.push (pair key rat k v)
      ix := ix + 5
    rows := rows.push (ls (pro key rat) row)
  if ix != z.size then throwError "trailing coefficients"
  return ls (lt (pro key rat)) rows

elab "lDataLiteral% " n:num s:str : term => do
  let z ← read s.getString
  let d := n.getNat
  if z.size != d*(d+1)/2 then throwError "wrong triangular size"
  let mut rows := #[]
  let mut ix := 0
  for i in [:d] do
    let mut row := #[]
    for j in [:d] do
      if j <= i then
        row := row.push (num z[ix]!)
        ix := ix + 1
      else row := row.push (num 0)
    rows := rows.push (ls (mkConst ``Int) row)
  return ls (lt (mkConst ``Int)) rows
end CapW05Literal
