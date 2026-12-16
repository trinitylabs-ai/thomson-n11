import CapCeil.CapFast
import Lean
open Lean Elab
namespace W05Row
private def z (v : Int) : Expr :=
  match v with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
private def pt (a b : Expr) := mkApp2 (mkConst ``Prod [0,0]) a b
private def pair (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) a b x y
elab "zEntries% " w:num s:str : term => do
  let mut vals := #[]
  for tok in s.getString.splitOn " " do
    let some v := tok.toInt? | throwError "invalid word"
    vals := vals.push v
  let width := w.getNat
  if !(width == 2 || width == 4) || vals.size != 1 + vals[0]!.toNat * width then throwError "shape"
  let a := mkConst ``Nat
  let b := mkConst ``Int
  let k := if width == 2 then a else pt a (pt a a)
  let t := pt k b
  let c := mkApp (mkConst ``List.cons [0]) t
  let mut out := mkApp (mkConst ``List.nil [0]) t
  for h in [:vals[0]!.toNat] do
    let i := vals.size - (h+1)*width
    let mut u := mkRawNatLit vals[i]!.toNat
    if width == 4 then
      u := pair a (pt a a) u (pair a a (mkRawNatLit vals[i+1]!.toNat) (mkRawNatLit vals[i+2]!.toNat))
    out := mkApp2 c (pair k b u (z vals[i+width-1]!)) out
  return out
end W05Row
namespace Thomson.CapFast.W05Row
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxHeartbeats 1500000
def same {α : Type} [DecidableEq α] : ITree α → ITree α → Bool
  | .leaf,.leaf => true
  | .node a l r,.node b ll rr => decide (a = b) && same l ll && same r rr
  | _,_ => false
theorem same_ok {α : Type} [DecidableEq α] {x y : ITree α} (h : same x y = true) : x = y := by
  induction x generalizing y with
  | leaf => cases y <;> simp_all [same]
  | node a l r hl hr =>
    cases y with
    | leaf => simp [same] at h
    | node b ll rr =>
      simp only [same, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1.1, hl h.1.2, hr h.2]
def checkTables {α β : Type} [DecidableEq α] [DecidableEq β]
    (x : Option (ITree α × ITree β)) (a : ITree α) (b : ITree β) : Bool :=
  match x with
  | none => false
  | some p => same p.1 a && same p.2 b
theorem tables_ok {α β : Type} [DecidableEq α] [DecidableEq β]
    {x : Option (ITree α × ITree β)} {a : ITree α} {b : ITree β}
    (h : checkTables x a b = true) : x = some (a,b) := by
  cases x with
  | none => contradiction
  | some p =>
    simp only [checkTables, Bool.and_eq_true] at h
    rw [←same_ok h.1,←same_ok h.2]
end Thomson.CapFast.W05Row
