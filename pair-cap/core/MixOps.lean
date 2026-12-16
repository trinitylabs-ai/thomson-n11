import CurveData
import PairModelLayout

/-! A tensor Bernstein transform, one index at a time. The stored table
is checked against the signed source, and no cell is sampled. -/
namespace Thomson.Mix
open PairModel.Layout
abbrev V := List Int
abbrev M := List V
abbrev T := List M

def comb {α : Type} (zero : α) (f : Int → α → α → α) : V → List α → α
  | [], _ => zero
  | _::_, [] => zero
  | c::cs, y::ys => f c y (comb zero f cs ys)

def ax (c y x : Int) := c*y+x

def axList {α : Type} (f : Int → α → α → α) (c : Int) : List α → List α → List α
  | [], _ => []
  | _::_, [] => []
  | a::as', b::bs => f c a b::axList f c as' bs

def z1 : V := List.replicate 12 0
def z2 : M := List.replicate 12 z1
def z3 : T := List.replicate 12 z2

def step3 (t : T) (b : V) : M := comb z2 (axList (axList ax)) b t
def step2 (m : M) (b : V) : V := comb z1 (axList ax) b m
def step1 (v : V) (b : V) : Int := comb 0 ax b v

def test2 (m : M) (floor : Int) : Bool :=
  Curve.mat.all fun by' =>
    let v := step2 m by'
    Curve.mat.all fun bz => decide (floor ≤ step1 v bz)

def test3 (t : T) (floor : Int) : Bool :=
  Curve.mat.all fun bx => test2 (step3 t bx) floor

def upd {α : Type} (f : α → α) : Nat → List α → List α
  | _, [] => []
  | 0, x::xs => f x::xs
  | k+1, x::xs => x::upd f k xs

def bump (a b c : Nat) (w : Int) := upd (upd (upd (w + ·) c) b) a

def sym (a b c : Nat) (w : Int) (t : T) : T :=
  let t := bump a b c w t
  let t := bump a c b w t
  let t := bump b a c w t
  let t := bump b c a w t
  let t := bump c a b w t
  bump c b a w t

def put (k : Nat) (w : Int) (t : T) : T :=
  if w = 0 then t else
  sym (atSlot triple24 k 0) (atSlot triple24 k 1) (atSlot triple24 k 2) w t

def tensor : Nat → List Int → T → T
  | _, [], t => t
  | k, c::cs, t => tensor (k+1) cs (put k c t)

def legal (k : Nat) (v : Int) : Prop :=
  v = 0 ∨ (atSlot triple24 k 0 < 12 ∧ atSlot triple24 k 1 < 12 ∧ atSlot triple24 k 2 < 12)

def law : Nat → List Int → Bool
  | _, [] => true
  | k, c::cs => (decide (c = 0 ∨ (atSlot triple24 k 0 < 12 ∧ atSlot triple24 k 1 < 12 ∧
        atSlot triple24 k 2 < 12))) && law (k+1) cs

def scale : Int := 10^16

def debitOK (d : Nat) : List Int → List Int → Bool
  | _, [] => true
  | [], _::_ => false
  | r::rs, c::cs =>
      decide ((r * scale - (d:Int) * c).natAbs + ((d:Int) * c).natAbs =
        (r * scale).natAbs) && debitOK d rs cs

def mass (cs : List Int) : Int := (cs.map fun x => (x.natAbs : Int)).sum
def target : Int := 144000000000
def required (cs : List Int) : Int := (target - mass cs) * 6 * (Curve.den:Int)^3
end Thomson.Mix
