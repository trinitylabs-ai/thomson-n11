import PairModelPanels
import HarmonicIndex

namespace Thomson.Radix.Fan
open Panel
/-! Bivariate dyadic-free stencils. Indices are actual pairs of exponents;
the ordering affects the speed of collection only. -/
abbrev UV := List (Nat × Nat × Int)
abbrev Frame := Nat → Nat → UV
def add : Nat → UV → UV → UV
  | 0,x,y => x ++ y
  | _+1,[],y => y
  | _+1,x,[] => x
  | d+1,(a,b,n)::p,(c,e,m)::q =>
    if a < c ∨ (a = c ∧ b < e) then (a,b,n)::add d p ((c,e,m)::q)
    else if c < a ∨ (a = c ∧ e < b) then (c,e,m)::add d ((a,b,n)::p) q
    else (a,b,n+m)::add d p q
def blend (x y : UV) := add 240 x y
def translate (i j : Nat) (k : Int) (x : UV) :=
  x.map fun (a,b,n) => (a+i,b+j,n*k)
def heightX (A : Frame) : Frame := fun i j =>
  blend (blend (A (i+2) j) (A i j)) (translate 1 0 2 (A (i+1) j))
def heightY (A : Frame) : Frame := fun i j =>
  blend (blend (A i (j+2)) (A i j)) (translate 0 1 2 (A i (j+1)))
def run (A : Frame) : Nat → Frame
  | 0 => A
  | n+1 => heightY (heightX (run A n))

def sparse (i j : Nat) (c : Int) : UV := if c = 0 then [] else [(i,j,c)]
def fill (q : Nat) (M : Nat → Nat → Int) (i j : Nat) : UV :=
  (List.range q).flatMap fun k => (List.range q).flatMap fun r =>
    sparse k r (M (i*q+k) (j*q+r))
def seed (d q : Nat) (M : Nat → Nat → Int) : Frame :=
  fun i j => if i < d ∧ j < d then fill q M i j else []

structure Input where
  l : Nat
  odd : Bool
  d : Nat
  q : Nat
  A : Basis
  G : List Nat

def Input.initial (t : Input) := seed t.d t.q (t.A.raw t.G)
def Input.valid (t : Input) : Prop :=
  t.l ≤ 16 ∧ 0 < t.q ∧ t.d ≤ 17 ∧ t.A.n = t.d*t.q ∧ t.A.valid ∧ t.A.checked 0 t.G ∧ t.G.length = t.A.n
instance (t : Input) : Decidable t.valid := by unfold Input.valid; infer_instance
end Thomson.Radix.Fan
