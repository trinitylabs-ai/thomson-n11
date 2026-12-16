import PairModelKronSpace
import PairModelPowers24
namespace Thomson.Radix.Kron

def ea (i : Nat) := i/325
def eb (i : Nat) := i/25%13
def ec (i : Nat) := i%25
def axis (r i : Nat) := if r = 0 then ea i else if r = 1 then eb i else ec i
def pos (a b c : Nat) := (13*a+b)*25+c
def atSlot (r i j : Nat) :=
  if r = 0 then pos j (eb i) (ec i)
  else if r = 1 then pos (ea i) j (ec i)
  else pos (ea i) (eb i) j

def good (i : Nat) := decide (ea i + eb i + ec i ≤ 24)
def current (r i : Nat) : Vec :=
  if r = 3 then [(Four.tag24 (ea i) (eb i) (ec i),1)]
  else (table24 (axis r i)).map fun a =>
    (atSlot r i a.1,a.2*((2^(24-axis r i):Nat):Int))

def link (r : Nat) (x y : Vec) : Prop :=
  x.all (fun a => good a.1) = true ∧ Ideal.agrees (Ideal.sorted 12 (Mixed.push (current r) x)) y
instance (r : Nat) (x y : Vec) : Decidable (link r x y) := by unfold link; infer_instance

inductive Done (r : Nat) : Vec → Vec → Prop where
  | node {u v : Vec} : link r u v → Done r u v
  | append {u v w x y : Vec} :
      Done r u v → Done r w x → Ideal.agrees (Four.plus v x) y → Done r (u ++ w) y
  | start {u v w : Vec} : Done r u v → Ideal.agrees u w → Done r w v

def family (x y : Vec) : Prop :=
  ∃ u v w, Done 0 x u ∧ Done 1 u v ∧ Done 2 v w ∧ Done 3 w y

def den (q : Nat) := q*2^72
end Thomson.Radix.Kron
