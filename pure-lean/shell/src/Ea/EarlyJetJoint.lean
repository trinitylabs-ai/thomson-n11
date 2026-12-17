import EarlyJetLocal
import EarlyJetCompact
import PairModelPanels

namespace Thomson.EarlyJet.Kro.Joint
open Packet
open Thomson.Radix.Panel (read fits centered)
def R : Int := 1000000000000000
def rate : Int := 2200001 * 100000000
def weight (i j : S) := 2*M*(dd i j)^4
def bits := 53
def lane := 128
def wide := 2815
def slot (x : Nat) (p q : C) : Int := read lane bits x (19*p.val+q.val)
def row (i j : S) (k : Nat) (p : C) : Int :=
  let m := if k=1 then i else j
  let b := (vel m p 0 * (pos i 1*pos j 2-pos i 2*pos j 1) +
    vel m p 1 * (pos i 2*pos j 0-pos i 0*pos j 2) +
    vel m p 2 * (pos i 0*pos j 1-pos i 1*pos j 0))
  if k = 0 then ll i j p*dd i j else if k = 2 then ww i j p*dd i j
  else b*(if k=1 then den j else den i)

def line (b : Int) (a : C → Int) : Word :=
  let l := List.ofFn a
  ⟨Packed.horner b l,(l.map fun z => (z.natAbs:Int)).sum⟩

def wrow (b : Int) (i j : S) (k : Nat) := line b (row i j k)
def ww2 (w : Nat) (i j : S) (k l : Nat) : Word :=
  let left := wrow ((base w)^19) i j
  let right := wrow (base w) i j
  ((left k).mul (right l)).sum ((left l).mul (right k))

def slots : List (Nat × Nat) :=
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]

def term (w : Nat) (i j : S) (v : Vec) : Word :=
  aggregate (fun a => (ww2 w i j a.1.1 a.1.2).scale a.2) (slots.zip v)

def expand (w x : Nat) : Word :=
  let c := List.ofFn fun p : C => Packed.horner (base w) (List.ofFn (slot x p))
  ⟨Packed.horner ((base w)^19) c,2^bits⟩

def near (i j : S) (v : Vec) (x : Nat) : Bool :=
  bounded wide 361
    (((term wide i j v).scale rate).sub ((expand wide x).scale (weight i j)))
      (weight i j).toNat

def agree (i j : S) (t : Hints) (xs : List Nat) : Prop :=
  xs.length = t.g.length ∧ xs.length = 10 ∧
  (t.g.zip xs).all (fun a => decide (-1 ≤ a.1.1 ∧ a.1.1 ≤ 1) &&
    fits lane bits 361 a.2 && near i j a.1.2 a.2) = true

instance (i j : S) (t : Hints) (xs : List Nat) : Decidable (agree i j t xs) := by
  unfold agree;infer_instance

end Thomson.EarlyJet.Kro.Joint
