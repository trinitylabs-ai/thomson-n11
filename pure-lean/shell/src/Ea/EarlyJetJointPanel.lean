import EarlyJetJoint
/-
Signed extension of Radix.Panel.  The 19-vector and 19×19 block have
their own checked bias, so already-checked quadratics are reused as-is.
-/
namespace Thomson.EarlyJet.Kro.Joint
open Packet Packed
namespace Bank
open Thomson.Radix.Panel (fits centered tile digit)
abbrev Col := Int × Nat × Nat
def src := 2^lane
def pitch := src^380
def cb := 122
def pad := 2^bits*tile lane 19
def copy (v : Int × Kro.Vec) (x : Nat) : Col := (v.1,pad,x)
def combine (t : Hints) (l : List Nat) :=
  (t.g.zip l).map fun z => copy z.1 z.2
def sourceCols (a : S → S → Hints) (b : S → S → List Nat) (e : PairRow) :=
  combine (a e.i e.j) (b e.i e.j)
def aux (a : S → S → Hints) (b : S → S → List Nat) (l : List PairRow) :=
  l.flatMap (sourceCols a b)
def bonus (F : List (Nat × Nat)) : List Col := F.map fun x => ((-1:Int),x)
def good (z : Col) :=
  decide (-1 ≤ z.1 ∧ z.1 ≤ 1) && fits lane bits 19 z.2.1 && fits lane bits 361 z.2.2
def valid (l : List Col) : Prop := l.length < 1024 ∧ l.all good = true
instance (l : List Col) : Decidable (valid l) := by unfold valid;infer_instance
def lookup (x : Col) (a : Nat) :=
  if a < 19 then Thomson.Radix.Panel.read lane bits x.2.1 a else
    Thomson.Radix.Panel.read lane bits x.2.2 (a-19)
def padded (x : Col) : Int :=
  centered lane bits 19 x.2.1 + (src:Int)^19 * centered lane bits 361 x.2.2
def contribution (i h : Nat) (x : Col) : Int :=
  x.1 * Thomson.Radix.Panel.horner pitch (lookup x) i h * padded x
def result (l : List Col) (i h : Nat) : Int :=
  (l.map (contribution i h)).sum
def gram (l : List Col) (a b : Nat) :=
  (l.map fun x => x.1 * lookup x a * lookup x b).sum
def target : List Nat → Int
  | [] => 0
  | x::xs => centered lane cb 380 x + (pitch:Int) * target xs
def fetch (g : List Nat) (i j : Nat) :=
  Thomson.Radix.Panel.read lane cb (g.getD i 0) j
def checked (l : List Col) (i : Nat) (g : List Nat) : Prop :=
  i+g.length ≤ 380 ∧ g.all (fits lane cb 380) = true ∧ result l i g.length = target g
instance (l : List Col) (i : Nat) (g : List Nat) : Decidable (checked l i g) := by
  unfold checked;infer_instance
inductive Complete (l : List Col) : Nat → List Nat → Prop where
  | nil : Complete l 380 []
  | append {i : Nat} {g rest : List Nat} : checked l i g →
    Complete l (i+g.length) rest → Complete l i (g++rest)
end Bank
end Thomson.EarlyJet.Kro.Joint
