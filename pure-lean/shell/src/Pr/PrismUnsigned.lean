import PrismCut
/-! An implementation of the Fold projection with nonnegative residues.
All signed scalars are moved to their residues before the last multiply,
so kernel normalization needs no case analysis on products of large integers. -/
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
def m := Cycle.modulus 384 23557
def num (a : Fin 4 → Int) (j : Fin 4) := (a j % (m:Int)).toNat

def val (a : Fin 4 → Nat) : Lane → Nat
  | [] => 1
  | [i] => a i
  | i::j::t => (a i * val a (j::t)) % m

def times (c : Int) (t : Nat) : Nat :=
  match c with
  | .ofNat k => k*t
  | .negSucc k => k.succ*(m-t)

def one (a : Fin 4 → Nat) (b : Lane) (terms : List (Lane × Int)) :=
  let h := (terms.map fun t => times t.2 (val a t.1)).sum
  val a b * h
def bill (a : Fin 4 → Nat) (ts : List Term) (bs : List Lane) :=
  (bs.map fun b => one a b (bucket b ts)).sum
def evaluate (i : I) (s : Fin 4) (p : Local) (start n : Nat) :=
  let t := p.terms.filter allowed
  bill (num (coord i s p)) t (((keys t).drop start).take n)
end Thomson.Prism.Route.Fold.U
