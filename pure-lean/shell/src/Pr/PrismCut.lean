import PrismBook
import PrismBudgetInt
import PrismCycle
/-! Grouping the 4-variable price. All multiplications in a lane
are cyclic modulo 2^(384*23557)-1. -/
namespace Thomson.Prism.Route.Fold
open Thomson.EarlyJet.Price74
abbrev Lane := List (Fin 4)
def letters (t : Term) : Lane :=
  List.replicate t.a 0 ++ List.replicate t.b 1 ++ List.replicate t.c 2 ++ List.replicate t.d 3
def allowed (t : Term) := decide (2 ≤ t.deg ∧ t.deg ≤ 6)
def signed (s : Fin 4) (j : Nat) : Int :=
  (-1)^((s.val%2)*fst j + (s.val/2)*snd j)
def coord (i : I) (s : Fin 4) (p : Local) (j : Fin 4) : Int :=
  ((List.finRange 19).map fun k =>
    (p.coeff j k * signed s (k.val+1)) <<< (384 * frozen.w i (k.val+1))).sum
def modulus : Int := Cycle.modulus 384 23557
def val (a : Fin 4 → Int) : Lane → Int
  | [] => 1
  | [i] => a i
  | i::j::t => (a i * val a (j::t)) % modulus
def rhs (t : Term) := ((letters t).drop 3,t.q * relative t.deg)
def bucket (b : Lane) (ts : List Term) :=
  (ts.filter fun t => (letters t).take 3 == b).map rhs
def one (a : Fin 4 → Int) (b : Lane) (terms : List (Lane × Int)) :=
  let h := (terms.map fun t => t.2 * val a t.1).sum
  (val a b * h) % modulus
def bill (a : Fin 4 → Int) (ts : List Term) (bs : List Lane) :=
  (bs.map fun b => one a b (bucket b ts)).sum
def keys (ts : List Term) := (ts.map fun t => (letters t).take 3).eraseDups
def evaluate (i : I) (s : Fin 4) (p : Local) (start n : Nat) :=
  let t := p.terms.filter allowed
  bill (coord i s p) t (((keys t).drop start).take n)
end Thomson.Prism.Route.Fold
