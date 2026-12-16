import PairModelRouteScatter
import PairModelRouteTally

/-! A three-lane scatter bill.  Split powers retain the same settings
and a single centered column representation across all three lanes. -/
namespace Thomson.DigitRoute.Compact
open Thomson.Radix.Sieve

structure Add (w : Nat) (v : Triplet) (x y z : Triple) : Prop where
  a : (x.a + y.a) % frame w v.a.p = z.a
  b : (x.b + y.b) % frame w v.b.p = z.b
  c : (x.c + y.c) % frame w v.c.p = z.c

inductive Invoice (w : Nat) (s : Settings) (v : Triplet) (x : Triple) :
    Nat → Triple → Prop where
  | part {n : Nat} {r : Triple} (data : List Nat) :
      Payment w s v x n r data → Invoice w s v x n r
  | merge {m n : Nat} {a b c : Triple} :
      Invoice w s v x m a → Invoice w s v x n b → Add w v a b c → Invoice w s v x (m+n) c

/-- Internal nodes of the sum need no extra integer hints. -/
def subtotal (w : Nat) (v : Triplet) (a b : Triple) : Triple :=
  ⟨(a.a + b.a) % frame w v.a.p,(a.b + b.b) % frame w v.b.p,(a.c + b.c) % frame w v.c.p⟩

theorem Invoice.join {w : Nat} {s : Settings} {v : Triplet} {x : Triple}
    {m n : Nat} {a b : Triple} (ha : Invoice w s v x m a) (hb : Invoice w s v x n b) :
    Invoice w s v x (m+n) (subtotal w v a b) :=
  .merge ha hb ⟨rfl,rfl,rfl⟩

/-- Setup does not depend on the prices or any of the real inequalities.
Only the slope table and the degree bound are needed for an address plan. -/
structure Layout (h : Atlas) (w : Nat) (s : Settings) (v : Triplet) (x : Triple) : Prop where
  fields : Distinct h
  safe : s.a < s.w
  aa : v.a.p = h.a
  bb : v.b.p = h.b
  cc : v.c.p = h.c
  a : fitsMap s v.a = true
  b : fitsMap s v.b = true
  c : fitsMap s v.c = true
  keys : Holds (checkDeg s) s.n
  shift : Origin w s v x

end Thomson.DigitRoute.Compact
