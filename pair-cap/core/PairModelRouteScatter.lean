import PairModelRoutePass
import ScatterFastCheck

/-! Scatter plans accept compact input digits, including many inputs
sharing a destination. Correctness is checked after the rotation, once
per plan. The evidence is independent of all column coefficient data. -/
namespace Thomson.DigitRoute.Compact
open Thomson.Radix.Sieve

structure Map where
  p : Plane
  a : Scatter.Plan

def fitsMap (s : Settings) (t : Map) :=
  Scatter.fast s.n t.a (fun j => address t.p (mon s.keys j))

structure Triplet where
  a : Map
  b : Map
  c : Map

def total (w : Nat) (s : Settings) (t : Map) (shift : Nat) (xs : List Nat) :=
  Scatter.sumSq s.w w t.a shift xs % (((1 <<< (w*t.p.q) : Nat):Int)-1)

structure Origin (w : Nat) (s : Settings) (v : Triplet) (x : Triple) : Prop where
  a : Scatter.apply s.w w v.a.a (zeroPack s) = x.a.toNat
  b : Scatter.apply s.w w v.b.a (zeroPack s) = x.b.toNat
  c : Scatter.apply s.w w v.c.a (zeroPack s) = x.c.toNat

structure Payment (w : Nat) (s : Settings) (v : Triplet) (x : Triple)
    (n : Nat) (r : Triple) (data : List Nat) : Prop where
  length : data.length = n
  fit : data.all (fits s) = true
  a : total w s v.a x.a.toNat data = r.a
  b : total w s v.b x.b.toNat data = r.b
  c : total w s v.c x.c.toNat data = r.c

end Thomson.DigitRoute.Compact
