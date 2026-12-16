import PairModelRouteGroups
import PairModelRouteInvoice

/-! A complete paid local-four amount with no arithmetic hypotheses.
Three frame congruences accept arbitrary signed integer projections.
The final budget prevents a congruence or radix carry from hiding a
single coefficient in the physical vector. -/
namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve

def sliceScore (w : Nat) (p : Plane) (u : List (Ideal.Powers × Int)) : Int :=
  (u.map fun x => Int.shiftLeft x.2 (w*lin p x.1)).sum

def pay (s : Sieve.Job) (p : Plane) (a b c : Int) :=
  (a + sliceScore s.w p edge * b + sliceScore s.w p triangle * c) % cycleSize p s

/-- The final output sheet is itself partitionable independently of the
input matrix columns. Only arithmetic data are shared by the pieces. -/
structure Index (s : Sieve.Job) (h : Atlas) (x : Sheet) (r : Triple) (q : Int) : Prop where
  good : Checkout s.w s x q
  a : Amount h.a s x r.a
  b : Amount h.b s x r.b
  c : Amount h.c s x r.c

def receiptSum (s : Sieve.Job) (h : Atlas) (a b : Triple) : Triple :=
  ⟨(a.a+b.a)%cycleSize h.a s, (a.b+b.b)%cycleSize h.b s, (a.c+b.c)%cycleSize h.c s⟩

theorem Index.join {s : Sieve.Job} {h : Atlas} {x y : Sheet} {a b : Triple} {q t : Int}
    (hx : Index s h x a q) (hy : Index s h y b t) :
    Index s h (x++y) (receiptSum s h a b) (q+t) :=
  ⟨.merge hx.good hy.good rfl, .merge hx.a hy.a rfl, .merge hx.b hy.b rfl, .merge hx.c hy.c rfl⟩

structure Take (s : Sieve.Job) (h : Atlas) (a b c r : Triple) : Prop where
  aok : pay s h.a a.a b.a c.a = r.a % cycleSize h.a s
  bok : pay s h.b a.b b.b c.b = r.b % cycleSize h.b s
  cok : pay s h.c a.c b.c c.c = r.c % cycleSize h.c s

structure Check (s : Sieve.Job) (n d ma mb mc : Nat) (y : Vec) (q : Int) : Prop where
  wide : s.n ≤ 17
  base : s.a < s.w
  positive : 0 < d
  money : ma + 2*mb + 6*mc + n*(s.n^3*2^s.a)+1 < 2^s.w
  cheap : mass (scale d y) + n*(s.n^3*2^s.a) < 2^s.w
  total : fee s.w (scale d y) = q

end Thomson.DigitRoute
