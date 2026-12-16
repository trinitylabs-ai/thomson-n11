import Init
/-! Sparse address evaluation. Entries may share the same address.
The untrusted plan is verified once and used for every packed column. -/
namespace Thomson.Scatter
inductive Tree where
  | one (i : Nat)
  | join (d : Nat) (a b : Tree)
def val (w : Nat) (v : Nat → Nat) : Tree → Nat
  | .one i => v i
  | .join d a b => val w v a + (val w v b <<< (w*d))
def order : Tree → List Nat
  | .one i => [i]
  | .join _ a b => order a ++ order b
def matchesAt (f : Nat → Nat) (s : Nat) : Tree → Bool
  | .one i => f i == s
  | .join d a b => matchesAt f s a && matchesAt f (s+d) b

structure Plan where
  offset : Nat
  t : Tree

def gather (w : Nat) (g : Plan) (v : Nat → Nat) :=
  val w v g.t <<< (w*g.offset)
def pick (u x i : Nat) := ((x >>> (u*i)) % (2^u))
def apply (u w : Nat) (g : Plan) (x : Nat) := gather w g (pick u x)
def good (n : Nat) (g : Plan) (f : Nat → Nat) :=
  matchesAt f g.offset g.t && (order g.t).mergeSort == List.range n
def square (u w : Nat) (g : Plan) (z x : Nat) :=
  ((apply u w g x:Int) - z)^2
def sumSq (u w : Nat) (g : Plan) (z : Nat) (xs : List Nat) :=
  (xs.map (square u w g z)).sum
end Thomson.Scatter
