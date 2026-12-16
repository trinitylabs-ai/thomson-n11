import Positive
namespace Thomson.Price13.Poly
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
abbrev P := List ℤ
def den : ℤ := 10^7
def a0 : ℤ := 128 * (2^101 * 10^20)
def plus : P → P → P
  | [],q => q
  | a::p,[] => a::p
  | a::p,b::q => (a+b)::plus p q
def scale (a : ℤ) (p : P) := p.map (a*·)
def prodP : P → P → P
  | [],_ => []
  | a::p,q => plus (scale a q) (0::prodP p q)
def clear : P → P
  | [] => []
  | a::p => (a*den^p.length)::clear p
def shift (k : ℤ) : P → P
  | [] => []
  | a::p => let s := shift k p; plus [a] (plus (scale k s) (0::s))
def lower (w : ℤ) : P → ℤ
  | [] => 0
  | a::p => a + min 0 (lower w p*w)
def rep : ℕ → P
  | 0 => [0,128]
  | 1 => [-64,0,192]
  | 2 => [0,-192,0,320]
  | 3 => [48,0,-480,0,560]
  | 4 => [0,240,0,-1120,0,1008]
  | 5 => [-40,0,840,0,-2520,0,1848]
  | 6 => [0,-280,0,2520,0,-5544,0,3432]
  | _ => [35,0,-1260,0,6930,0,-12012,0,6435]
def totalP (r : List ℤ) : List ℕ → P
  | [] => []
  | i::is => plus (scale (r.getD i 0) (rep i)) (totalP r is)
def target (e : NonPrice) :=
  let r := globalRow rates e.a e.b
  plus [128*charge e.target] (scale (2*10^20) (totalP r (List.range r.length)))
def surplus (e : NonPrice) :=
  let p := target e
  plus [a0^2] (prodP [-2,2] (prodP p p))

inductive Tree where
  | leaf
  | split (l r : Tree)
def test (p : P) (a b : ℤ) : Tree → Bool
  | .leaf => decide (0 ≤ lower (b-a) (shift a p))
  | .split l r => test p a ((a+b)/2) l && test p ((a+b)/2) b r

def valid (i : ℕ) (w : Tree) :=
  let e := rates.others.getD i default
  decide (e.high < den) && decide ((globalRow rates e.a e.b).length = 8) &&
  test (clear (surplus e)) e.low e.high w
end Thomson.Price13.Poly
