import PairModelSievePacked

/-! A balanced interval sum keeps large temporary integers rare. Each
coefficient is shifted within a short lane; lane totals are merged
pairwise, starting with adjacent lanes. -/
namespace Thomson.Radix.Sieve

def partialShift (p : Plane) (s : Job) (lo : Nat) (t : Patch) : Int :=
  layer s.w s.a (width s t.1) t.2 <<< (s.w * (address p t.1 - lo))

def route (p : Plane) (s : Job) : Nat → Nat → Nat → Sheet → Int
  | 0,lo,_,x => (x.map (partialShift p s lo)).sum
  | n+1,lo,m,x =>
    let k := lo + m
    let test := fun t : Patch => decide (address p t.1 < k)
    route p s n lo (m/2) (x.filter test) +
      (route p s n k (m/2) (x.filter (fun t => !(test t))) <<< (s.w*m))
def fast (p : Plane) (s : Job) (x : Sheet) :=
  (route p s 5 0 ((p.q+1)/2) x)^2 % cycleSize p s

end Thomson.Radix.Sieve
