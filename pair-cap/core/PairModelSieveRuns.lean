import PairModelSievePacked

namespace Thomson.Radix.Sieve
abbrev Columns := List Sheet

def sumScore (p : Plane) (s : Job) (v : Columns) := (v.map (score p s)).sum
def margin (s : Job) (v : Columns) :=
  (v.map (fun x => (x.length*(s.n^3*2^s.a))^2)).sum
def sampled (s : Job) (v : Columns) := s.a < s.w ∧ v.all (admissible s) = true
instance (s : Job) (v : Columns) : Decidable (sampled s v) := by
  unfold sampled; infer_instance

def edge : List (Ideal.Powers × Int) :=
  [((0,0,0,0,0,0),1),((2,0,0,0,0,0),-1)]
def triangle : List (Ideal.Powers × Int) :=
  [((0,0,0,0,0,0),1),((2,0,0,0,0,0),-1),((0,2,0,0,0,0),-1),
    ((0,0,0,2,0,0),-1),((1,1,0,1,0,0),2)]
end Thomson.Radix.Sieve
