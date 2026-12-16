import SignedPack
import PairModelPack

/-! Sparse rows with repeated slots are accepted. A successful zero
test is sufficient, regardless of the ordering of the vectors.
Insufficient recursion fuel simply leaves the two tails concatenated. -/
namespace Thomson.Radix.Collection
open Thomson.FixedRows

def join : Nat → Vec → Vec → Vec
  | 0,u,v => u ++ v
  | _+1,[],v => v
  | _+1,u,[] => u
  | n+1,(i,x)::u,(j,y)::v =>
    if i < j then (i,x)::join n u ((j,y)::v)
    else if j < i then (j,y)::join n ((i,x)::u) v
    else (i,x+y)::join n u v

def flatten : Nat → Terms → Vec
  | _,[] => []
  | i,c::cs => consecutive i c ++ flatten (i+c.length) cs

def dense (r : Row) : Vec := (0,r.base)::flatten 1 r.coeff

abbrev Arm := Nat × Vec

def merge (den : Nat) : List Arm → Vec
  | [] => []
  | (d,r)::rs => join 8192 (scale ((den/d:Nat):Int) r) (merge den rs)

def per (den : Nat) (s : Arm) : Bool := 0 < s.1 && den % s.1 == 0

def test (den : Nat) (xs : List Arm) : Prop :=
  0 < den ∧ xs.all (per den) = true ∧ (merge den xs).all (fun a => a.2 == 0) = true

instance (den : Nat) (xs : List Arm) : Decidable (test den xs) := by
  unfold test
  infer_instance

theorem demo : test 6 [(2,[(0,2),(3,-1)]),(3,[(0,-3)]),(6,[(3,3)])] := by decide +kernel
theorem bad_den : ¬ test 6 [(4,[(0,1)]),(3,[(0,-1)])] := by decide +kernel
end Thomson.Radix.Collection
