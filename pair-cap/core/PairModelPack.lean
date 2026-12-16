/-! Pure Init sparse integer row arithmetic. The radix equality is an
integer identity, never a finite-field hash. Its soundness requires the
independent no-carry bound in PairModelPackSound. -/
namespace Thomson.Radix

abbrev Vec := List (Nat × Int)

def code (b : Nat) : Vec → Int
  | [] => 0
  | (k,t)::v => t * ((b^k : Nat) : Int) + code b v

def mass : Vec → Nat
  | [] => 0
  | (_,t)::v => t.natAbs + mass v

def scale (a : Int) (v : Vec) : Vec := v.map fun (i,t) => (i,a*t)

def consecutive : Nat → List Int → Vec
  | _,[] => []
  | i,x::xs => (i,x)::consecutive (i+1) xs

def certificate (b : Nat) (u v : Vec) :=
  mass u + mass v < b ∧ code b u = code b v
instance (b : Nat) (u v : Vec) : Decidable (certificate b u v) := by
  unfold certificate
  infer_instance

/-- Rectangular factors are stored in rows; no divisibility or
precondition on their common scale is built into the computation. -/
structure Factor where
  n : Nat
  r : Nat
  data : List (List Int)
  den : Nat

def Factor.valid (L : Factor) : Prop :=
  0 < L.den ∧ L.data.length = L.n ∧ L.data.all (fun l => l.length == L.r) = true
instance (L : Factor) : Decidable L.valid := by unfold Factor.valid; infer_instance

def Factor.row (L : Factor) (i : Nat) := L.data.getD i []

def Factor.cell (L : Factor) (i j : Nat) : Int :=
  (List.zipWith (· * ·) (L.row i) (L.row j)).sum

def Factor.cost (L : Factor) (A : Nat → Nat → Vec) : Vec :=
  (List.range L.n).flatMap fun i =>
    (List.range L.n).flatMap fun j => scale (L.cell i j) (A i j)

theorem sparse_example :
    certificate 256 [(2,8),(1,-3),(2,-6),(0,7)] [(0,7),(1,-3),(2,2)] := by decide +kernel
theorem reject_carry :
    ¬ certificate 2 [(1,1)] [(0,2)] ∧ code 2 [(1,1)] = code 2 [(0,2)] := by decide +kernel
end Thomson.Radix
#print axioms Thomson.Radix.reject_carry
