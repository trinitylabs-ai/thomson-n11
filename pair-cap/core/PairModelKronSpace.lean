import PairModelKron
import PairModelPort

namespace Thomson.Radix.Kron
open Panel
def offset (i : Nat) (u : Vec) := u.map fun t => (t.1+i,t.2)

def segment (w b : Nat) : Nat → Nat → Vec
  | 0,_ => []
  | n+1,x => (0,read w b x 0) :: offset 1 (segment w b n (x / 2^w))

def plate (w b : Nat) : Nat → List Nat → Vec
  | _,[] => []
  | n,x::xs => segment w b n x ++ offset 25 (plate w b (n-1) xs)

def space (w b : Nat) : Nat → Crop → Vec
  | _,[] => []
  | n,x::xs => plate w b n x ++ offset 625 (space w b (n-1) xs)

def tagAt (k : Nat) (v : Vec) : Vec :=
  v.map fun t => (Four.tag24 (t.1%25) (t.1/25%25) (t.1/625+k),t.2)
def step (w b k : Nat) (x : List Nat) (v z : Vec) : Prop :=
  k ≤ 24 ∧ Ideal.agrees (Four.plus
    (Ideal.sorted 10 (tagAt k (plate w b (25-k) x))) v) z
instance (w b k : Nat) (x : List Nat) (v z : Vec) : Decidable (step w b k x v z) := by
  unfold step;infer_instance

inductive Fold (w b : Nat) : Nat → Crop → Vec → Prop where
  | nil (k : Nat) : Fold w b k [] []
  | cons {k : Nat} {x : List Nat} {xs : Crop} {v u : Vec} :
      Fold w b (k+1) xs v → step w b k x v u → Fold w b k (x::xs) u

end Thomson.Radix.Kron
