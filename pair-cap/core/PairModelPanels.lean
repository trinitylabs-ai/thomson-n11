/-! Signed Kronecker Gram products in strips.
Each factor column and target row is a single unsigned natural with
biased digits. The mask makes every digit smaller than a public bound.
Only a strip of the full Gram matrix is introduced at a time. -/
namespace Thomson.Radix.Panel

structure Basis where
  n : Nat
  bits : Nat
  cols : List Nat

def tile (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + (tile w n <<< w)

def digit (w : Nat) (x i : Nat) := (x >>> (w*i)) % (2^w)
def read (w b x i : Nat) : Int := (digit w x i : Int) - (2^b:Nat)

def fits (w b n x : Nat) : Bool :=
  (x &&& ((2^(b+1)-1)*tile w n)) == x

def centered (w b n x : Nat) : Int := (x:Int) - ((2^b * tile w n:Nat):Int)

def horner (r : Nat) (f : Nat → Int) : Nat → Nat → Int
  | _,0 => 0
  | i,n+1 => f i + (r:Int) * horner r f (i+1) n

namespace Basis
def width (a : Basis) := 2*a.bits + 18
def size (a : Basis) := 2^a.width
def scaleTarget (a : Basis) := 2*a.bits + 16
def stride (a : Basis) := a.size^a.n

def valid (a : Basis) : Prop :=
  a.cols.length < 32768 ∧ a.cols.all (fits a.width a.bits a.n) = true
instance (a : Basis) : Decidable a.valid := by unfold valid; infer_instance

def col (a : Basis) (x : Nat) := read a.width a.bits x

def panel (a : Basis) (i h : Nat) :=
  (a.cols.map fun x =>
    horner a.stride (a.col x) i h * centered a.width a.bits a.n x).sum

def target (a : Basis) : List Nat → Int
  | [] => 0
  | x::xs => centered a.width a.scaleTarget a.n x + (a.stride:Int) * a.target xs

def checked (a : Basis) (i : Nat) (g : List Nat) : Prop :=
  i + g.length ≤ a.n ∧ g.all (fits a.width a.scaleTarget a.n) = true ∧
    a.panel i g.length = a.target g
instance (a : Basis) (i : Nat) (g : List Nat) : Decidable (a.checked i g) := by
  unfold checked; infer_instance

def raw (a : Basis) (g : List Nat) (i j : Nat) : Int :=
  read a.width a.scaleTarget (g.getD i 0) j

def gram (a : Basis) (i j : Nat) : Int :=
  (a.cols.map (fun x => a.col x i * a.col x j)).sum

end Basis
end Thomson.Radix.Panel
