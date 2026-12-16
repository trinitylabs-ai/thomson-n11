import PairModelSieveFast

/-! Price-side checks for a packed output sheet. There is no solver
input constraint on order or multiplicity, and no atom may be dropped. -/
namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve Thomson.Radix.Ideal

abbrev Stream := List (Powers × Int)

def times' (m : Powers) (u : Stream) :=
  u.map fun (x,c) => (times m x, (1:Int)*c)
def seg' (w a : Nat) : Nat → Nat → Stream
  | 0,_ => []
  | n+1,x => ((0,0,0,0,0,0),Panel.read w a x 0)::times' (1,0,0,0,0,0) (seg' w a n (x / 2^w))
def strip' (w a : Nat) : Nat → List Nat → Stream
  | _,[] => []
  | n,x::xs => seg' w a n x ++ times' (0,1,0,0,0,0) (strip' w a (n-1) xs)
def box' (w a : Nat) : Nat → Kron.Crop → Stream
  | _,[] => []
  | n,x::xs => strip' w a n x ++ times' (0,0,1,0,0,0) (box' w a (n-1) xs)

def visible (s : Sieve.Job) (u : Sheet) : Stream :=
  u.flatMap fun z => times' z.1 (box' s.w s.a (width s z.1) z.2)
def book : Nat → Stream → Bool
  | _,[] => true
  | r,(x,_)::xs => valid x (r%2^24) && book (r>>>24) xs
def column : Nat → Stream → Vec
  | _,[] => []
  | r,(_,t)::xs => (222+r%4096,t)::column (r>>>24) xs
def fee (w : Nat) : Vec → Int
  | [] => 0
  | (k,t)::xs => (t <<< (w*k)) + fee w xs

structure Piece (w : Nat) (s : Sieve.Job) (u : Sheet) (r : Nat) (q : Int) : Prop where
  small : admissible s u = true
  slots : book r (visible s u) = true
  trace : fee w (column r (visible s u)) = q
def fitsPiece (w : Nat) (s : Sieve.Job) (u : Sheet) (r : Nat) (q : Int) :=
  admissible s u = true ∧ book r (visible s u) = true ∧ fee w (column r (visible s u)) = q
instance (w : Nat) (s : Sieve.Job) (u : Sheet) (r : Nat) (q : Int) :
    Decidable (fitsPiece w s u r q) := by unfold fitsPiece; infer_instance

inductive Checkout (w : Nat) (s : Sieve.Job) : Sheet → Int → Prop where
  | first {u : Sheet} (r : Nat) (q : Int) :
      fitsPiece w s u r q → Checkout w s u q
  | merge {u v : Sheet} {x y z : Int} :
      Checkout w s u x → Checkout w s v y → x+y=z → Checkout w s (u++v) z

def svalue (p : Plane) (s : Sieve.Job) (u : Sheet) :=
  route p s 5 0 ((p.q+1)/2) u
inductive Amount (p : Plane) (s : Sieve.Job) : Sheet → Int → Prop where
  | first (u : Sheet) (x : Int) :
      svalue p s u % cycleSize p s = x → Amount p s u x
  | merge {u v : Sheet} {x y z : Int} :
      Amount p s u x → Amount p s v y → (x+y)%cycleSize p s = z → Amount p s (u++v) z

end Thomson.DigitRoute
