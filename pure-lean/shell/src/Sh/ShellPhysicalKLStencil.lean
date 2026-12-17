import ShellPhysicalKLCauchy
import ShellPhysicalKLInt

/-! A four-dimensional sparse stencil for the pair prices and the
eighth Taylor polynomial, including the degree-eight norm remainder.
Only integers occur in this file. -/
namespace Thomson.PackedShell.Stencil
open Thomson.Frame33.KL Convolution

structure Bin where
  c : Int
  s : Int
  v : Int

def scale : Int := 2^88
def top : Int := 24830281
def bot : Int := 33554432

def angle (x z d b : Int) : Prop :=
  signed b*d ≤ signed (scale*x)*z ∧ signed (scale*x)*z ≤ signed (b+1)*d
instance (x z d b : Int) : Decidable (angle x z d b) := by
  unfold angle;infer_instance

def verified (e : Entry) (u : Bin) : Prop :=
  angle (rawDot e.i e.j) 1 (N e.i*N e.j) u.c ∧
  angle 1 (area e.i e.j) (N e.i*N e.j) u.s ∧
  angle 1 2 1 u.v
instance (e : Entry) (u : Bin) : Decidable (verified e u) := by
  unfold verified;infer_instance

structure Row where
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  a : Int
  b : Int
  c : Int
  r : Int
  d : Int

def key (t : Row) := 9261*t.i+(441*t.j+(21*t.l+t.k))
def deg (t : Row) := t.i+t.j+t.k+t.l

def left (a l : Int) := min (a*l) (a*(l+1))
def right (a l : Int) := max (a*l) (a*(l+1))

def num (f : Int → Int → Int) (u : Bin) (p : Row) :=
  (((f p.a u.c + f p.b u.s + p.c*scale)*bot + f p.r u.v * top)*(grid:Int))*top^deg p

def den (p : Row) := ((p.d*scale)*bot)*bot^deg p
def lo (u : Bin) (p : Row) := num left u p / den p
def hi (u : Bin) (p : Row) := - ((- num right u p) / den p)

def checkRow (n : Nat) (u : Bin) (p : Row) :=
  decide (deg p ≤ n ∧ 0 < p.d ∧ (lo u p).natAbs < 2^52 ∧ (hi u p).natAbs < 2^52)

inductive Tree where
  | tip (p : Row)
  | fork (l r : Tree)

def size : Tree → Nat
  | .tip _ => 1
  | .fork l r => size l + size r
def start : Tree → Nat
  | .tip p => key p
  | .fork l r => min (start l) (start r)
def good (n : Nat) (u : Bin) : Tree → Bool
  | .tip p => checkRow n u p
  | .fork l r => good n u l && good n u r

def pack (v : Row → Nat) : Tree → Nat
  | .tip p => v p
  | .fork l r =>
    let d := min (start l) (start r)
    (pack v l <<< (width*(start l-d))) + (pack v r <<< (width*(start r-d)))

def packet (v : Row → Nat) (t : Tree) := pack v t <<< (width*start t)
def pos (f : Row → Int) (p : Row) := (f p).toNat
def minus (f : Row → Int) (p : Row) := (-f p).toNat
def replay (n : Nat) (u : Bin) (x : Ends) (t : Tree) :=
  size t ≤ 512 ∧ good n u t = true ∧
  packet (pos (lo u)) t = x.lp ∧ packet (minus (lo u)) t = x.hn ∧
  packet (pos (hi u)) t = x.hp ∧ packet (minus (hi u)) t = x.ln
instance (n : Nat) (u : Bin) (x : Ends) (t : Tree) : Decidable (replay n u x t) := by
  unfold replay;infer_instance

end Thomson.PackedShell.Stencil
