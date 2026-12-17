import ShellPhysicalKLBank

namespace Thomson.PackedShell.Convolution
def width : Nat := 166
def dim : Nat := 194481
def small : Nat := 50
def grid : Nat := 2^40

structure Ends where
  lp : Nat
  ln : Nat
  hp : Nat
  hn : Nat

def mask (s x : Nat) := x*((((2^(width*9261))^(21*s))-1)/(2^width-1))

def high (a b : Nat) := (a + mask 1 (2^small-1)) &&& (b + mask 1 (2^small-1))

def disjoint (a b : Nat) := (high a b &&& mask 1 (2^small)) == 0

def narrow (a : Nat) := (a &&& mask 1 (2^small-1)) == a

def valid (e : Ends) : Bool :=
  narrow e.lp && narrow e.ln && narrow e.hp && narrow e.hn &&
    disjoint e.lp e.hn && disjoint e.ln e.hp

def compareRaw (left right : Nat) : Bool :=
  let diff := left-right
  (diff+right == left) && ((diff &&& mask 2 (2^160-1)) == diff)

def squareLo (x y : Ends) :=
  compareRaw (x.lp*x.lp + x.ln*x.ln + grid*y.hn)
    (2*(x.hp*x.hn) + grid*y.lp)
def squareHi (x y : Ends) :=
  compareRaw (2*(x.lp*x.ln) + grid*y.hp)
    (x.hp*x.hp + x.hn*x.hn + grid*y.ln)

def joinFrom (x : Bank) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => x i + (joinFrom x (i+1) k <<< (width*9261))

def join (x : Bank) := joinFrom x 0 21

def lowPrice (x y : Ends) (p : Bank) :=
  compareRaw (grid*grid + 2*(x.lp*y.lp + x.ln*y.ln) + grid*mask 1 (2^50))
    (2*(x.hp*y.hn + x.hn*y.hp) + grid*join p)

def highPrice (x y : Ends) (q : Bank) :=
  compareRaw (2*(x.lp*y.ln + x.ln*y.lp) + grid*mask 1 (2^50))
    (grid*grid + 2*(x.hp*y.hp + x.hn*y.hn) + grid*join q)

end Thomson.PackedShell.Convolution
