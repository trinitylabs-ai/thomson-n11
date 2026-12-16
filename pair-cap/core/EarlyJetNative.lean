import EarlyJetUnits
import ShellPhysicalEntries

/-! Exact signed arithmetic on the unrounded physical chart. Dot input c and
tangent channels l,w use the common denominator dd. Matrices X,Y use dd².
All prices are integer floors (coefficients) or ceilings (losses). -/
namespace Thomson.EarlyJet.Packet
open Thomson.Frame33 Integral
abbrev S := Fin 11
abbrev C := Fin 19
abbrev V := Fin 3

def Ω : Int := 1048576
def weight (i : C) : Int :=
  ([41087,43989,271811,348627,379761,946851,996270,1423648,2396304,2412175,
    2449944,2655763,2680042,2959220,3278078,3287233,3636464,3687073,3948632]
    : List Int).getD i.val 0
def scale : Int := 100000000000000000000
def m : Int := 10000

def isum {n : Nat} (f : Fin n → Int) := (List.ofFn f).sum
def eSum (f : S → S → Int) := isum fun i => isum fun j => if i < j then f i j else 0
def ce (a d : Int) : Int := -((-a)/d)

def den (i : S) := (atRow i 0).d
def mul (i : S) (k : V) := den i / (atRow i k).d
def pos (i : S) (k : V) := mul i k * (atRow i k).c
def vel (i : S) (p : C) (k : V) := mul i k * ((atRow i k).a.getD p.val 0)
def dot (x y : V → Int) := x 0*y 0 + x 1*y 1 + x 2*y 2
def dd (i j : S) := den i * den j
def cc (i j : S) := dot (pos i) (pos j)
def ll (i j : S) (p : C) := dot (vel i p) (pos j)
def ww (i j : S) (p : C) := dot (pos i) (vel j p)
def tt (i j : S) (p : C) := ll i j p + ww i j p
def X (i j : S) (p q : C) := dot (vel i p) (vel i q) * den j ^ 2
def Y (i j : S) (p q : C) := dot (vel j p) (vel j q) * den i ^ 2
def Dsum (i j : S) (p q : C) := dot (vel i p) (vel j q) + dot (vel i q) (vel j p)
def C2 (i j : S) (p q : C) :=
  Dsum i j p q * dd i j ^ 2 - cc i j * (X i j p q + Y i j p q)

def b0 (e f t : Int) : Int :=
  (3 * e^4 * f^2 - 3 * e^2 * f^3 - f^4)*t + 2*A e f t + 4*B e f t + 8*Integral.C e f t
def a0 (i j : S) := b0 (E i j) (F i j) EarlyPair.D
def a1 (i j : S) := b1 (E i j) (F i j) EarlyPair.D
def a2 (i j : S) := b2 (E i j) (F i j) EarlyPair.D
def a3 (i j : S) := b3 (E i j) (F i j) EarlyPair.D
def zz (i j : S) := Z (E i j) (F i j) * dd i j ^ 3

def k0 (i j : S) :=
  a0 i j * dd i j ^ 3 + a1 i j * cc i j * dd i j ^ 2
    + a2 i j * cc i j ^ 2 * dd i j + a3 i j * cc i j ^ 3
def k1 (i j : S) :=
  (a1 i j * dd i j ^ 2 + 2*a2 i j * cc i j * dd i j + 3*a3 i j * cc i j ^ 2) * dd i j
def k2 (i j : S) := (a2 i j * dd i j + 3 * a3 i j * cc i j) * dd i j ^ 2
def k3 (i j : S) := a3 i j * dd i j ^ 3

def k2num (i j : S) (p q : C) :=
  k1 i j * C2 i j p q + 2 * k2 i j * tt i j p * tt i j q * dd i j
def k3common (i j : S) (q r : C) :=
  6 * k2 i j * C2 i j q r + 6 * k3 i j * tt i j q * tt i j r * dd i j
def k3left (i j : S) (q r : C) :=
  k3common i j q r - k1 i j * dd i j * (X i j q r + 3*Y i j q r)
def k3right (i j : S) (q r : C) :=
  k3common i j q r - k1 i j * dd i j * (3*X i j q r + Y i j q r)
def k3num (i j : S) (p q r : C) :=
  ll i j p * k3left i j q r + ww i j p * k3right i j q r

def t0 (i j : S) := k0 i j * scale / zz i j
def t1 (i j : S) (p : C) := k1 i j * tt i j p * scale / (zz i j * dd i j)
def t2 (i j : S) (p q : C) := k2num i j p q * scale / (2 * zz i j * dd i j ^ 3)
def t3 (i j : S) (p q r : C) := k3num i j p q r * scale / (6 * zz i j * dd i j ^ 4)

def g0 := eSum t0
def g1 (p : C) := eSum fun i j => t1 i j p
def g2 (p q : C) := eSum fun i j => t2 i j p q
def g3 (p q r : C) := eSum fun i j => t3 i j p q r
def g3price (p q r : C) :=
  ce (2 * Ω^2 * m * g3 p q r ^ 2) (scale^2 * weight p * (weight q + weight r))
def g3row (p : C) := isum fun q : C => isum fun r : C => g3price p q r

def cov (i j : S) (a b : Int) :=
  isum fun k : C => ce (m*Ω*(a*ll i j k+b*ww i j k)^2) (dd i j ^ 2 * weight k)
def first (i j : S) := cov i j 1 1
def second (i j : S) := max (cov i j 3 1) (cov i j 1 3)
def t4 (i j : S) :=
  ce (81*m*k1 i j + k2 i j*(9*first i j+second i j) + 54*k3 i j*first i j) (18*zz i j)
def g4 (i : S) :=
  isum fun j : S => (if i < j then t4 i j else 0) + (if j < i then t4 j i else 0)

end Thomson.EarlyJet.Packet
