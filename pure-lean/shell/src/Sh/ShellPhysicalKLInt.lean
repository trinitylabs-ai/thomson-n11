import ShellPhysicalArchiveInt
/- Integer tests for all 55 four-coordinate minimum-norm completions.
The inverse witness is exact up to one positive integer denominator.
The aperture of a stored Q40 endpoint pair is one or two units. -/
namespace Thomson.Frame33.KL
open ArchiveData
set_option maxHeartbeats 0
set_option maxRecDepth 22000

def G : Int := 1099511627776
def L : Int := 10000000000
def loZ (e : Int) := e / 2
def hiZ (e : Int) := e / 2 + 1 + e % 2
def signed (a : Int) : Int := a * (a.natAbs:Int)

def encl (x z u w b m t : Int) : Prop :=
  signed ((m + loZ t * b)*z) * w ≤ signed (x * (b * G)) * u ∧
  signed (x * (b * G)) * u ≤ signed ((m + hiZ t * b)*z) * w

instance (x z u w b m t : Int) : Decidable (encl x z u w b m t) := by
  unfold encl; infer_instance

def rawDot (i j : Fin 11) := Norm.total fun k => C i k * C j k
def N (i : Fin 11) := rawDot i i
def area (i j : Fin 11) := N i * N j - (rawDot i j)^2

def threeZ (a b : Fin 3 → Int) : Fin 3 → Int :=
  vec (a 1*b 2-a 2*b 1) (a 2*b 0-a 0*b 2) (a 0*b 1-a 1*b 0)

structure Entry where
  i : Fin 11
  j : Fin 11
  z : Int
  Hrow : List (List Int)
  kBins : List Int
  lBins : List (List Int)

def H (p : Entry) (a b : Fin 4) := ((p.Hrow.getD a.val []).getD b.val 0)
def kBin (p : Entry) (a b : Fin 4) := p.kBins.getD (a.val*4+b.val) 0
def lBin (p : Entry) (i : Fin 11) (k : Fin 3) (a : Fin 4) :=
  (p.lBins.getD i.val []).getD (k.val*4+a.val) 0

def active (p : Entry) (a : Fin 4) := if a.val < 2 then p.i else p.j

def pole (p : Entry) (a : Fin 4) : Fin 3 → Int :=
  if a.val = 0 then C p.j else if a.val = 2 then C p.i else threeZ (C p.i) (C p.j)

def nW (p : Entry) (a : Fin 4) := area p.i p.j * (D (active p a))^2
def dW (p : Entry) (a : Fin 4) := if a.val%2 = 0 then N (active p a) else (1:Int)

def mZ (p : Entry) (a : Fin 4) (h : Fin 19) :=
  Norm.total fun k => pole p a k * V (active p a) k h
def gram (p : Entry) (a b : Fin 4) := Norm.total fun h => mZ p a h * mZ p b h
def product (p : Entry) (a b : Fin 4) := Norm.total fun l => gram p a l * H p l b
def intermediateZ (p : Entry) (i : Fin 11) (k : Fin 3) (l : Fin 4) :=
  Norm.total fun h => V i k h * mZ p l h
def liftZ (p : Entry) (i : Fin 11) (k : Fin 3) (a : Fin 4) :=
  Norm.total fun l => intermediateZ p i k l * H p l a

def testK (p : Entry) (a b : Fin 4) : Prop :=
  encl (H p a b) p.z (nW p a*nW p b) (dW p a*dW p b) L
    (if a=b then (L-1)*G else 0) (kBin p a b)
instance (p : Entry) (a b : Fin 4) : Decidable (testK p a b) := by unfold testK;infer_instance

def testL (p : Entry) (i : Fin 11) (k : Fin 3) (a : Fin 4) : Prop :=
  encl (liftZ p i k a) (D i * p.z) (nW p a) (dW p a) 1 0 (lBin p i k a)
instance (p : Entry) (i : Fin 11) (k : Fin 3) (a : Fin 4) : Decidable (testL p i k a) := by
  unfold testL;infer_instance

def valid (p : Entry) : Prop :=
  p.i.val < p.j.val ∧ 0 < p.z ∧ 0 < area p.i p.j ∧
  (∀ a b, product p a b = if a=b then p.z else 0) ∧
  (∀ a b, testK p a b) ∧ ∀ i k a, testL p i k a
instance (p : Entry) : Decidable (valid p) := by unfold valid;infer_instance
end Thomson.Frame33.KL
