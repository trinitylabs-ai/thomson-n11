import EarlyJetKroInt
import EarlyJetStencils
namespace Thomson.EarlyJet.Kro

/-- Exact charge hints at fixed denominator 10^32. Signed rows g are
subtracted in the local comparison and reused as quadratic forms in the
global Gram identity. The transfer never assumes a sign for their sum. -/
abbrev Vec := List Int
structure Tail where
  upper : Int
  row : Vec
structure Hints where
  ab : List (Vec × Vec)
  d : List Vec
  g : List (Int × Vec)
  hi7 : Tail
  hi8 : Tail

def M : Int := 10^32
def H3 : Int := 2200001^3*10^11
def H4 : Int := 2200001^4*10^4
def HH : Int := 2200001*10^57
def HH2 : Int := 2200001^2*10^50
def pay (t : Hints) : Int := H3*t.hi7.upper + H4*t.hi8.upper
def width : Nat := 8191
def aggregate {α : Type} (f : α → Word) (l : List α) :=
  l.foldr (fun a z => z.sum (f a)) Word.zero
def V2 (w : Nat) := entry w support2
def V3 (w : Nat) := entry w support3
def AA (w : Nat) (t : Hints) := aggregate (fun p => (V2 w p.1).sq) t.ab
def AB (w : Nat) (t : Hints) := aggregate (fun p => (V2 w p.1).mul (V3 w p.2)) t.ab
def BB (w : Nat) (t : Hints) := aggregate (fun p => (V3 w p.2).sq) t.ab
def DD (w : Nat) (t : Hints) := aggregate (fun v => (V2 w v).sq) t.d
def GG (w : Nat) (t : Hints) := aggregate (fun p => (V2 w p.2).sq.scale p.1) t.g
def m4 (w : Nat) (s : Atom) (t : Hints) :=
  let first := ((AA w t).sum (DD w t)).sum (GG w t)
  let left := (first.scale (s.e^2)).sum ((normWord w).sq.scale (s.p^4*pay t))
  (left.scale (24*s.z)).sub ((s.q4 w).scale (M^2))
def m5 (w : Nat) (s : Atom) (t : Hints) :=
  ((AB w t).scale (240*s.den 5)).sub ((s.q5 w).scale HH)
def m6 (w : Nat) (s : Atom) (t : Hints) :=
  let left := ((BB w t).scale s.e).sub (((DD w t).mul (normWord w)).scale (s.p^2))
  (left.scale (720*s.z*s.e^2)).sub ((s.q6 w).scale HH2)
def tol (n : Int) := (n / 10^12).toNat
def good4 (w : Nat) (s : Atom) (t : Hints) :=
  bounded w 649 (m4 w s t) (tol (24*s.den 4*M^2))
def good5 (w : Nat) (s : Atom) (t : Hints) :=
  bounded w 649 (m5 w s t) (tol (120*s.den 5*M^2))
def good6 (w : Nat) (s : Atom) (t : Hints) :=
  bounded w 649 (m6 w s t) (tol (720*s.den 6*M^2))

def excess : Int := 10^23
def high (w n : Nat) (s : Atom) (t : Tail) (l : Stencil) (q : Word) (d : Int) :=
  let delta := ((entry w l t.row).scale d).sub (q.scale M)
  bounded w 649 delta (tol (d*M)) &&
  decide (excess ≤ t.upper ∧ norm l t.row * s.e^n ≤ (t.upper-excess)^2*40320*(s.p^2)^n)

def good7 (w : Nat) (s : Atom) (t : Hints) :=
  high w 7 s t.hi7 support7 (s.q7 w) (5040*s.den 7)
def good8 (w : Nat) (s : Atom) (t : Hints) :=
  high w 8 s t.hi8 support8 (s.q8 w) (40320*s.den 8)
def Good (w : Nat) (s : Atom) (t : Hints) : Prop :=
  0 < s.e ∧ good4 w s t = true ∧ good5 w s t = true ∧
  good6 w s t = true ∧ good7 w s t = true ∧ good8 w s t = true
instance (w : Nat) (s : Atom) (t : Hints) : Decidable (Good w s t) := by unfold Good; infer_instance

end Thomson.EarlyJet.Kro
