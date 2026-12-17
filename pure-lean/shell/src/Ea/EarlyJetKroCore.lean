import EarlyJetStencil
namespace Thomson.EarlyJet.Kro

/-- p equals the denominator of the pair dot c, n its numerator.
e=p²−n² is the denominator of the squared tangent magnitudes. -/
structure Atom where
  p : Int
  n : Int
  z : Int
  a : Int
  b : Int
  c : Int

namespace Atom
def e (a : Atom) := a.p^2-a.n^2
def den (a : Atom) (d : Nat) := a.z * a.e^(d/2)
def XX (w : Nat) := (b00 w).sq.sum (b01 w).sq
def YY (w : Nat) := (b02 w).sq.sum (b03 w).sq
def X (a : Atom) (w : Nat) := (XX w).scale (a.p^2)
def Y (a : Atom) (w : Nat) := (YY w).scale (a.p^2)
def D (a : Atom) (w : Nat) :=
  ((((b01 w).mul (b03 w)).scale a.p).sub (((b00 w).mul (b02 w)).scale a.n)).scale a.p
def d1 (w : Nat) := (b00 w).sum (b02 w)
def d2 (a : Atom) (w : Nat) :=
  ((a.D w).scale 2).sub ((normWord w).scale (a.n*a.p))
def d3 (a : Atom) (w : Nat) :=
  ((((a.X w).sum ((a.Y w).scale 3)).mul (b00 w)).sum
   ((((a.X w).scale 3).sum (a.Y w)).mul (b02 w))).scale (-1)
def d4 (a : Atom) (w : Nat) :=
  (((normWord w).sq.sum (((XX w).mul (YY w)).scale 4)).scale (a.n*a.p^3)).sub
   ((((a.X w).sum (a.Y w)).mul (a.D w)).scale 4)
def inc (a : Atom) (w : Nat) (last old : Word) :=
  ((((a.X w).sum (a.Y w)).mul last).scale (-2)).sub
    (((a.X w).sub (a.Y w)).sq.mul old)
def d5 (a : Atom) (w : Nat) := a.inc w (a.d3 w) (d1 w)
def d6 (a : Atom) (w : Nat) := a.inc w (a.d4 w) (a.d2 w)
def d7 (a : Atom) (w : Nat) := a.inc w (a.d5 w) (a.d3 w)
def d8 (a : Atom) (w : Nat) := a.inc w (a.d6 w) (a.d4 w)

end Atom
end Thomson.EarlyJet.Kro
