import SideSharpData
import PrismTicket
import EarlyJetPrice74Data

namespace Thomson.Prism.Route.Cash73
open Thomson.Frame33.Collar Thomson.EarlyJet.Price74

structure Element where
  l : Letter
  r : Letter
  v : Int
structure Panel where
  pole : Contact
  terms : List Element

def gauge : Int := 25*B
def payScale : Int := 81*C / (gauge^2 * 2^176)

def linCharge (a d j : Int) (m n : Int) : Int :=
  (-(2^40*gauge))*m + ((a-2*d)*2^39)*n + j*(m+6*d*gauge)^2

def quadAt (p : Contact) (x y z w : Int) : Int :=
  p.pole.k*gauge^2*2^40 +
  linCharge p.pole.a p.d p.j (p.pole.b*8*x + p.pole.w*8*y) ((8*x)^2+(8*y)^2) +
  linCharge p.pole.e p.e p.k (p.pole.t*8*z + p.pole.w*8*w) ((8*z)^2+(8*w)^2)
def legMass (a d j : Int) (m n : Nat) : Nat :=
  (-(2^40*gauge)).natAbs*m + ((a-2*d)*2^39).natAbs*n +
    j.natAbs*(m+(6*d*gauge).natAbs)^2
def quadMass (p : Contact) : Nat :=
  let y := tally (all p.pole.n)
  (p.pole.k*gauge^2*2^40).natAbs +
  legMass p.pole.a p.d p.j ((p.pole.b*8).natAbs*y 0 + (p.pole.w*8).natAbs*y 1)
    ((8*y 0)^2+(8*y 1)^2) +
  legMass p.pole.e p.e p.k ((p.pole.t*8).natAbs*y 2 + (p.pole.w*8).natAbs*y 3)
    ((8*y 2)^2+(8*y 3)^2)

def meets (p : Panel) : Prop := proper p.pole ∧ quadMass p.pole ≤ 2^171 ∧
  (p.terms.map fun t => t.v.natAbs).sum ≤ 2^60
instance (p : Panel) : Decidable (meets p) := by unfold meets; infer_instance

def pixel (i : I) (s : Fin 4) (t : Element) : Int :=
  (t.v*Fold.signed s t.l.val*Fold.signed s t.r.val) <<<
    (384*(frozen.w i t.l.val + frozen.w i t.r.val))

def single (i : I) (s : Fin 4) (p : Panel) : Int :=
  let y := Fold.coord i s (all p.pole.pole.n)
  quadAt p.pole (y 0) (y 1) (y 2) (y 3) * ((p.terms.map (pixel i s)).sum)^2

def bill (i : I) (s : Fin 4) (ps : List Panel) : Int := (ps.map (single i s)).sum
def shotsOf (i : I) (ps : List Panel) :=
  bill i 0 ps + bill i 1 ps + bill i 2 ps + bill i 3 ps
theorem exactScale : 0 < payScale ∧ payScale * (gauge^2 * 2^176) = 81*C := by decide +kernel

end Thomson.Prism.Route.Cash73
#print axioms Thomson.Prism.Route.Cash73.exactScale
