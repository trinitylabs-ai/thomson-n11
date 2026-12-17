import PrismTicket
import SideHalfInt42

namespace Thomson.Prism.Route.Cash48
open Thomson.Frame33.Parity.SideHalf

def linearDen : Int := 10000 * 3 * 2^22
def intercept : Int := 4059 * 3 * 2^22
def slope (j : Fin 19) : Int := (-20000) * v22.getD j.val 0
def planeNum (i : I) (s : Fin 4) : Int :=
  intercept + ((List.finRange 19).map fun j =>
    (slope j * Fold.signed s (j.val+1)) <<< (384 * frozen.w i (j.val+1))).sum

def mainScale : Int := 441 * factor
def innerScale : Int := 196 * factor
def copyScale : Int := 2 * mainScale / linearDen
def quartic : Int := 139 * C / 900
def linearFee : Int := 139 * C / 400 + 441 * 139 * C / 230400 + 441 * C / 2^15
def charge48 (q v w : Int) : Int :=
  ((-linearFee)*q + quartic*(q*q)) +
    ((-mainScale)*(v+w) + innerScale*(q*w))
def share48 (i : I) (a b c d : Int) : Int :=
  planeNum i 0*a + planeNum i 1*b + planeNum i 2*c + planeNum i 3*d
def total48 (i : I) (p : Nat) (v w a b c d : Int) : Int :=
  441*(p:Int) + 4*charge48 (normNum i) v w +
      (-copyScale)*share48 i a b c d
def receipt48 (u t : Int) : Bool :=
  u % Fold.modulus == (4*t)%Fold.modulus &&
    Cycle.checked 384 285 23557 t
def quotient48 (u : Int) := ((u+(u%4)*Fold.modulus)/4) % Fold.modulus
def check48 (i : I) (p : Nat) (v w a b c d : Int) : Bool :=
  let u := total48 i p v w a b c d
  receipt48 u (quotient48 u)
theorem positive : 0 < copyScale ∧ 0 < mainScale ∧
    copyScale*linearDen = 2*mainScale ∧ innerScale*441 = 196*mainScale := by decide +kernel
theorem room :
    2*(441*2^374 + ((-linearFee).natAbs * 19 + quartic.natAbs * (19*19)) +
       ((-mainScale).natAbs * (1600*2^134 + 220*2^134) +
        innerScale.natAbs * (19*(220*2^134))) +
        (-copyScale).natAbs * (2^39 * (209*2^134))) < 2^384 := by decide +kernel
end Thomson.Prism.Route.Cash48
#print axioms Thomson.Prism.Route.Cash48.positive
#print axioms Thomson.Prism.Route.Cash48.room
