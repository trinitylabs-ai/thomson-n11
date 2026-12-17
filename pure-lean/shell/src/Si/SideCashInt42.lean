import PrismTicket
import SideHalfInt42

namespace Thomson.Prism.Route.Cash42
open Thomson.Frame33.Parity.SideHalf

def linearDen : Int := 100 * 21 * 2^22
def intercept : Int := 41 * 21 * 2^22
def slope (j : Fin 19) : Int := (-1600) * v22.getD j.val 0
def planeNum (i : I) (s : Fin 4) : Int :=
  intercept + ((List.finRange 19).map fun j =>
    (slope j * Fold.signed s (j.val+1)) <<< (384 * frozen.w i (j.val+1))).sum

def mainScale : Int := 441 * factor
def innerScale : Int := 256 * factor
def copyScale : Int := 2 * mainScale / linearDen
def quartic : Int := 139 * C / 400
def linearFee : Int := quartic + 441 * 139 * C / 102400 + 441 * C / 2^15
def charge42 (q v w : Int) : Int :=
  ((-linearFee)*q + quartic*(q*q)) +
    ((-mainScale)*(v+w) + innerScale*(q*w))
def share42 (i : I) (a b c d : Int) : Int :=
  planeNum i 0*a + planeNum i 1*b + planeNum i 2*c + planeNum i 3*d
def total42 (i : I) (p : Nat) (v w a b c d : Int) : Int :=
  441*(p:Int) + 4*charge42 (normNum i) v w +
      (-copyScale)*share42 i a b c d
def receipt42 (u t : Int) : Bool :=
  u % Fold.modulus == (4*t)%Fold.modulus &&
    Cycle.checked 384 285 23557 t
def quotient42 (u : Int) := ((u+(u%4)*Fold.modulus)/4) % Fold.modulus
def check42 (i : I) (p : Nat) (v w a b c d : Int) : Bool :=
  let u := total42 i p v w a b c d
  receipt42 u (quotient42 u)
theorem positive : 0 < copyScale ∧ 0 < mainScale ∧
    copyScale*linearDen = 2*mainScale ∧ innerScale*441 = 256*mainScale := by decide +kernel
theorem room :
    2*(441*2^374 + ((-linearFee).natAbs * 19 + quartic.natAbs * (19*19)) +
       ((-mainScale).natAbs * (1600*2^134 + 220*2^134) +
        innerScale.natAbs * (19*(220*2^134))) +
        (-copyScale).natAbs * (2^36 * (209*2^134))) < 2^384 := by decide +kernel
end Thomson.Prism.Route.Cash42
#print axioms Thomson.Prism.Route.Cash42.positive
#print axioms Thomson.Prism.Route.Cash42.room
